import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetProducts

/-!
# The product correction as a graded vector space

In a repeated filtration the quotient of products by shifted changes
is the sum of the graded pieces in degrees two through d. The
isomorphism reads even coefficients. The size of the fibre therefore
depends only on the first and last powers. The intervening powers
govern the cost.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}
variable {ℓ : Dual k D} {p : D} {V : Submodule k D}
variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hp : ℓ p = 1)

/-- The piece in degree i+2, indexed from zero. -/
abbrev Piece (V : Submodule k D) (i : ℕ) :=
  ↥(V^(i+2) : Submodule k D) ⧸ ((V^(i+1) : Submodule k D).submoduleOf (V^(i+2)))

abbrev Pieces (V : Submodule k D) (d : ℕ) := (i : Fin (d-1)) → Piece V i

def part (i : Fin (d-1)) :
    square (residue hd hV hW hp) →ₗ[k] ↥(V^(i.val+2) : Submodule k D) :=
  ((coeffLaw hd hV hW (2*(i.val+2))).domRestrict (square (residue hd hV hW hp))).codRestrict _
    (fun a => square_even hd hV hW hp a _ (by omega))

def read : square (residue hd hV hW hp) →ₗ[k] Pieces V d :=
  LinearMap.pi fun i =>
    (((V^(i.val+1) : Submodule k D).submoduleOf (V^(i.val+2))).mkQ).comp (part hd hV hW hp i)

theorem read_at (a : square (residue hd hV hW hp)) (i : Fin (d-1)) :
    read hd hV hW hp a i = Submodule.Quotient.mk (part hd hV hW hp i a) := rfl

theorem read_zero (a : square (residue hd hV hW hp)) (i : Fin (d-1)) :
    read hd hV hW hp a i = 0 ↔ row k (2*d+2) (2*(i.val+2)) a.val.val ∈ V^(i.val+1) := by
  rw [read_at,Submodule.Quotient.mk_eq_zero];exact Iff.rfl

theorem read_kernel :
    LinearMap.ker (read hd hV hW hp) =
      (principal (residue hd hV hW hp) (shift hd hV hW)).submoduleOf
        (square (residue hd hV hW hp)) := by
  ext a
  rw [LinearMap.mem_ker]
  change _ ↔ a.val ∈ principal (residue hd hV hW hp) (shift hd hV hW)
  rw [shifted]
  constructor
  · intro h
    refine ⟨(residue_iff hd hV hW hp a.val).mp (square_le _ a.property),
      square_one hd hV hW hp a,?_⟩
    intro i hi
    cases i with
    | zero => exact square_two hd hV hW hp a
    | succ i =>
      rw [show 2*(i+1)+2 = 2*(i+2) by omega]
      exact (read_zero hd hV hW hp a ⟨i,by omega⟩).mp (congrFun h _)
  · rintro ⟨_,_,he⟩
    funext i
    apply (read_zero hd hV hW hp a i).mpr
    rw [show 2*(i.val+2) = 2*(i.val+1)+2 by omega]
    exact he _ (by omega)

/-- All the coefficients can be specified independently. -/
theorem read_onto : Function.Surjective (read hd hV hW hp) := by
  intro y
  have h (i : Fin (d-1)) : ∃ u : ↥(V^(i.val+2) : Submodule k D),
      Submodule.Quotient.mk u = y i := Submodule.Quotient.mk_surjective _ _
  choose u hu using h
  let a (i : Fin (d-1)) : square (residue hd hV hW hp) :=
    ⟨term hd hV hW _ (by omega) (u i),term_square hd hV hW hp (by omega) (by omega) (u i)⟩
  refine ⟨∑ i, a i,?_⟩
  funext i
  rw [read_at,← hu]
  apply congrArg
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · apply Subtype.ext
    change row k (2*d+2) (2*(i.val+2)) (mon (2*d+2) (2*(i.val+2)) (u i).val) = _
    rw [row_mon k (by omega),if_pos rfl]
  · intro j _ hj
    apply Subtype.ext
    change row k (2*d+2) (2*(i.val+2)) (mon (2*d+2) (2*(j.val+2)) (u j).val) = 0
    rw [row_mon k (by omega),if_neg (by omega)]

section
variable {X : Type*} [AddCommGroup X] [Module k X]
    {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)] {P : Submodule k X}

def identify_quot (f : X →ₗ[k] ((i : ι) → Y i)) (he : LinearMap.ker f = P)
    (hs : Function.Surjective f) : (X ⧸ P) ≃ₗ[k] ((i : ι) → Y i) :=
  (Submodule.quotEquivOfEq _ _ he.symm).trans (f.quotKerEquivOfSurjective hs)

theorem identify_quot_apply (f : X →ₗ[k] ((i : ι) → Y i)) (he : LinearMap.ker f = P)
    (hs : Function.Surjective f) (a : X) :
    identify_quot f he hs (Submodule.Quotient.mk a) = f a := by
  rw [identify_quot,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
end

def graded : Residual (residue hd hV hW hp) (shift hd hV hW) ≃ₗ[k] Pieces V d :=
  identify_quot (Y := fun i : Fin (d-1) => Piece V i)
    (read hd hV hW hp) (read_kernel hd hV hW hp) (read_onto hd hV hW hp)

theorem graded_apply (a : square (residue hd hV hW hp)) :
    graded hd hV hW hp (Submodule.Quotient.mk a) = read hd hV hW hp a := by
  rw [graded,identify_quot_apply]

variable [FiniteDimensional k D]

include hV in
theorem piece_size (i : ℕ) :
    finrank k (Piece V i) + finrank k ↥(V^(i+1) : Submodule k D) =
      finrank k ↥(V^(i+2) : Submodule k D) := by
  have he := ((V^(i+1) : Submodule k D).submoduleOf (V^(i+2))).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (powers hV (by omega : i+1 ≤ i+2))).finrank_eq] at he
  exact he

include hV in
theorem telescope (n : ℕ) :
    (∑ i ∈ Finset.range n, finrank k (Piece V i)) + finrank k V =
      finrank k ↥(V^(n+1) : Submodule k D) := by
  induction n with
  | zero => rw [Finset.sum_range_zero,zero_add,zero_add,pow_one]
  | succ n ih =>
    rw [Finset.sum_range_succ,add_comm _ (finrank k (Piece V n)),add_assoc,ih]
    exact piece_size hV n

theorem correction :
    finrank k (Residual (residue hd hV hW hp) (shift hd hV hW)) + finrank k V =
      finrank k ↥(V^d : Submodule k D) := by
  haveI hz (i : Fin (d-1)) : Module.Free k (Piece V i) := by infer_instance
  haveI hf (i : Fin (d-1)) : Module.Finite k (Piece V i) := by infer_instance
  rw [(graded hd hV hW hp).finrank_eq,finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun i => finrank k (Piece V i)),telescope hV,
    show d-1+1 = d by omega]

theorem parameters :
    finrank k (tangent (residue hd hV hW hp)) + finrank k ↥(V^d : Submodule k D) =
      finrank k (LinearMap.ker ℓ) + finrank k V := by
  haveI := finite_jet (D := D) k (2*d+2)
  have he := balance (no_residue hd hV hW hp)
    (transversal (excluded hd hV hW hp) (acts hd hV hW hp) (next_order hd hV hW p))
  rw [law_size,shift_rank] at he
  have hc := correction hd hV hW hp
  omega

private def free_coordinates (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] : (Fin (finrank k X) → k) ≃ X :=
  (Module.finBasis k X).equivFun.toEquiv.symm

def choices : (Fin (finrank k (LinearMap.ker ℓ) + finrank k V -
      finrank k ↥(V^d : Submodule k D)) → k) ≃ Refinements (law hd hV hW) (topMark d p) := by
  haveI := finite_jet (D := D) k (2*d+2)
  have he := parameters hd hV hW hp
  rw [← he,Nat.add_sub_cancel]
  exact (free_coordinates k ↥(tangent (residue hd hV hW hp))).trans
    (sections (nil (no_residue hd hV hW hp) (acts hd hV hW hp) (next_order hd hV hW p))
      (acts hd hV hW hp) (excluded hd hV hW hp))

end
end HTGeometry.ConstraintRelativity.Detector.Jets
