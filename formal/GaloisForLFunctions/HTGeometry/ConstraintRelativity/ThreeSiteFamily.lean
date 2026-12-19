import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PairGeometry
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.CollectiveActions

/-!
# Three sites of length four

Use the square-zero ideal (t²) in the fourth order jet ring.
Place the three sites at 0, 1 and 2 + r t. Each pair determines
the joint law and gives the same pair of jets, congruent modulo t².
A third reading detects r through a relation between two orders.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace ThreeSites
open Configuration Configuration.Pairs Filtration

abbrev R := Jet ℚ 4
abbrev Index := Fin 3
abbrev Tuple := Index → R

def t : R := truncatedRoot ℚ 4

/-- The second power of the parameter ideal. -/
def J : Ideal R where
  carrier := {x | t^2*x = 0}
  zero_mem' := mul_zero _
  add_mem' hx hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [mul_add,hx,hy,zero_add]
  smul_mem' c _ hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [smul_eq_mul,mul_left_comm,hx,mul_zero]

theorem mem_J {x : R} : x ∈ J ↔ Order ℚ 2 x :=
  ⟨fun h => order_of_shift h,fun h => annihilates h (order_shift ℚ (D := ℚ) 4) (by decide)⟩

theorem nil : SquareZero J :=
  fun _ hx _ hy => ((mem_J.mp hx).mul (mem_J.mp hy)).vanish (by decide)

def rPoint (r : ℚ) : R := 1+1+r • t

def points (r : ℚ) : Index → R := ![0,1,rPoint r]

def vector (r : ℚ) (i : Index) : End R J := points r i • (1 : End R J)

theorem sep (r : ℚ) {i j : Index} (h : i ≠ j) : IsUnit (points r j - points r i) := by
  have ht : IsNilpotent t := ⟨4,truncatedRoot_pow_horizon ℚ 4⟩
  have hn := ht.smul r
  have hh : IsUnit ((1 : R)+1) := by
    have hi := IsUnit.map (algebraMap ℚ R) (show IsUnit ((1 : ℚ)+1) from
      isUnit_iff_ne_zero.mpr (by norm_num))
    rwa [map_add,map_one] at hi
  have hv : IsUnit (rPoint r) := hn.isUnit_add_left_of_commute hh (Commute.all _ _)
  have hw : IsUnit (rPoint r-1) := by
    rw [rPoint,add_right_comm,add_sub_cancel_right]
    exact hn.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)
  have hz : IsUnit (1-rPoint r) := by rw [← neg_sub]; exact hw.neg
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact hw
    | exact hz
    | exact show IsUnit (rPoint r-0) from by rwa [sub_zero]
    | exact show IsUnit (1-0 : R) from by rw [sub_zero]; exact isUnit_one
    | exact show IsUnit (0-rPoint r) from by rw [zero_sub];exact hv.neg
    | exact show IsUnit (0-1 : R) from by rw [zero_sub];exact isUnit_one.neg

theorem difference_vector (r : ℚ) (i j : Index) :
    ⇑(vector r j - vector r i) = fun d : J => (points r j - points r i) • d := by
  funext d
  rw [LinearMap.sub_apply,vector,vector,LinearMap.smul_apply,LinearMap.smul_apply,
    End.one_apply,sub_smul]

theorem normal (r : ℚ) : Normal (vector r) 0 1 := by
  refine ⟨zero_smul _ _,one_smul _ _,?_⟩
  intro i j hij
  rw [difference_vector]
  exact (sep r hij).smul_bijective.surjective

def modelR (r : ℚ) := Pairs.law nil (vector r)
def modelQ (r : ℚ) := (modelR r).restrictScalars ℚ

theorem pairs (r : ℚ) : SamePairs J (modelR r) :=
  fun _ _ hij => pair nil _ ((normal r).2.2 _ _ hij)

theorem two_sites (r : ℚ) {i j : Index} (h : i ≠ j) : Determines (modelR r) i j := by
  apply (determined nil (normal r) i j).mpr
  rw [difference_vector]
  exact (sep r h).smul_bijective.injective

/-- All three-site algebras are mutually isomorphic. The isomorphism
can be chosen to fix any specified pair of observations. -/
theorem same_abstract (r s : ℚ) {i j : Index} (h : i ≠ j) :
    ∃ e : modelR r ≃ₐ[R] modelR s, ∀ a, (e a).val i = a.val i ∧ (e a).val j = a.val j := by
  let f := pairEquiv (pairs r) h (two_sites r h)
  let g := pairEquiv (pairs s) h (two_sites s h)
  refine ⟨f.trans g.symm,?_⟩
  intro a
  have he := congrArg Subtype.val (g.apply_symm_apply (f a))
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem at_two (r : ℚ) (x : R) (d : J) :
    value (vector r) x d 2 = x + rPoint r * d.val := rfl

theorem three {b : Tuple} {r : ℚ} :
    b ∈ modelQ r ↔ b 1 - b 0 ∈ J ∧ b 2 - b 0 = rPoint r * (b 1 - b 0) := by
  have h := normal r
  constructor
  · rintro ⟨x,d,rfl⟩
    rw [at_two,first h.1,second h.2.1,add_sub_cancel_left,add_sub_cancel_left]
    exact ⟨d.property,rfl⟩
  · rintro ⟨hd,he⟩
    let d : J := ⟨_,hd⟩
    refine ⟨b 0,d,?_⟩
    funext i
    have he1 : value (vector r) (b 0) d 1 = b 1 := by
      rw [second h.2.1]
      exact add_sub_cancel _ _
    have he2 : value (vector r) (b 0) d 2 = b 2 := by
      rw [at_two,show d.val = b 1 - b 0 from rfl,← he,add_sub_cancel]
    fin_cases i
    · exact first h.1 _ _
    · exact he1
    · exact he2

theorem formula (r : ℚ) (x : R) :
    rPoint r * x = x+x+r • (t*x) := by
  rw [rPoint,add_mul,add_mul,one_mul,smul_mul_assoc]

end ThreeSites

end
end HTGeometry.ConstraintRelativity.Detector.Jets
