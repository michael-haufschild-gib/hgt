import GaloisForLFunctions.HilbertMetric.Kernels.RoundTripDegree

/-!
# Rigidity of common directions

A set of normalized frames spanning the ambient polynomial module
cannot agree on a moving image of the same real input. Pairing its
reflection with each column gives a polynomial. Spanning forces the
reflection itself to be polynomial, hence the image to be constant.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {A : PolyMatrix ι ι} {Y : κ → PolyMatrix ι ι}

omit [Fintype ι] [DecidableEq ι] in
theorem at_constant (t : ℝ) (v : ι → ℝ) : readAt t (C ∘ v) = v :=
  funext fun _ => eval_C

theorem Based.injective (a : Based A) : Function.Injective A.mulVec := by
  intro x y he
  funext i
  apply off_zero
  intro t ht
  have e := congrArg (readAt t) he
  rw [read_mulVec,read_mulVec] at e
  have f := congrArg ((atScale t⁻¹ A)ᵀ.mulVec) e
  rw [mulVec_mulVec,mulVec_mulVec,mul_eq_one_comm.mp (a.2 t ht),one_mulVec,one_mulVec] at f
  exact congrFun f i

theorem Based.pairing (a : Based A) (v : ι → ℝ) (z : VectorPolys ι)
    {t : ℝ} (ht : t ≠ 0) :
    readAt t (A *ᵥ z) ⬝ᵥ readAt t⁻¹ (A *ᵥ (C ∘ v)) = eval t (z ⬝ᵥ (C ∘ v)) := by
  have hu := mul_eq_one_comm.mp (a.2 t⁻¹ (inv_ne_zero ht))
  rw [inv_inv] at hu
  rw [read_mulVec,read_mulVec,dotProduct_mulVec,vecMul_mulVec,hu,vecMul_one]
  have he : eval t (z ⬝ᵥ (C ∘ v)) = readAt t z ⬝ᵥ readAt t (C ∘ v) :=
    (evalRingHom t).map_dotProduct z (C ∘ v)
  rw [he,at_constant,at_constant]

theorem reflection {w : VectorPolys ι} {v : ι → ℝ} (hy : ∀ i, Based (Y i))
    (hw : ∀ i, Y i *ᵥ (C ∘ v) = w) (x : VectorPolys ι) (hx : x ∈ ⨆ i, columns (Y i)) :
    ∃ p : ℝ[X], ∀ t : ℝ, t ≠ 0 → readAt t x ⬝ᵥ readAt t⁻¹ w = eval t p := by
  refine Submodule.iSup_induction (motive := fun z => ∃ p : ℝ[X], ∀ t : ℝ, t ≠ 0 →
    readAt t z ⬝ᵥ readAt t⁻¹ w = eval t p) _ hx ?_ ?_ ?_
  · intro i z hz
    obtain ⟨u,rfl⟩ := (column_family _ _).mp hz
    rw [← hw i]
    exact ⟨_,fun _ ht => (hy i).pairing v u ht⟩
  · exact ⟨0,by intros;rw [map_zero,zero_dotProduct,eval_zero]⟩
  · rintro z y ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun t ht => by rw [map_add,add_dotProduct,hp t ht,hq t ht,eval_add]⟩

theorem common_image {v : ι → ℝ} (hy : ∀ i, Based (Y i))
    (hspan : (⨆ i, columns (Y i)) = ⊤) (i : κ) (he : ∀ j, Y j *ᵥ (C ∘ v) = Y i *ᵥ (C ∘ v)) :
    Y i *ᵥ (C ∘ v) = C ∘ v := by
  let w := Y i *ᵥ (C ∘ v)
  have hw : readAt 1 w = v := by
    dsimp only [w]
    rw [read_mulVec,(hy i).1,one_mulVec,at_constant]
  funext a
  obtain ⟨p,hp⟩ := reflection hy he (Pi.single a 1) (by rw [hspan];trivial)
  have hd : (w a).natDegree ≤ 0 := by
    apply bound_degree (q := p)
    intro t ht
    have hs : readAt t (Pi.single a 1) = Pi.single a 1 := by
      funext j
      change eval t ((Pi.single a 1 : VectorPolys ι) j) = _
      simp only [Pi.single_apply]
      split <;> simp
    rw [← hp t ht,hs,single_dotProduct,one_mul,pow_zero,one_mul]
    rfl
  have hz : eval 1 (w a) = v a := congrFun hw a
  change w a = C (v a)
  rw [← hz,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C]

end
end HilbertMetric.PolynomialFrame
