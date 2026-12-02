import Mathlib

/-! An algebra homomorphism from a finite product to a field
factors through exactly one coordinate. -/

namespace GlobalTheory.Reciprocity

variable {R M ι : Type*} [CommSemiring R] [Field M] [Algebra R M]
  [Fintype ι] [DecidableEq ι] (A : ι → Type*) [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]

theorem exists_unique_algHom_factor_eval (f : (∀ i, A i) →ₐ[R] M) :
    ∃! i, ∃ g : A i →ₐ[R] M, g.comp (Pi.evalAlgHom R A i) = f := by
  have hzero (i : ι) : f (Pi.single i 1) = 0 ∨ f (Pi.single i 1) = 1 := by
    apply IsIdempotentElem.iff_eq_zero_or_one.1
    rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, one_mul]
  have hex : ∃ i, f (Pi.single i 1) = 1 := by
    by_contra h
    have hz (i : ι) : f (Pi.single i 1) = 0 := (hzero i).resolve_right (fun he => h ⟨i, he⟩)
    have hsum : (∑ i, f (Pi.single i 1)) = 1 := by
      rw [← map_sum, Finset.univ_sum_single]
      exact map_one f
    rw [Finset.sum_eq_zero (fun i _ => hz i)] at hsum
    exact zero_ne_one hsum
  obtain ⟨i, hi⟩ := hex
  let g : A i →ₐ[R] M :=
    { toFun := fun a => f (Pi.single i a)
      map_one' := hi
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' a b := by rw [Pi.single_add, map_add]
      map_mul' a b := by rw [Pi.single_mul, map_mul]
      commutes' a := by
        have he : Pi.single i (algebraMap R (A i) a) =
            Pi.single i 1 * algebraMap R (∀ j, A j) a := by
          funext j
          by_cases h : j = i
          · subst j
            rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, one_mul]
            rfl
          · simp only [Pi.mul_apply, Pi.single_eq_of_ne h, zero_mul]
        rw [he, map_mul, hi, one_mul, f.commutes] }
  refine ⟨i, ⟨g, AlgHom.ext fun x => ?_⟩, ?_⟩
  · change f (Pi.single i (x i)) = f x
    have h : Pi.single i (x i) = Pi.single i 1 * x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]
    rw [h, map_mul, hi, one_mul]
  · rintro j ⟨g', hg'⟩
    by_contra hj
    have h := DFunLike.congr_fun hg' (Pi.single i (1 : A i))
    change g' ((Pi.single i (1 : A i)) j) = f (Pi.single i (1 : A i)) at h
    rw [Pi.single_eq_of_ne hj, map_zero, hi] at h
    exact zero_ne_one h

end GlobalTheory.Reciprocity
