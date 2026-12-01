import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Mass

/-! # Regrouping early and late quantum jumps by the total emitted integer -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel

open CoassociativeSplitting Finset

/-- The chronological pair lists the late emission first, as it appears
in the outer sum when evolving a density matrix twice. -/
private def histories : (Σ n : ℕ+, n.val.divisorsAntidiagonal) ≃ ℕ+ × ℕ+ :=
  sigmaAntidiagonalEquivProd.trans (Equiv.prodComm _ _)

def splitTerm (K : Kernel) (C : ℕ+ → ℂ) (x : ℕ+ × ℕ+) :=
  ((‖K x.2 x.1‖^2 : ℝ):ℂ) * C (x.2*x.1)

private theorem in_fiber (K : Kernel) (C : ℕ+ → ℂ) (n : ℕ+) (i : n.val.divisorsAntidiagonal) :
    splitTerm K C (histories ⟨n,i⟩) =
      ((‖K (divisorsAntidiagonalFactors n i).1 (divisorsAntidiagonalFactors n i).2‖^2 : ℝ):ℂ) * C n := by
  let x := divisorsAntidiagonalFactors n i
  have prod : x.1*x.2=n := PNat.coe_injective (divisorsAntidiagonalFactors_eq i)
  exact congrArg (fun l => ((‖K x.1 x.2‖^2 : ℝ):ℂ) * C l) prod

private theorem fiber_norm (K : Kernel) (C : ℕ+ → ℂ) (n : ℕ+) :
    (∑' i : n.val.divisorsAntidiagonal, ‖splitTerm K C (histories ⟨n,i⟩)‖) = mass K n * ‖C n‖ := by
  rw [tsum_fintype, mass, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [in_fiber, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private theorem fiber_sum (K : Kernel) (C : ℕ+ → ℂ) (n : ℕ+) :
    (∑' i : n.val.divisorsAntidiagonal, splitTerm K C (histories ⟨n,i⟩)) = (mass K n:ℂ) * C n := by
  rw [tsum_fintype, mass, Complex.ofReal_sum, Finset.sum_mul]
  exact sum_congr rfl fun i _ => in_fiber K C n i

/-- The norm series after grouping is exactly the pooled absolute
series weighted by the conditional mass of its emission shell. -/
theorem sum_histories (K : Kernel) (C : ℕ+ → ℂ) (h : Summable (fun n => mass K n * ‖C n‖)) :
    (∑' b : ℕ+, ∑' a : ℕ+, splitTerm K C (b,a)) = ∑' n, (mass K n:ℂ) * C n := by
  have absSum : Summable (fun i => ‖splitTerm K C (histories i)‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simpa only [fiber_norm] using h
  have sm : Summable (splitTerm K C) := Summable.of_norm (histories.summable_iff.mp absSum)
  have grouped : Summable (fun i => splitTerm K C (histories i)) := Summable.of_norm absSum
  rw [← sm.tsum_prod, ← histories.tsum_eq (splitTerm K C), grouped.tsum_sigma]
  exact tsum_congr (fiber_sum K C)

#print axioms sum_histories

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel
