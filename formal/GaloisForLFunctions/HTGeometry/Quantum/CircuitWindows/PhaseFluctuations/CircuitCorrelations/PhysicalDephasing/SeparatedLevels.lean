import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.CommutatorBounds.SeparatedGaps
import GaloisForLFunctions.HTGeometry.FiniteTorusPhaseEnsembleLaw
import GaloisForLFunctions.HTGeometry.FiniteWindowReplicaCollisionResolution

/-! # Dephasing separated energies with a bounded interval of physical dates -/

open Matrix Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator Interval
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open DiagonalSynthesis.CommutatorBounds
open private inverseGap inverseGap_row from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.CommutatorBounds.SeparatedGaps
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Symmetric time averaging preserves the diagonal in the energy basis. -/
def window (d : I → ℝ) (T : ℝ) (A : Mat I) : Mat I :=
  Matrix.of fun i j => (Real.sinc (T*(d i-d j)):ℂ)*A i j

/-- Each averaged entry uses phases of the actual energy difference
on dates between minus T and T. -/
theorem window_entry (d : I → ℝ) (T : ℝ) (A : Mat I) (i j : I) :
    window d T A i j = ∫ u in (0:ℝ)..1,
      Complex.exp (((T*(d i-d j)*(2*u-1):ℝ):ℂ)*Complex.I)*A i j := by
  rw [intervalIntegral.integral_mul_const,interval_exp_centered_eq_sinc]
  rfl

/-- The error of finite-time dephasing is bounded in operator norm
independently of the number of separated levels. -/
theorem window_off_diagonal (d : I → ℝ) {T g : ℝ} (hT : 0<T) (hg : 0<g)
    (hd : ∀ i j, i≠j → g≤|d i-d j|) (A : Mat I) :
    ‖window d T A-diagonal (fun i => A i i)‖≤(T⁻¹*(sqrt packConstant/g))*‖A‖ := by
  let S : Mat I := Matrix.of fun i j => if i=j then 0 else (Real.sinc (T*(d i-d j)):ℂ)
  have hbound (i j : I) : ‖S i j‖≤T⁻¹*‖inverseGap d i j‖ := by
    by_cases he : i=j
    · subst j
      simp [S,inverseGap]
    have hgap : d i-d j≠0 := abs_pos.mp (hg.trans_le (hd i j he))
    simp only [S,Matrix.of_apply,if_neg he,Complex.norm_real,Real.norm_eq_abs,
      inverseGap,norm_inv,←Complex.ofReal_sub]
    simpa only [abs_mul,abs_of_pos hT,mul_inv,Complex.norm_real,Real.norm_eq_abs] using
      abs_real_sinc_le_inv_abs (mul_ne_zero hT.ne' hgap)
  have hrow (i : I) : (∑ j, ‖S i j‖^2)≤(T⁻¹*(sqrt packConstant/g))^2 := calc
    _ ≤ ∑ j, (T⁻¹*‖inverseGap d i j‖)^2 :=
      sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hbound i j) 2
    _ ≤ _ := by
      simp only [mul_pow,←mul_sum]
      exact mul_le_mul_of_nonneg_left (inverseGap_row d hg hd i) (sq_nonneg _)
  have he : window d T A-diagonal (fun i => A i i)=Matrix.of fun i j => S i j*A i j := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [window,S]
    · simp [window,S,h,diagonal_apply_ne _ h]
  rw [he]
  exact norm_schur_of_rows S A (by positivity) hrow

#print axioms window_off_diagonal
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
