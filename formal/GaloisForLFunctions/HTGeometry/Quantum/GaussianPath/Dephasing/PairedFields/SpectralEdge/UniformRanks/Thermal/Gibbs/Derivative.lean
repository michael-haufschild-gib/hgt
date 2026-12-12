import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Schur
import GaloisForLFunctions.HTGeometry.TwoTimeDuhamelObserverCoercivityLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Liouville

/-! # An inserted observable in the complex partition sum

The trace derivative is an insertion by Duhamel and cyclicity.
Cauchy on the unit circle inherits the external partition factor
from the scalar trace estimate. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
private abbrev Op (ι : Type) := Matrix ι ι ℂ
open Filter Topology

theorem analytic_insertion (A E Z : Op ι) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => trace (exp (A+w • E)*Z)) z := by
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have h : AnalyticAt ℂ (fun w : ℂ => A+w • E) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (L.analyticAt _).comp (((exp_analytic (𝕂:=ℂ) _).comp h).mul (analyticAt_const (v:=Z)))

theorem entire_trace (A Z : Op ι) :
    Differentiable ℂ fun z : ℂ => trace (exp (A+z • Z)) := by
  intro z
  simpa only [mul_one] using (analytic_insertion A Z 1 z).differentiableAt

private def kernel (A Z : Op ι) (z : ℂ) (s : ℝ) :=
  exp A * exp (s • (-A)) * Z * exp (s • (A+z • Z))

private theorem kernel_zero (A Z : Op ι) (s : ℝ) :
    trace (kernel A Z 0 s)=trace (exp A*Z) := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  have he : exp (s • A) * (exp A * exp (s • (-A)))=exp A := by
    rw [smul_neg,←mul_assoc,←exp_add_of_commute ((Commute.refl A).smul_left s),
      ←exp_add_of_commute (((Commute.refl _).add_left ((Commute.refl A).smul_right s)).neg_right),
      add_comm (s • A) A,add_assoc,add_neg_cancel,add_zero]
  rw [kernel,zero_smul,add_zero,Matrix.trace_mul_cycle,he]

private theorem quotient (A Z : Op ι) (z : ℂ) :
    trace (exp (A+z • Z))-trace (exp A)=
      z • ∫ s : ℝ in 0..1, trace (kernel A Z z s) := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have hc : Continuous (kernel A Z z) := by unfold kernel; fun_prop
  have he := exp_sub_exp_eq_intervalIntegral_duhamel A (A+z • Z) 1
  simp only [one_smul,add_sub_cancel_left,Matrix.mul_smul,Matrix.smul_mul] at he
  change L (exp (A+z • Z))-L (exp A)=
    z • ∫ s : ℝ in 0..1, L (kernel A Z z s)
  rw [←map_sub,he,intervalIntegral.integral_smul,map_smul,
    L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  rfl

theorem trace_derivative (A Z : Op ι) :
    HasDerivAt (fun z : ℂ => trace (exp (A+z • Z))) (trace (exp A*Z)) 0 := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  let g := fun z : ℂ => ∫ s : ℝ in 0..1, trace (kernel A Z z s)
  have hg : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun z s => trace (kernel A Z z s))
    apply Continuous.matrix_trace
    simp only [Function.uncurry,kernel]
    fun_prop
  have h₀ : g 0=trace (exp A*Z) := by
    simp [g,kernel_zero,intervalIntegral.integral_const]
  rw [hasDerivAt_iff_tendsto_slope_zero,←h₀]
  refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z≠0 := hz
  simp only [zero_add,zero_smul,add_zero,quotient,inv_smul_smul₀ hn]
  rfl

theorem insertion_bound {A : Op ι} (h : A.IsHermitian) (β : ℝ) (E Z : Op ι) :
    ‖trace (exp (β • A+E)*Z)‖ ≤ Real.exp (‖E‖+‖Z‖)*∑ i, Real.exp (β*h.eigenvalues i) := by
  rw [←(trace_derivative (β • A+E) Z).deriv]
  have hn : 0 ≤ ∑ i, Real.exp (β*h.eigenvalues i) :=
    sum_nonneg fun i _ => (Real.exp_pos _).le
  apply le_trans _ (div_one _).le
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (entire_trace (β • A+E) Z).diffContOnCl
  intro z hz
  have he : ‖z‖=1 := by simpa [Metric.mem_sphere] using hz
  rw [add_assoc]
  apply (norm_trace_exp h β (E+z • Z)).trans
  apply mul_le_mul_of_nonneg_right _ hn
  apply Real.exp_le_exp.mpr
  exact (norm_add_le ..).trans_eq (by rw [norm_smul,he,one_mul])

#print axioms trace_derivative
#print axioms insertion_bound

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
