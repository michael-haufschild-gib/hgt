import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.CriticalHarmonics
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RelativeHaar
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.EnergyAndGap
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Convolution law at the inverse-square-root time scale -/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open _root_.RHTower.PrimeCirclePeriodization
open private characteristic_limit from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.EnergyAndGap
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- The physical energy Gaussian, at scaled time squared x, wrapped in radians. -/
def wrapped (x : NNReal) : ProbabilityMeasure Angle :=
  ProbabilityMeasure.map (⟨gaussianReal 0 (12*x),inferInstance⟩ : ProbabilityMeasure ℝ)
    (f:=phase 1) (measurable_phase 1).aemeasurable

/-- Sum of independent angles with the indicated laws. -/
def sumLaw (μ ν : ProbabilityMeasure Angle) : ProbabilityMeasure Angle :=
  (μ.prod ν).map continuous_add.measurable.aemeasurable

private def moment (p : ℕ) (μ : ProbabilityMeasure Angle) :=
  ∫ z, fourier (p:ℤ) z ∂(μ : Measure Angle)

private theorem moment_sum (μ ν : ProbabilityMeasure Angle) (p : ℕ) :
    moment p (sumLaw μ ν)=moment p μ*moment p ν := by
  rw [moment,sumLaw,ProbabilityMeasure.toMeasure_map,integral_map continuous_add.measurable.aemeasurable
    (fourier (p:ℤ)).continuous.aestronglyMeasurable,ProbabilityMeasure.toMeasure_prod]
  have he (x : Angle×Angle) : fourier (p:ℤ) (x.1+x.2)=fourier (p:ℤ) x.1*fourier (p:ℤ) x.2 := by
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  simpa only [he,moment] using (integral_prod_mul (μ:=(μ:Measure Angle)) (ν:=(ν:Measure Angle))
    (fun x => fourier (p:ℤ) x) (fun x => fourier (p:ℤ) x))

private theorem moment_wrapped (p : ℕ) (x : NNReal) :
    moment p (wrapped x)=(Real.exp (-6*((p:ℝ)^2*x)):ℂ) := by
  rw [moment,wrapped,ProbabilityMeasure.toMeasure_map,integral_fourier_map_phase]
  change charFun (gaussianReal 0 (12*x)) (((p:ℤ):ℝ)*1)=_
  rw [characteristic_limit]
  congr 2
  push_cast
  ring


/-- The comparison spectrum uses the same scalar phase as the circuit fit. -/
def inverseFrame {N : ℕ} (C : TwoQubitCircuit N) (z : ℂ) (hz : ‖z‖=1) : unitary (Reg N) :=
  (⟨z • C.eval.val,phase_unitary C.eval.2 hz⟩ : unitary (Reg N))⁻¹

private theorem phased_difference {n : ℕ} (u : PathShell n) (C : TwoQubitCircuit (n+2))
    (t : ℝ) (z : ℂ) (hz : ‖z‖=1) (p : ℕ) (a : ℂ) :
    ‖regTrace ((relativeUnitary u C t z hz).val^p)-regTrace ((inverseFrame C z hz).val^p)*a‖ =
      ‖regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian u) t)^p)-regTrace (C.eval.valᴴ^p)*a‖ := by
  change ‖regTrace ((star (z • C.eval.val)*_)^p)-regTrace ((star (z • C.eval.val))^p)*a‖=_
  simp only [star_smul,Matrix.smul_mul,smul_pow,regTrace,Matrix.trace_smul,smul_eq_mul,
    mul_div_assoc,mul_assoc,←mul_sub,norm_mul,norm_pow,norm_star,hz,one_pow,one_mul,Matrix.star_eq_conjTranspose]

/-- Along every subsequence on which the adjoint circuit spectrum converges,
the relative spectrum converges to that law convolved with the wrapped
physical Gaussian. The dates and sparse circuits may depend on the draw. -/
theorem gaussian_critical_relative_spectrum :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)) (t : ℕ→ℝ) (x : NNReal),
      Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop (𝓝 (x:ℝ)) →
      Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ)) atTop (𝓝 0) →
      ∀ (z : ℕ→ℂ) (hz : ∀ n, ‖z n‖=1) (f : ℕ→ℕ), Tendsto f atTop atTop → ∀ ν : ProbabilityMeasure Angle,
      Tendsto (fun j => spectralLaw (inverseFrame (C (f j)) (z (f j)) (hz (f j)))) atTop (𝓝 ν) →
      Tendsto (fun j => spectralLaw (relativeUnitary (pathPauliDisorderShell ω (f j)) (C (f j))
        (t (f j)) (z (f j)) (hz (f j))))
        atTop (𝓝 (sumLaw ν (wrapped x))) := by
  filter_upwards [gaussian_critical_residual_harmonics] with ω hw
  intro C t x ht hc z hz f hf ν hν
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  apply ProbabilityMeasure.toMeasure_injective
  apply addCircle_measure_eq_of_nat_fourier_integral_eq
  intro p
  have hm : Continuous (moment p) := continuous_integral_complex_continuousMap (fourier (p:ℤ))
  have hv := hm.continuousAt.tendsto.comp hν
  have hg := (hw C t x ht hc p).comp hf
  let a : ℂ := Real.exp (-6*((p:ℝ)^2*x))
  let F (j : ℕ) := relativeUnitary (pathPauliDisorderShell ω (f j)) (C (f j)) (t (f j)) (z (f j)) (hz (f j))
  let W (j : ℕ) := inverseFrame (C (f j)) (z (f j)) (hz (f j))
  have hdiff : Tendsto (fun j => regTrace ((F j).val^p)-regTrace ((W j).val^p)*a) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact (tendsto_zero_iff_norm_tendsto_zero.mp hg).congr fun j => (phased_difference _ _ _ _ _ _ _).symm
  have hlim := hdiff.add (hv.mul_const a)
  rw [zero_add] at hlim
  change moment p μ=moment p (sumLaw ν (wrapped x))
  rw [moment_sum,moment_wrapped]
  apply eq_of_mapClusterPt_of_tendsto (hμ.continuousAt_comp hm.continuousAt)
  apply hlim.congr
  intro j
  dsimp only [Function.comp_def,moment]
  rw [spectral_moment,spectral_moment]
  change (_-regTrace ((W j).val^p)*a)+regTrace ((W j).val^p)*a=_
  exact sub_add_cancel _ _

#print axioms gaussian_critical_relative_spectrum
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
