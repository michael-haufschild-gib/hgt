import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.PhysicalDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.CenteredProbability

/-! # A Gaussian upper bound for the second variation of spread

The two perturbed fields have the original law. The average
symmetric difference quotient therefore depends only on the
unperturbed mean. Use a measurable upper bound before slicing so
that no choice of eigenvectors needs to be measurable. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
open SpectralEdge
open private continuous_field_spread from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.GaussianFields
open private excess_nonneg from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.PhysicalDates
open private pack pack_law from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.CenteredProbability

def step (m : ℕ) : ℝ := 1/((m:ℝ)+1)

def cosine (m : ℕ) := Real.sqrt (1-step m^2)

theorem step_pos (m : ℕ) : 0 < step m := by unfold step; positivity

theorem cosine_nonneg (m : ℕ) : 0 ≤ cosine m := Real.sqrt_nonneg _

theorem direction (m : ℕ) : cosine m^2+step m^2 = 1 := by
  have h : step m ≤ 1 := div_le_self zero_le_one (by simp)
  rw [cosine,Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (step_pos _).le h)),sub_add_cancel]

theorem step_zero : Tendsto step atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun m => (step_pos m).ne'⟩

theorem cosine_one : Tendsto cosine atTop (𝓝 1) := by
  have h := (tendsto_nhdsWithin_iff.mp step_zero).1
  unfold cosine
  simpa only [zero_pow (by norm_num : 2 ≠ 0),sub_zero,Real.sqrt_one] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (h.pow 2)).sqrt

def cost (m : ℕ) (x : FieldPair n) : ℝ :=
  excess (cosine m) (step m) x / (2*step m^2)

theorem cost_measurable (m : ℕ) : Measurable (cost (n:=n) m) := by
  have hr (a b : ℝ) : Measurable (rotated (n:=n) a b) := by unfold rotated; fun_prop
  have hb : Measurable (base (n:=n)) := by unfold base; fun_prop
  have hs := (continuous_field_spread n).measurable
  exact (((hs.comp (hr (cosine m) (step m))).add (hs.comp (hr (cosine m) (-step m)))).sub
    ((measurable_const : Measurable (fun _ : FieldPair n => 2*cosine m)).mul (hs.comp hb))).div_const (2*step m^2)

private theorem cost_integral (m : ℕ) :
    (∫⁻ x : FieldPair n, ENNReal.ofReal (cost m x) ∂pairLaw n) =
      ENNReal.ofReal ((∫ x, spectralSpread (generator x) ∂fieldLaw n)/(1+cosine m)) := by
  obtain ⟨hi,hm⟩ := mean_excess n (direction m)
  have hp := step_pos m
  have ha := cosine_nonneg m
  have hnn : 0 ≤ᵐ[pairLaw n] cost m :=
    ae_of_all _ fun x => div_nonneg (excess_nonneg ha _ x) (by positivity)
  have he : Integrable (cost m) (pairLaw n) := hi.div_const _
  rw [←ofReal_integral_eq_lintegral_ofReal he hnn]
  apply congrArg ENNReal.ofReal
  unfold cost
  rw [integral_div,hm,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -2*(∫ x, spectralSpread (generator x) ∂fieldLaw n)*(direction m)

def curvature (x : FieldPair n) : ℝ≥0∞ := liminf (fun m => ENNReal.ofReal (cost m x)) atTop

theorem measurable_curvature : Measurable (curvature (n:=n)) :=
  Measurable.liminf fun m => (cost_measurable m).ennreal_ofReal

theorem mean_curvature (n : ℕ) :
    (∫⁻ x, curvature x ∂pairLaw n) ≤
      ENNReal.ofReal ((∫ x, spectralSpread (generator x) ∂fieldLaw n)/2) := by
  apply (lintegral_liminf_le (u:=atTop)
    (fun m => (cost_measurable (n:=n) m).ennreal_ofReal)).trans
  simp_rw [cost_integral]
  let M := ∫ x, spectralSpread (generator x) ∂fieldLaw n
  have h : Tendsto (fun m => M/(1+cosine m)) atTop (𝓝 (M/2)) := by
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact tendsto_const_nhds.div (tendsto_const_nhds.add cosine_one) (by norm_num)
  exact (ENNReal.tendsto_ofReal h).liminf_eq.le

/-- Mean upper bound for every transition of a fixed base field. -/
def allowance (x : Coeff n) : ℝ≥0∞ :=
  ∫⁻ y, curvature (fun l => (x l,y l)) ∂fieldLaw n

theorem measurable_allowance : Measurable (allowance (n:=n)) :=
  (measurable_curvature.comp (pack_law n).measurable).lintegral_prod_right'

theorem mean_allowance (n : ℕ) :
    (∫⁻ x, allowance x ∂fieldLaw n) ≤
      ENNReal.ofReal (((2:ℝ)^(n+2))^2*Real.sqrt (Fintype.card (PathLabel n))) := by
  have h := lintegral_prod (μ:=fieldLaw n) (ν:=fieldLaw n) (curvature ∘ pack)
    (measurable_curvature.comp (pack_law n).measurable).aemeasurable
  apply h.symm.le.trans
  apply ((pack_law n).lintegral_comp measurable_curvature).le.trans
  apply (mean_curvature n).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [(gaussian_spread_moment n).2]

#print axioms mean_allowance

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
