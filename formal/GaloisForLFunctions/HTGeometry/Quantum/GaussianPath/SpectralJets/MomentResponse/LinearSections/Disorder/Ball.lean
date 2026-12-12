import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Density

/-! # A deterministic linear energy cutoff

Doubling all coordinates increases the density on the far tail,
even after paying the Jacobian. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open ProbabilityTheory
variable {I : Type} [Fintype I] {K : ℕ}

private theorem double_density (x : I → ℝ) :
    coordinateGaussianDensityReal ((2:ℝ)⁻¹ • x) =
    Real.exp (3/8*energy x)*coordinateGaussianDensityReal x := by
  rw [coordinateGaussianDensityReal,coordinateGaussianDensityReal,energy,Finset.mul_sum,
    Real.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_left_comm (Real.exp _),←Real.exp_add]
  congr 2
  ring

private theorem gain (hn : Fintype.card I ≤ 12*K) {x : I → ℝ}
    (hx : 64*(K:ℝ) ≤ energy x) :
    (K:ℝ)^2 * coordinateGaussianDensityReal x ≤
      ((2:ℝ)^Fintype.card I)⁻¹ * coordinateGaussianDensityReal ((2:ℝ)⁻¹ • x) := by
  have hn' : (Fintype.card I:ℝ) ≤ 12*(K:ℝ) := by exact_mod_cast hn
  have hj : (2:ℝ)^(Fintype.card I) ≤ Real.exp (Fintype.card I:ℝ) := by
    rw [←mul_one (Fintype.card I:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  have hk : (K:ℝ)^2 ≤ Real.exp ((K:ℝ)+(K:ℝ)) := by
    rw [Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (K:ℝ)]) _
  rw [double_density,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (coordinateGaussianDensityReal_nonneg _)
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul hk hj (by positivity) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hn',hx,Nat.cast_nonneg (α:=ℝ) K])

theorem outside (hK : 0 < K) (hn : Fintype.card I ≤ 12*K) :
    (law I).real {x | 64*(K:ℝ) ≤ energy x} ≤ 1/(K:ℝ)^2 := by
  let S := {x : I → ℝ | 64*(K:ℝ) ≤ energy x}
  have hs : MeasurableSet S := measurableSet_le measurable_const energy_continuous.measurable
  have hh : ENNReal.ofReal ((K:ℝ)^2) * law I S ≤
      ((law I).map (fun x : I → ℝ => (2:ℝ) • x)) S := by
    rw [law,PrescribedTimes.gaussian_dilation_density (by norm_num : (0:ℝ)<2),
      measure_pi_gaussianReal_eq_withDensity,withDensity_apply _ hs,withDensity_apply _ hs,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hs
    intro x hx
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (gain hn hx)
  have hm : Measurable (fun x : I → ℝ => (2:ℝ) • x) := by fun_prop
  rw [Measure.map_apply hm hs] at hh
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top (hh.trans prob_le_one)
  rw [ENNReal.toReal_mul,ENNReal.toReal_one,ENNReal.toReal_ofReal (sq_nonneg _)] at hb
  rw [le_div_iff₀' (by positivity)]
  exact hb

#print axioms outside

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
