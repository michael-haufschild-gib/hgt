import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.GaussianDilation

/-! # Uniform domination for Gaussian extrapolation

A small dilation away from a fixed point costs the product of
a Jacobian factor and the exponential of its squared displacement
divided by the dilation increment. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open ProbabilityTheory
variable {I : Type} [Fintype I]

abbrev law (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi fun _ => gaussianReal 0 1

def energy (x : I → ℝ) := ∑ i, x i^2

theorem energy_nonneg (x : I → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_continuous : Continuous (energy (I:=I)) := by
  unfold energy
  fun_prop

def step (u : ℝ) (w x : I → ℝ) : I → ℝ := (1+u) • x + -(u • w)

omit [Fintype I] in
theorem step_measurable (u : ℝ) (w : I → ℝ) : Measurable (step u w) :=
  by unfold step; fun_prop

private theorem convex_square {u : ℝ} (hu : 0 ≤ u) (x w : ℝ) :
    ((1+u)⁻¹ * (x+u*w))^2 ≤ x^2 + u*w^2 := by
  rw [mul_pow,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have he : (x+u*w)^2 + u*(x-w)^2 = (x^2+u*w^2)*(1+u) := by ring
  apply le_trans (b:=(x^2+u*w^2)*(1+u)) (by
    rw [←he]
    exact le_add_of_nonneg_right (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hu)

private theorem density_bound {u : ℝ} (hu : 0 ≤ u) (w x : I → ℝ) :
    coordinateGaussianDensityReal x ≤
      Real.exp (u*energy w) * coordinateGaussianDensityReal ((1+u)⁻¹ • (x+u • w)) := by
  rw [coordinateGaussianDensityReal,coordinateGaussianDensityReal,energy,Finset.mul_sum,
    Real.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => gaussianPDFReal_nonneg ..)
  intro i _
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul]
  rw [mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by
    linarith only [convex_square hu (x i) (w i),mul_nonneg hu (sq_nonneg (w i))])

private theorem step_density {u : ℝ} (hu : 0 ≤ u) (w : I → ℝ) :
    (law I).map (step u w) = volume.withDensity (fun x : I → ℝ =>
      ENNReal.ofReal (((1+u)^(Fintype.card I))⁻¹ *
        coordinateGaussianDensityReal ((1+u)⁻¹ • (x+u • w)))) := by
  let e := MeasurableEquiv.addRight (-(u • w))
  have he : (volume : Measure (I → ℝ)).map e = volume := map_add_right_eq_self _ _
  have hi (x) : e.symm x = x+u • w := by
    change x - -(u • w) = _
    rw [sub_neg_eq_add]
  have hm₁ : Measurable (fun x : I → ℝ => (1+u) • x) := by fun_prop
  have hm₂ : Measurable (fun x : I → ℝ => (1+u)⁻¹ • x) := by fun_prop
  have hm : Measurable (fun x : I → ℝ => ENNReal.ofReal (((1+u)^(Fintype.card I))⁻¹ *
      coordinateGaussianDensityReal ((1+u)⁻¹ • x))) :=
    (Measurable.const_mul (measurable_coordinateGaussianDensityReal.comp hm₂)
      (((1+u)^(Fintype.card I))⁻¹)).ennreal_ofReal
  change (law I).map (e ∘ (fun x : I → ℝ => (1+u) • x)) = _
  rw [←Measure.map_map e.measurable hm₁,law,
    PrescribedTimes.gaussian_dilation_density (ι:=I) (by positivity : 0 < 1+u),
    map_withDensity_measurableEquiv volume e hm,he]
  simp_rw [hi]

theorem step_domination {u : ℝ} (hu : 0 ≤ u) (w : I → ℝ)
    (hn : (Fintype.card I:ℝ)*u ≤ 1) (hw : u*energy w ≤ 1)
    (E : Set (I → ℝ)) (hE : MeasurableSet E) :
    (law I).real E ≤ Real.exp 2 * (law I).real (step u w ⁻¹' E) := by
  have h₀ : 0 < 1+u := by positivity
  have hj : (1+u)^(Fintype.card I) ≤ Real.exp 1 := by
    apply le_trans _ (Real.exp_le_exp.mpr hn)
    rw [Real.exp_nat_mul,add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have hm : law I ≤ ENNReal.ofReal (Real.exp 2) • (law I).map (step u w) := by
    rw [step_density hu,law,measure_pi_gaussianReal_eq_withDensity,
      ←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    filter_upwards with x
    rw [Pi.smul_apply,smul_eq_mul,←ENNReal.ofReal_mul (Real.exp_pos _).le,←mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply (density_bound hu w x).trans
    apply mul_le_mul_of_nonneg_right _ (coordinateGaussianDensityReal_nonneg _)
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hw) hj (by positivity) (Real.exp_pos _).le
  have h := hm E
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (step_measurable ..) hE] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) h
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh

#print axioms step_domination

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
