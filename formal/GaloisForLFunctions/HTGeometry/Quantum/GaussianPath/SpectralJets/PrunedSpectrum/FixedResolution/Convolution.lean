import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Kernel
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Band

/-! # A common majorant for every buffered phase target -/

open MeasureTheory Set Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open BoundaryField.NestedPrefixes.SingleObservation
open private torusFejerKernel_eq_modeSum fejerTorusWeight_bounds
  torusFejerKernel_nonneg norm_fourier_int fourier_arg_neg fourier_arg_add from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

variable {I : Type} [Fintype I]

/-- Fourier multiplier of the translated kernel, integrated over
the enlarged target. -/
def coef (M : ℕ) (B : Set (UnitAddTorus I)) (m : I → ℤ) : ℂ :=
  (fejerTorusWeight M m : ℂ) * ∫ z in B, star (UnitAddTorus.mFourier m z)

theorem coef_bound (M : ℕ) (B : Set (UnitAddTorus I)) (m : I → ℤ) :
    ‖coef M B m‖ ≤ volume.real B := by
  obtain ⟨hw,h₁⟩ := fejerTorusWeight_bounds M m
  have h (z : UnitAddTorus I) (_ : z ∈ B) : ‖star (UnitAddTorus.mFourier m z)‖ ≤ 1 := by
    rw [norm_star,UnitAddTorus.mFourier]
    simp only [ContinuousMap.coe_mk,norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => (norm_fourier_int _ _).le
  rw [coef,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  apply (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
  simpa only [one_mul,mul_one,Measure.real] using
    norm_setIntegral_le_of_norm_le_const (measure_lt_top volume B) h

private theorem character_sub (m : I → ℤ) (u z : UnitAddTorus I) :
    star (UnitAddTorus.mFourier m (z-u)) =
      UnitAddTorus.mFourier m u * star (UnitAddTorus.mFourier m z) := by
  have h : UnitAddTorus.mFourier m (z-u) =
      UnitAddTorus.mFourier m z * star (UnitAddTorus.mFourier m u) := by
    simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk]
    rw [star_prod,←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Complex.star_def,←fourier_arg_neg,←fourier_arg_add,Pi.sub_apply,sub_eq_add_neg]
  rw [h,star_mul',star_star,mul_comm]

private theorem shifted_integral (M : ℕ) {B : Set (UnitAddTorus I)} (hB : MeasurableSet B)
    (u : UnitAddTorus I) :
    (∫ z in B, torusFejerKernel M (z-u)) =
      ∫ x in (fun x => u+x) ⁻¹' B, torusFejerKernel M x := by
  let A := (fun x => u+x) ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (continuous_const.add continuous_id).measurable
  have h (z : UnitAddTorus I) :
      B.indicator (fun w => torusFejerKernel M (w-u)) z =
        A.indicator (torusFejerKernel M) (-u+z) := by
    have he : -u+z ∈ A ↔ z ∈ B := by simp only [A,mem_preimage,add_neg_cancel_left]
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz),sub_eq_neg_add]
    rw [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]
  rw [←integral_indicator hB,←integral_indicator hA]
  simp_rw [h]
  exact integral_add_left_eq_self (A.indicator (torusFejerKernel M)) (-u)

variable [DecidableEq I]

private theorem expansion (M : ℕ) (B : Set (UnitAddTorus I)) (u : UnitAddTorus I) :
    (∫ z in B, torusFejerKernel M (z-u)) =
      ∑ m ∈ band I M, (coef M B m * UnitAddTorus.mFourier m u).re := by
  have h (z : UnitAddTorus I) :
      (torusFejerKernel M (z-u) : ℂ) = ∑ m ∈ band I M,
        ((fejerTorusWeight M m : ℂ) * UnitAddTorus.mFourier m u) *
          star (UnitAddTorus.mFourier m z) := by
    rw [show (torusFejerKernel M (z-u) : ℂ) = star (torusFejerKernel M (z-u) : ℂ) by
      rw [Complex.star_def,Complex.conj_ofReal]]
    rw [torusFejerKernel_eq_modeSum, star_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [star_mul',character_sub,←mul_assoc]
    rw [Complex.star_def,Complex.conj_ofReal]
  have hh : ((∫ z in B, torusFejerKernel M (z-u) : ℝ) : ℂ) =
      ∑ m ∈ band I M, coef M B m * UnitAddTorus.mFourier m u := by
    rw [←integral_complex_ofReal]
    simp_rw [h]
    rw [integral_finsetSum _ fun m _ =>
      (((UnitAddTorus.mFourier m).continuous.star.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul,coef,mul_right_comm]
  simpa only [Complex.ofReal_re,Complex.re_sum] using congrArg Complex.re hh

theorem majorant {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] (B : Set (UnitAddTorus I)),
      MeasurableSet B → ∀ (u : UnitAddTorus I) (P : Prop) [Decidable P],
      (P → ∀ x, (∀ i, x i ∈ patch δ) → u+x ∈ B) →
      (if P then 1 else 0 : ℝ) ≤
        ∑ m ∈ band I M, (((b^Fintype.card I:ℝ):ℂ)*coef M B m * UnitAddTorus.mFourier m u).re := by
  obtain ⟨M,hM⟩ := kernel_mass hδ hb
  refine ⟨M,?_⟩
  intro J _ _ B hB u P _ h
  have hb' := zero_lt_one.trans hb
  have hmul (a : ℝ) (c : ℂ) : ((a:ℂ)*c).re = a*c.re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [mul_assoc,hmul]
  rw [← Finset.mul_sum,←expansion,shifted_integral M hB]
  split
  · rename_i hp
    exact hM _ (h hp)
  exact mul_nonneg (by positivity) (integral_nonneg (torusFejerKernel_nonneg M))

#print axioms majorant
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
