import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Blind.Plane

/-! # A common exceptional set on almost every field plane

Only failure of the uniform local bound is integrated over the
fields. Selecting the forecasts themselves need not be measurable. -/

open Set MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
noncomputable section
open Dephasing.PairedFields
variable {n : ℕ}
open scoped ENNReal

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

theorem avoid {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : ℕ → Set X) (C : ℝ)
    (h : ∀ᶠ k in atTop, μ (A k) ≤ ENNReal.ofReal (C*(1/((k+3:ℕ):ℝ)^2))) :
    ∀ᵐ z ∂μ, ∀ᶠ k in atTop, z ∉ A k := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  let E (k : ℕ) := if m ≤ k then A k else ∅
  have hE (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (C*(1/((k+3:ℕ):ℝ)^2)) := by
    by_cases hk : m ≤ k
    · rw [show E k = A k from if_pos hk]
      exact hm k hk
    rw [show E k = ∅ from if_neg hk,measure_empty]
    exact bot_le
  have hs := (summable_nat_add_iff 3).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have hh : ∀ᵐ z ∂μ, ∀ᶠ k in atTop, z ∉ E k :=
    ae_eventually_notMem (ne_top_of_le_ne_top (hs.mul_left C).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hE))
  filter_upwards [hh] with z hz
  filter_upwards [hz,eventually_ge_atTop m] with k hk hm'
  rwa [show E k = A k from if_pos hm'] at hk

private theorem measurable_frame (n : ℕ) :
    Measurable (fun z : Arrays × ℝ => frame n z.2 z.1) := by
  have h₀ := (observation_law n (a:=1) (b:=0) (by norm_num)).measurable
  have ha : Measurable (fun z : Arrays × ℝ => normalize z.2) := by
    unfold normalize
    fun_prop
  apply measurable_pi_lambda
  intro i
  have hm := ((measurable_pi_apply i).comp h₀).comp
    (measurable_fst : Measurable (Prod.fst : Arrays × ℝ → Arrays))
  change Measurable fun z : Arrays × ℝ =>
    (1*pathPauliDisorderShell z.1.1 n i+0*pathPauliDisorderShell z.1.2 n i,
     0*pathPauliDisorderShell z.1.1 n i-1*pathPauliDisorderShell z.1.2 n i) at hm
  simp only [one_mul,zero_mul,add_zero,zero_sub] at hm
  have hx := measurable_fst.comp hm
  have hy := (measurable_snd.comp hm).neg
  change Measurable (fun z : Arrays × ℝ => - -pathPauliDisorderShell z.1.2 n i) at hy
  simp only [neg_neg] at hy
  change Measurable (fun z : Arrays × ℝ =>
    (normalize z.2*pathPauliDisorderShell z.1.1 n i +
      -(normalize z.2*z.2)*pathPauliDisorderShell z.1.2 n i,
     -(normalize z.2*z.2)*pathPauliDisorderShell z.1.1 n i -
       normalize z.2*pathPauliDisorderShell z.1.2 n i))
  exact ((ha.mul hx).add ((ha.mul measurable_snd).neg.mul hy)).prodMk
    (((ha.mul measurable_snd).neg.mul hx).sub (ha.mul hy))

private def exceptional (B : Set (FieldPair n)) :=
  {z : Arrays × ℝ | z.2 ∈ Icc (0:ℝ) 1 ∧ frame n z.2 z.1 ∈ B}

private theorem total {B : Set (FieldPair n)} (hm : MeasurableSet B) :
    (twoChains.prod volume) (exceptional B) = (pairLaw n) B := by
  let I := Icc (0:ℝ) 1
  have hE : MeasurableSet (exceptional B) :=
    (measurableSet_Icc.preimage measurable_snd).inter (hm.preimage (measurable_frame n))
  have h (a : ℝ) : twoChains ((fun z => (z,a)) ⁻¹' exceptional B) =
      I.indicator (fun _ => pairLaw n B) a := by
    by_cases ha : a ∈ I
    · rw [indicator_of_mem ha,show (fun z => (z,a)) ⁻¹' exceptional B = frame n a ⁻¹' B from
        Set.ext fun _ => and_iff_right ha]
      exact (frame_law n a).measure_preimage hm.nullMeasurableSet
    rw [indicator_of_notMem ha,show (fun z => (z,a)) ⁻¹' exceptional B = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ hz => ha hz.1,measure_empty]
  rw [Measure.prod_apply_symm hE]
  simp_rw [h]
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Icc),setLIntegral_const]
  simp only [I,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]

theorem typical {B : ∀ k, Set (FieldPair (k+1))} (hm : ∀ k, MeasurableSet (B k))
    (C : ℝ) (h : ∀ᶠ k in atTop, (pairLaw (k+1)).real (B k) ≤ C*(1/((k+3:ℕ):ℝ)^2)) :
    ∀ᵐ z ∂twoChains, ∀ᵐ a : ℝ ∂volume, a ∈ Icc (0:ℝ) 1 →
      ∀ᶠ k in atTop, frame (k+1) a z ∉ B k := by
  have h' : ∀ᵐ z ∂twoChains.prod volume, ∀ᶠ k in atTop, z ∉ exceptional (B k) := by
    apply avoid _ C
    filter_upwards [h] with k hk
    rw [total (hm k)]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal hk)
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with z hz
  filter_upwards [hz] with a ha h₀
  exact ha.mono fun _ h₁ h₂ => h₁ ⟨h₀,h₂⟩

#print axioms typical

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
