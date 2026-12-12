import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws
import Mathlib.MeasureTheory.Integral.Pi

/-! # Local mass of a fixed product Fejér kernel -/

open MeasureTheory Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open BoundaryField.NestedPrefixes.SingleObservation
open private torusFejerKernel_nonneg continuous_unitFejerKernel continuous_torusFejerKernel
  integral_torusFejerKernel_eq_one unitFejerKernel_le_of_chordal_gt from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

/-- Fixed chord error on each circle. -/
def patch (δ : ℝ) : Set UnitAddCircle := {x | ‖fourier 1 x - 1‖ ≤ δ}

private theorem patch_measurable (δ : ℝ) : MeasurableSet (patch δ) :=
  (isClosed_le ((fourier 1).continuous.sub continuous_const).norm continuous_const).measurableSet

private theorem unit_total (M : ℕ) : ∫ x, unitFejerKernel M x = 1 := by
  have h := integral_torusFejerKernel_eq_one (d := Unit) M
  change (∫ x : Unit → UnitAddCircle, ∏ i, unitFejerKernel M (x i)) = 1 at h
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Unit => unitFejerKernel M)] at h
  simpa using h

private theorem unit_mass {δ b : ℝ} (hδ : 0 < δ) (hb : 1 < b) :
    ∃ M : ℕ, 1/b ≤ ∫ x in patch δ, unitFejerKernel M x := by
  have hb' := zero_lt_one.trans hb
  have hp := sub_pos.mpr ((div_lt_iff₀ hb').mpr (by simpa using hb) : 1/b < 1)
  obtain ⟨M,hM⟩ := exists_nat_gt (4/((1-1/b)*δ^2))
  refine ⟨M,?_⟩
  let c := 4/(((M:ℝ)+1)*δ^2)
  have hc : c ≤ 1-1/b := by
    apply (div_le_iff₀ (by positivity)).mpr
    have ht := (div_lt_iff₀ (by positivity : 0 < (1-1/b)*δ^2)).mp hM
    linarith only [ht,mul_nonneg hp.le (sq_nonneg δ)]
  have hI : Integrable (unitFejerKernel M) volume := (continuous_unitFejerKernel M).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hle (x) : ((patch δ)ᶜ).indicator (unitFejerKernel M) x ≤ c := by
    by_cases hx : x ∈ (patch δ)ᶜ
    · rw [indicator_of_mem hx]
      exact unitFejerKernel_le_of_chordal_gt M hδ (lt_of_not_ge hx)
    rw [indicator_of_notMem hx]
    unfold c
    positivity
  have hh := integral_mono (hI.indicator (patch_measurable δ).compl)
    (integrable_const c) hle
  rw [integral_indicator (patch_measurable δ).compl,integral_const,
    Measure.real,UnitAddCircle.measure_univ,ENNReal.toReal_one,one_smul] at hh
  have hs := integral_add_compl (patch_measurable δ) hI
  rw [unit_total] at hs
  linarith only [hh,hs,hc]

/-- The cutoff depends only on the chord radius and the allowed loss
per coordinate. Products cost a factor b per phase, in any dimension. -/
theorem kernel_mass {δ b : ℝ} (hδ : 0 < δ) (hb : 1 < b) :
    ∃ M : ℕ, ∀ {I : Type} [Fintype I] (B : Set (UnitAddTorus I)),
      (∀ x, (∀ i, x i ∈ patch δ) → x ∈ B) →
        1 ≤ b^Fintype.card I * ∫ x in B, torusFejerKernel M x := by
  obtain ⟨M,hM⟩ := unit_mass hδ hb
  have hb' := zero_lt_one.trans hb
  refine ⟨M,?_⟩
  intro I _ B hs
  let A : Set (UnitAddTorus I) := {x | ∀ i, x i ∈ patch δ}
  have ha : MeasurableSet A := by
    rw [show A = ⋂ i, (fun x : UnitAddTorus I => x i) ⁻¹' patch δ by ext; simp [A]]
    exact MeasurableSet.iInter fun i => (patch_measurable _).preimage (measurable_pi_apply i)
  have hi : Integrable (torusFejerKernel (d := I) M) volume :=
    (continuous_torusFejerKernel (d := I) M).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : (∫ x in A, torusFejerKernel M x) ≤ ∫ x in B, torusFejerKernel M x :=
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall (torusFejerKernel_nonneg M))
      (show A ⊆ B from fun _ hx => hs _ hx).eventuallyLE
  apply le_trans _ (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ b^Fintype.card I))
  have he (x : UnitAddTorus I) : A.indicator (torusFejerKernel M) x =
      ∏ i, (patch δ).indicator (unitFejerKernel M) (x i) := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hx i) _).symm)
    rw [indicator_of_notMem hx]
    change ¬∀ i, x i ∈ patch δ at hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [← integral_indicator ha]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : I => (patch δ).indicator (unitFejerKernel M))]
  simp only [integral_indicator (patch_measurable δ), Finset.prod_const,Finset.card_univ,←mul_pow]
  exact one_le_pow₀ ((div_le_iff₀' hb').mp hM)

#print axioms kernel_mass
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
