import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Rays
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Schedule

/-! # Simultaneous delays from a list of covariant origins -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
open PrescribedTimes PrescribedTimes.ResonantDraws SharpOccupation
noncomputable section
open FiniteDates
open PrescribedTimes.ShortWindows
open scoped ENNReal

open private schedule_price from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Schedule

private theorem eventual_good : ∀ᵐ ω ∂pathPauliDisorderLaw,
    ∀ᶠ k : ℕ in atTop, prefixPoint k ω ∈ good (k+1) := by
  filter_upwards [gaussian_separation] with ω hw
  filter_upwards [hw] with k hk
  have he : FiniteDates.labels (k+1) (prefixPoint k ω) = fun l => pathPauliDisorderShell ω (k+1) l := by
    funext l
    exact congrArg (pathPauliDisorderShell ω (k+1)) ((pathCoeffEquiv (k+1)).apply_symm_apply l)
  change FiniteDates.labels (k+1) (prefixPoint k ω) ∉ fails (k+1)
  rw [he]
  exact not_not.mpr hk

/-- Any prescribed triangular array of at most 2^(K+⌊K/16⌋) delays
eventually avoids the whole circuit set, with an individual covariant origin for each delay. -/
theorem schedule {I : ℕ → Type} [∀ k, Fintype (I k)]
    (t : ∀ k, I k → ℝ) (o : ∀ k, I k → (PrefixIndex (k+1) → ℝ) → ℝ)
    (ho : ∀ k i, Measurable (o k i))
    (hcov : ∀ k i, ∀ a > (0:ℝ), ∀ x, a*o k i (a • x)=o k i x)
    (hN : ∀ᶠ k in atTop, Fintype.card (I k) ≤ 2^(k+3+(k+3)/16))
    (ht : ∀ k i, cutoff (k+3) ≤ t k i) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ∀ i,
      1/8 < pathGateDistance (k+1) (budget (k+3)) (prefixPoint k ω)
        (o k i (prefixPoint k ω)+t k i) := by
  let E (k : ℕ) (i : I k) := good (k+1) ∩
    {y | pathGateDistance (k+1) (budget (k+3)) y (o k i y+t k i) ≤ 1/8}
  let F k := ⋃ i, prefixPoint k ⁻¹' E k i
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hprice : ∀ᶠ k in atTop,
      pathPauliDisorderLaw (F k) ≤ ENNReal.ofReal (1/((k+3:ℕ):ℝ)^2) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually snapshot_price,hN,
      eventually_ge_atTop 4096] with k hk hn hk'
    let K := k+3
    have hi (i) : pathPauliDisorderLaw.real (prefixPoint k ⁻¹' E k i)
        ≤ 1/(2:ℝ)^(K+K/12) := by
      have hm : MeasurableSet (E k i) := (good_measurable _).inter
        (measurable_origin_event _ _ _ _ _ (ho k i))
      exact ((gaussian_pauli_prefix_coordinates_law (k+1)).measureReal_preimage
        hm.nullMeasurableSet).trans_le (hk _ (ho k i) (hcov k i) _ (ht k i))
    apply (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    apply ENNReal.ofReal_le_ofReal
    change pathPauliDisorderLaw.real (F k) ≤ _
    apply (measureReal_iUnion_fintype_le _).trans
    apply (Finset.sum_le_sum (fun i _ => hi i)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact schedule_price (by omega : 4096 ≤ k+3) hn
  obtain ⟨N,hbound⟩ := eventually_atTop.1 hprice
  let A k := if N ≤ k then F k else ∅
  have hm (k : ℕ) : pathPauliDisorderLaw (A k) ≤ ENNReal.ofReal (1/((k+3:ℕ):ℝ)^2) := by
    by_cases h : N ≤ k
    · simpa only [A,if_pos h] using hbound k h
    · rw [show A k = ∅ by simp only [A,if_neg h],measure_empty]
      exact bot_le
  have hs := (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have hav : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ A k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm)
  filter_upwards [hav,eventual_good] with ω hw hg
  filter_upwards [hw,hg,eventually_ge_atTop N] with k hk hgood hn i
  apply lt_of_not_ge
  intro h
  apply hk
  rw [show A k = F k by simp only [A,if_pos hn]]
  exact mem_iUnion.mpr ⟨i,hgood,h⟩

#print axioms schedule
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
