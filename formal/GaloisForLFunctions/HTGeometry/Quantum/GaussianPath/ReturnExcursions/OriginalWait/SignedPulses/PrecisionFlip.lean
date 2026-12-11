import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortTimeProducts.GaussianPacking
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.SignedPulses.Orientation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.SelectedGap
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.FiniteWindows

/-! # Tightening precision reverses the cheapest signed Hamiltonian pulse -/
open Set Matrix Filter MeasureTheory Real Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.SignedPulses
open PrecisionReturns SharpOccupation
open private positive_width from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortTimeProducts.GaussianPacking
open private arc_inverse from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry
noncomputable section

/-- On any bounded backward-time interval the projective target at a
positive date has a positive separation from every physical pulse. -/
private theorem bounded_backward {N : ℕ} (H : selfAdjoint (PrecisionReturns.Register N))
    (hI : 3≤Fintype.card (Fin N→Bool)) (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    {v : ℝ} (hv : 0<v) (B : ℝ) (hb : 0≤B) :
    ∃ δ>0, ∀ t∈Icc (-B) 0, ¬pulseFit H v t δ 0 := by
  let f (t : ℝ) := orbitCircuitDistance H 0 (v-t)
  have hc : Continuous f := (orbitCircuitDistance_lipschitz H 0).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (neg_nonpos.mpr hb)) hc.continuousOn
  have hp : 0<f t := by
    apply lt_of_not_ge
    intro he
    obtain ⟨z,_,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 0).mpr he
    rw [zeroGateCircuit_eval C hC] at hfit
    apply UntouchedSites.no_scalar_time (fun _ => false) hI H hi (show v-t≠0 by linarith only [hv,ht.2]) z
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hfit)
  refine ⟨f t/2,half_pos hp,?_⟩
  intro s hs hfit
  have h := (hasProjectiveCircuitApproximation_iff_infDist _ 0 (f t/2)).mp ((pulse_iff ..).mp hfit)
  change f s≤f t/2 at h
  exact (half_lt_self hp).not_ge ((hmin hs).trans h)

/-- Every pulse no longer than the exact forward pulse converges to
the observed date as the allowed error shrinks, including at the first return. -/
theorem gaussian_short_pulses_recover_date :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let H : selfAdjoint (PrecisionReturns.Register N) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ v>0, ∀ η>0, ∃ δ>0, ∀ t e : ℝ, |t| ≤ v → e ≤ δ → pulseFit H v t e 0 → |t-v| < η := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro N H v hv η hη
  have hI : 3 ≤ Fintype.card (Fin N→Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (by norm_num : 3 ≤ 2^3).trans (Nat.pow_le_pow_right (by norm_num) (by dsimp [N]; omega))
  obtain ⟨δ,hδ,hmiss⟩ := bounded_backward H hI (hspec k) hη (2*v) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t e ht he hf
  by_contra! hn
  obtain ⟨hleft,hright⟩ := abs_le.mp ht
  rw [abs_of_nonpos (sub_nonpos.mpr hright)] at hn
  let u := t-v+η
  have hu : u∈Icc (-(2*v)) 0 := by constructor <;> dsimp only [u] <;> linarith only [hleft,hη,hn]
  apply hmiss u hu
  apply (pulse_iff H η u δ 0).mpr
  rw [show η-u=v-t by dsimp only [u]; ring]
  obtain ⟨z,hz,C,hC,hfit⟩ := (pulse_iff H v t e 0).mp hf
  exact ⟨z,hz,C,hC,hfit.trans he⟩

/-- At the actual first scalar return, the unique shortest pulse at a
slightly tighter angular width points backwards and its length is exactly
the width lost divided by the closing gap. At high precision no bounded
backward pulse succeeds; the positive pulse at the observed date is exact. -/
theorem gaussian_first_pulse_reversal :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let H : selfAdjoint (PrecisionReturns.Register N) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget N
      let r := physicalArc (1/10)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ i j, let g := (H.2.isHermitian.eigenvalues j-H.2.isHermitian.eigenvalues i)/(2*π)
          0<g ∧ pulseFit H v v 0 0 ∧ (∀ B≥(0:ℝ), ∃ δ>0, ∀ t∈Icc (-B) 0, ¬pulseFit H v t δ 0) ∧
          ∀ᶠ q : ℝ in 𝓝 r, q<r →
            let d := (r-q)/g
            0<d ∧ pulseFit H v (-d) (zeroGateArcTolerance q) 0 ∧
              ∀ t : ℝ, pulseFit H v t (zeroGateArcTolerance q) 0 → |t|≤d → t= -d := by
  filter_upwards [PrecisionResponse.gaussian_original_scalar_precision_readings,
    gaussian_path_all_prefixes_maximally_projective] with ω hω hspec
  filter_upwards [hω] with k hk
  intro N H P r
  obtain ⟨σ,hσ,hlevel,hpre,hs⟩ := hk
  refine ⟨σ,hσ,hlevel,hpre,?_⟩
  intro v
  obtain ⟨i,j,m,hij,_,htie,hq⟩ := hs
  let g := (H.2.isHermitian.eigenvalues j-H.2.isHermitian.eigenvalues i)/(2*π)
  have hgap : -H.2.isHermitian.eigenvalues i/(2*π)-(-H.2.isHermitian.eigenvalues j/(2*π))=g := by
    dsimp only [g]; ring
  have hg : 0<g := hgap ▸ sub_pos.mpr hij
  have hout : (1:ℝ)/10<orbitCircuitDistance H 0 σ := by
    apply lt_of_not_ge
    intro hh
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 (1/10)).mpr hh
    have hP : HasProjectiveCircuitApproximation N (1/10) P (unitaryEvolution H.val σ) :=
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    have hd := (hasProjectiveCircuitApproximation_iff_infDist _ P (1/10)).mp hP
    change orbitCircuitDistance H P σ≤1/10 at hd
    linarith only [hd,hlevel]
  have he : (1/10:ℝ)<sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hav : σ<v := (FirstGate.first_empty_entry_of_outside H (by norm_num) he hout).1
  have hI : 3≤Fintype.card (Fin N→Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (by norm_num : 3 ≤ 2^3).trans (Nat.pow_le_pow_right (by norm_num) (by dsimp [N]; omega))
  refine ⟨i,j,hg,?_,bounded_backward H hI (hspec k) (hσ.trans hav),?_⟩
  · apply (pulse_iff ..).mpr
    refine ⟨1,norm_one,TwoQubitCircuit.one N,by rfl,?_⟩
    simp [TwoQubitCircuit.one_eval,unitaryEvolution]
  · have hr := (physicalArc_spec (by norm_num : 0<(1/10:ℝ)) he).1
    have hc : Continuous (fun q : ℝ => (r-q)/g) := (continuous_const.sub continuous_id).div_const _
    have hlt := hc.continuousAt.tendsto.eventually_lt_const (show (r-r)/g<v-σ by
      rw [sub_self,zero_div]; exact sub_pos.mpr hav)
    filter_upwards [hq,hlt,Ioo_mem_nhds hr.1 hr.2] with q hqt hsmall hqr
    intro hq' d
    have hd : 0<d := div_pos (sub_pos.mpr hq') hg
    let vq := firstVisit H σ 0 (zeroGateArcTolerance q)
    have hq₁ := hqt.1
    change vq*(-H.2.isHermitian.eigenvalues i/(2*π)-(-H.2.isHermitian.eigenvalues j/(2*π)))+q=(m:ℝ) at hq₁
    rw [hgap] at hq₁
    change v*(-H.2.isHermitian.eigenvalues i/(2*π)-(-H.2.isHermitian.eigenvalues j/(2*π)))+r=(m:ℝ) at htie
    rw [hgap] at htie
    have htime : vq=v+d := by
      have hh : d*g=r-q := div_mul_cancel₀ _ hg.ne'
      apply (mul_right_cancel₀ hg.ne')
      rw [add_mul,hh]
      linarith only [hq₁,htie]
    have hleast := firstVisit_isLeast H σ 0 (arc_inverse hqr).1.1
    refine ⟨hd,(pulse_iff ..).mpr (by rw [sub_neg_eq_add,←htime]; exact hleast.1.2),?_⟩
    intro t hfit hshort
    have hs : σ≤v-t := by linarith only [(le_abs_self t).trans hshort,hsmall]
    have hbeg := hleast.2 ⟨hs,(pulse_iff ..).mp hfit⟩
    change vq≤v-t at hbeg
    rw [htime] at hbeg
    linarith only [hbeg,(abs_le.mp hshort).1]


/-- At sufficiently small error, every successful pulse of length at most
the target date lies in a single interval. Its lower endpoint is the unique
shortest pulse and is determined exactly by the spectral bandwidth. -/
theorem gaussian_fine_pulse_interval :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let H : selfAdjoint (PrecisionReturns.Register N) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let W := circuitHamiltonianSpectralWidth H
      ∀ v>0, ∀ᶠ e : ℝ in 𝓝 0, 0≤e →
        let d := 4*arcsin (e/2)/W
        0<v-d ∧ {t : ℝ | |t|≤v ∧ pulseFit H v t e 0}=Icc (v-d) v := by
  filter_upwards [gaussian_short_pulses_recover_date,gaussian_path_all_prefixes_maximally_projective] with ω hr hi k
  intro N H W v hv
  have hW : 0<W := positive_width H (hi k)
  have hradius : 0<π/W := div_pos pi_pos hW
  obtain ⟨δ,hδ,hrecover⟩ := hr k v hv (π/W) hradius
  let d (e : ℝ) := 4*arcsin (e/2)/W
  have hc : Continuous d := (continuous_const.mul (continuous_arcsin.comp (continuous_id.div_const 2))).div_const W
  have hzero : d 0 < min v (π/W) := by
    simpa only [d,zero_div,arcsin_zero,mul_zero] using lt_min hv hradius
  have hlim := hc.continuousAt.tendsto.eventually_lt_const hzero
  filter_upwards [hlim,Iio_mem_nhds hδ,Iio_mem_nhds (by norm_num : (0:ℝ)<2)] with e hlim heδ he2
  intro he l
  change d e < min v (π/W) at hlim
  have hlen : 0<v-l := sub_pos.mpr (hlim.trans_le (min_le_left ..))
  have hlocal {t : ℝ} (ht : t≤v) (hr : v-t≤π/W) : pulseFit H v t e 0 ↔ v-l≤t := by
    have ha : |v-t|=v-t := abs_of_nonneg (sub_nonneg.mpr ht)
    have hdom : |v-t| * circuitHamiltonianSpectralWidth H≤π := by
      rw [ha]
      exact (le_div_iff₀ hW).mp hr
    have h := zeroGateApproximation_iff_spectralArc H ⟨v-t,hdom⟩ ⟨e,he,he2.le⟩
    change HasProjectiveCircuitApproximation N e 0 (unitaryEvolution H.val (v-t)) ↔
      |v-t| * W≤4*arcsin (e/2) at h
    rw [pulse_iff,h,ha,←le_div_iff₀ hW]
    change v-t≤l ↔ v-l≤t
    exact ⟨fun h => by linarith only [h],fun h => by linarith only [h]⟩
  refine ⟨hlen,Set.ext (fun t => ?_)⟩
  constructor
  · rintro ⟨ht,hf⟩
    have hut := (abs_le.mp ht).2
    have hclose := hrecover t e ht heδ.le hf
    rw [abs_of_nonpos (sub_nonpos.mpr hut)] at hclose
    exact ⟨(hlocal hut (by linarith only [hclose])).mp hf,hut⟩
  · rintro ⟨hl,hu⟩
    have ht : |t|≤v := by rwa [abs_of_nonneg (hlen.le.trans hl)]
    have hr : v-t≤π/W := (sub_le_comm.mp hl).trans (hlim.trans_le (min_le_right ..)).le
    exact ⟨ht,(hlocal hu hr).mpr hl⟩

#print axioms gaussian_fine_pulse_interval

#print axioms gaussian_short_pulses_recover_date
#print axioms gaussian_first_pulse_reversal
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.SignedPulses
