import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.FiniteBranches
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.Depth.Kinematics.ClosingSpeed
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.FiniteWindows

/-! # The first scalar return is within one spectral beat of a strictly affordable collision -/

open Set MeasureTheory Filter Real Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
open EmptyVisitFlux SharpOccupation PrecisionReturns
open private strict_of_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.FiniteBranches
open private first_at_nearby_width from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.SelectedGap
open private at_arc_entry from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.ScalarBranch
open private arc_inverse from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry
noncomputable section

/-- At the first attaining date of an interior record minimum, an
injective phase configuration would allow further immediate descent. -/
private theorem collision_at_record {K : ℕ} (H : selfAdjoint (PrecisionReturns.Register K))
    {a b d : ℝ} (hd : d∈Ioo (0:ℝ) (sqrt 2)) (hout : d<orbitCircuitDistance H 0 a)
    (hmin : ∀ t∈Icc a b, d≤orbitCircuitDistance H 0 t)
    (hbefore : firstVisit H a 0 d < b) :
    ¬Function.Injective (flow (fun j => -H.2.isHermitian.eigenvalues j/(2*π)) (firstVisit H a 0 d)) := by
  intro hi
  let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
  let z := firstVisit H a 0 d
  let r := physicalArc d
  have hr := physicalArc_spec hd.1 hd.2
  have hentry := (FirstGate.first_empty_entry_of_outside H hd.1 hd.2 hout).2
  obtain ⟨i,j,hface⟩ := (entry_iff_closed_face w hr.1.1.le hr.1.2).mp hentry
  have hf := strict_of_injective w hi hface
  have hclock := first_at_nearby_width H a hd.1 hd.2 hout hf
  let u (q : ℝ) := z+(r-q)/(w i-w j)
  have hc : Continuous u := continuous_const.add ((continuous_const.sub continuous_id).div_const _)
  have hu : u r<b := by simpa only [u,sub_self,zero_div,add_zero] using hbefore
  have hpre : ∀ᶠ q in 𝓝 r, u q<b := hc.continuousAt.tendsto.eventually_lt_const hu
  have hleft : ∀ᶠ q in 𝓝[<] r, q∈Ioo (0:ℝ) r := Ioo_mem_nhdsLT hr.1.1
  obtain ⟨q,hq,hdate,hub⟩ := (hleft.and
    ((hclock.and hpre).filter_mono nhdsWithin_le_nhds)).exists
  have hqr : q∈Ioo (0:ℝ) (1/2) := ⟨hq.1,hq.2.trans hr.1.2⟩
  obtain ⟨he,_⟩ := arc_inverse hqr
  have hless : zeroGateArcTolerance q<d :=
    (strictMonoOn_zeroGateArcTolerance (Ioo_subset_Icc_self hqr) (Ioo_subset_Icc_self hr.1) hq.2).trans_eq hr.2
  have hfirst := (firstVisit_isLeast H a 0 he.1).1
  have hs : firstVisit H a 0 (zeroGateArcTolerance q)<b := hdate.trans_lt hub
  exact hless.not_ge ((hmin _ ⟨hfirst.1,hs.le⟩).trans ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hfirst.2))

private theorem first_collision_brackets (e : ℝ) (he : e∈Ioo (0:ℝ) (sqrt 2)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a → ∀ i j, w j<w i → ∀ L>2*physicalArc e,
        let v := firstVisit H a 0 e
        ∃ u∈Ioo v (v+L/(w i-w j)), IsLeast {t | a≤t ∧ orbitCircuitDistance H 0 t<e ∧
          ¬Function.Injective (flow w t)} u := by
  classical
  filter_upwards [EmptyVisitFlux.Subdivisions.DetunedWindows.gaussian_first_scalar_strict_interior e he.1 he.2,
    UntouchedSites.gaussian_compact_gate_floor,gaussian_path_all_prefixes_maximally_projective] with ω hs hfloor hspec k
  intro K H w a ha hout i j hij L hL v
  let g := w i-w j
  let B := v+L/g
  let r := physicalArc e
  let D := orbitCircuitDistance H 0
  have hg : 0<g := sub_pos.mpr hij
  have hv := firstVisit_isLeast H a 0 he.1
  have hve : D v≤e := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hv.1.2
  have hr := physicalArc_spec he.1 he.2
  have hvB : v<B := lt_add_of_pos_right _ (div_pos ((mul_pos two_pos hr.1.1).trans hL) hg)
  have hB : 0<B := (ha.trans_le hv.1.1).trans hvB
  obtain ⟨b,hb,houtb⟩ : ∃ b∈Icc v B, e<D b := by
    by_contra! hall
    have hy (t) (ht : t∈Icc v B) : flow w t∈enclosingUnitArc r := (physical_visit H he.1 he.2 t).mpr
      ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr (hall t ht))
    have hh := travel_until_depth w hr.1.1.le le_rfl hr.1.2
      hvB.le hy (hy B ⟨hvB.le,le_rfl⟩) i j
    change (v+L/g-v)*g ≤ r+r at hh
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hg.ne'] at hh
    change 2*r<L at hL
    linarith only [hL,hh]
  have hvb : v<b := hb.1.lt_of_ne fun hh => houtb.not_ge (hh ▸ hve)
  have hright : ∀ᶠ y in 𝓝[>] (0:ℝ), y∈Ioo (0:ℝ) (b-v) := Ioo_mem_nhdsGT (sub_pos.mpr hvb)
  obtain ⟨y,hy,hcheap⟩ := (hright.and (hs k a ha hout)).exists
  have hyb : v+y∈Icc a b := ⟨hv.1.1.trans (le_add_of_nonneg_right hy.1.le),by linarith only [hy.2]⟩
  have hab := hv.1.1.trans hb.1
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (orbitCircuitDistance_lipschitz H 0).continuous.continuousOn
  let d := D m
  have hde : d<e := (hmin hyb).trans_lt hcheap
  obtain ⟨κ,hκ,hfloor⟩ := hfloor k a b ha hab
  have hd : 0<d := hκ.trans (lt_of_not_ge fun hh => hfloor m hm 0 (by omega)
    ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hh))
  let z := firstVisit H a 0 d
  have hz := firstVisit_isLeast H a 0 hd
  have hzm : z ≤ m := hz.2 ⟨hm.1,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr le_rfl⟩
  have hmb : m<b := hm.2.lt_of_ne fun hh => houtb.not_ge (hh ▸ hde.le)
  have hzb := hzm.trans_lt hmb
  have hcol := collision_at_record H ⟨hd,hde.trans he.2⟩ (hde.trans hout)
    (fun _ ht => hmin ht) hzb
  have hdz : D z<e := ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hz.1.2).trans_lt hde
  have hw : Function.Injective w := by
    intro l m h
    apply (maximallyProjectiveEnergy_neg (hspec k)).injective
    exact (div_left_inj' (ne_of_gt (by positivity : (0:ℝ)<2*π))).mp h
  let F := (collisionDates w B).filter (fun t => a≤t ∧ D t<e)
  have hzF : z∈F := Finset.mem_filter.mpr ⟨(mem_collisionDates w hw hB.le).mpr
    ⟨ha.trans_le hz.1.1,hzb.le.trans hb.2,hcol⟩,hz.1.1,hdz⟩
  let u := F.min' ⟨z,hzF⟩
  obtain ⟨hu,hau,hdu⟩ := Finset.mem_filter.mp (F.min'_mem ⟨z,hzF⟩)
  have huc := ((mem_collisionDates w hw hB.le).mp hu).2.2
  have hub : u<B := (F.min'_le z hzF).trans_lt (hzb.trans_le hb.2)
  have hvu : v≤u := hv.2 ⟨hau,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr hdu.le⟩
  have hlevel : D v=e := by
    have hentry := (FirstGate.first_empty_entry_of_outside H he.1 he.2 hout).2
    exact (at_arc_entry H hr.1 hentry).trans hr.2
  have hvu' : v<u := hvu.lt_of_ne fun hh => hdu.ne ((congrArg D hh).symm.trans hlevel)
  refine ⟨u,⟨hvu',hub⟩,⟨hau,hdu,huc⟩,?_⟩
  rintro t ⟨hat,hdt,hct⟩
  by_cases h : t≤B
  · exact F.min'_le _ (Finset.mem_filter.mpr ⟨(mem_collisionDates w hw hB.le).mpr
      ⟨ha.trans_le hat,h,hct⟩,hat,hdt⟩)
  · exact hub.le.trans (le_of_not_ge h)

/-- From every positive outside origin the first strictly affordable
spectral collision follows the actual first scalar fit by at most two arc
widths divided by any positive gap, including the full spectral bandwidth. -/
theorem gaussian_first_affordable_collision (e : ℝ) (he : e∈Ioo (0:ℝ) (sqrt 2)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a → ∀ i j, w j<w i →
        let v := firstVisit H a 0 e
        ∃ u, IsLeast {t | a≤t ∧ orbitCircuitDistance H 0 t<e ∧ ¬Function.Injective (flow w t)} u ∧
          v<u ∧ (u-v)*(w i-w j)≤2*physicalArc e := by
  filter_upwards [first_collision_brackets e he] with ω hω k
  intro K H w a ha hout i j hij v
  let g := w i-w j
  have hg : 0<g := sub_pos.mpr hij
  have hr := (physicalArc_spec he.1 he.2).1.2
  have h := hω k a ha hout i j hij
  obtain ⟨u,hu,hleast⟩ := h 1 (by linarith only [hr])
  refine ⟨u,hleast,hu.1,?_⟩
  by_contra! hbig
  obtain ⟨z,hz,hfirst⟩ := h ((u-v)*g) hbig
  have heq := hleast.unique hfirst
  have hlt := hz.2
  change z<v+(u-v)*g/g at hlt
  rw [mul_div_cancel_right₀ _ hg.ne',←heq] at hlt
  linarith only [hlt]

#print axioms gaussian_first_affordable_collision
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
