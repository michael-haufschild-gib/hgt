import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.PhysicalWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.TrajectoryProfiles.ScalarDistance
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion.BudgetDistance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.RecordCount
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.PhysicalBand

/-! # Selected first visits one unit after a strict outside observation -/

open Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
open SharpOccupation ReturnExcursions ReturnSpacing.PhysicalComponents
noncomputable section

/-- Full date 2u is affordable; one time unit earlier even the larger
error 9/80 fails at the same budget. -/
def outsideDates {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) : Set ℝ :=
  {u | 2*u∈visitSet H s (1/10) ∧ 9/80 < orbitCircuitDistance H s (2*u-1)}

/-- A first visit from the outside date is a genuine entry. -/
theorem first_from_outside_unit {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) {t : ℝ}
    (hfit : t∈visitSet H s (1/10)) (hout : 9/80 < orbitCircuitDistance H s (t-1)) :
    let v := PrecisionReturns.firstVisit H (t-1) s (1/10)
    v∈Ioc (t-1) t ∧ Entry (visitSet H s (1/10)) v := by
  intro v
  have hv := PrecisionReturns.firstVisit_isLeast H (t-1) s (by norm_num : (0:ℝ)<1/10)
  have hneq : t-1≠v := by
    intro h
    have hd : orbitCircuitDistance H s v ≤ 1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hv.1.2
    rw [←h] at hd
    linarith only [hout,hd]
  have ht : t-1<v := lt_of_le_of_ne hv.1.1 hneq
  refine ⟨⟨ht,hv.2 ⟨sub_le_self _ zero_le_one,hfit⟩⟩,hv.1.2,v-(t-1),sub_pos.mpr ht,?_⟩
  intro y hy hcheap
  exact hy.2.not_ge (hv.2 ⟨by linarith only [hy.1],hcheap⟩)

/-- Outside the exceptional set the first return from one unit before
the full observation has a hard midpoint window. -/
theorem selected_outside_first {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) {R G u : ℝ}
    (hR : 1≤R) (hu : u∈outsideDates H s) (hgood : u∉missedFirstWindows H R G) :
    let v := PrecisionReturns.firstVisit H (2*u-1) s (1/10)
    v∈Ioc (2*u-1) (2*u) ∧ Entry (visitSet H s (1/10)) v ∧
      IsExcursionWindow H (nearHilbertContinuousCircuitBudget K) (v/2-R) (2*R) G := by
  intro v
  have hv := first_from_outside_unit H s hu.1 hu.2
  refine ⟨hv.1,hv.2,?_⟩
  by_contra hbad
  exact hgood ⟨s,1/10,2*u-1,by norm_num,hu.1,⟨sub_le_sub_left hR _,sub_le_self _ zero_le_one⟩,hbad⟩

/-- A scalar return transports the strict one-unit startup floor at every
budget through a fixed factor above one bond sweep. -/
theorem gaussian_scalar_outside_at_unit_lag :
    ∃ b > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ s : ℕ, (s:ℝ)≤(1+b)*((k+2:ℕ):ℝ) → ∀ t∈visitSet H 0 (1/10),
        3/20 < orbitCircuitDistance H s (t-1) := by
  obtain ⟨b,hb,hstartup⟩ := RepeatedGates.PhysicalBlocks.CollectiveSignals.gaussian_fixed_band_eighth_power
  refine ⟨b,hb,?_⟩
  filter_upwards [hstartup] with ω hs
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hs 1 zero_lt_one)] with k hs
  intro K H s hprice t hfit
  have hneg : 1/4 < orbitCircuitDistance H s (-1) := by
    rw [orbitCircuitDistance_neg_time]
    by_contra! hfit
    have h := hs 1 (show (1:ℝ)∈Icc 1 1 from ⟨le_rfl,le_rfl⟩) s
      ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hfit)
    simp only [one_pow,mul_one] at h
    exact h.not_ge hprice
  have herr := TrajectoryProfiles.scalar_shift_all_distances H hfit s (-1)
  rw [show -1+t=t-1 by ring] at herr
  linarith only [hneg,(abs_le.mp herr).1]

/-- On a typical chain, conditioning on a genuine outside observation
followed one unit later by an affordable date preserves the hard midpoint
window. Through a fixed factor above one bond sweep, the conditioning
event occupies at least the entire scalar-return fraction. -/
theorem gaussian_outside_first_midpoint_windows :
    ∃ b > (0:ℝ), ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let p₀ := volume.real (projectiveContinuousCircuitCaptureTarget e V 0 (1/10))
      let Q := 2^K/64
      let R := (2:ℝ)^(14*Q)/2
      let G := (2:ℝ)^((2^K)^q)
      ∀ s : ℕ, ∃ p : ℝ,
        (∀ o : ℝ→ℝ, Tendsto (fun T => volume.real (outsideDates H s ∩ Icc (o T) (o T+T))/T)
          atTop (𝓝 p)) ∧
        ((s:ℝ)≤(1+b)*((k+2:ℕ):ℝ) → 0<p₀ ∧ p₀≤p) ∧
        (p=0 ∨ ∀ o : ℝ→ℝ, ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
          conditionalShare (missedFirstWindows H R G) (outsideDates H s) (o T) T < 1/(2:ℝ)^(15*Q)+δ) := by
  obtain ⟨b,hb,hunit⟩ := gaussian_scalar_outside_at_unit_lag
  obtain ⟨q,hcond⟩ := gaussian_first_midpoint_conditional
  refine ⟨b,hb,q,?_⟩
  filter_upwards [hcond,hunit,gaussian_path_all_prefixes_maximally_projective] with ω hc hs hmax
  filter_upwards [hc,hs] with k hc hs
  intro K H e V p₀ Q R G s
  let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
  let Φ := RHTower.projectivePhysicalPhaseFlowHom E
  have hi : MaximallyProjectiveEnergy E := maximallyProjectiveEnergy_equiv e.symm (hmax k)
  let A := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  let B := projectiveContinuousCircuitCaptureTarget e V s (9/80)
  let shift := fun θ => θ+Φ (-1)
  let Z := shift ⁻¹' Bᶜ
  let F := A ∩ Z
  have hA := isClosed_projectiveContinuousCircuitCaptureTarget e V s (1/10)
  have hB := isClosed_projectiveContinuousCircuitCaptureTarget e V s (9/80)
  have hshift : Continuous shift := continuous_id.add_const _
  have hF : MeasurableSet F := hA.measurableSet.inter (hB.measurableSet.compl.preimage hshift.measurable)
  have hz : volume (frontier Z)=0 := by
    apply measure_mono_null (hshift.frontier_preimage_subset Bᶜ)
    rw [(measurePreserving_add_right volume (Φ (-1))).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,
      frontier_compl]
    exact PhaseBoundary.spectral_target_null e V E hi s (9/80)
  have hf : volume (frontier F)=0 := measure_mono_null
    ((frontier_inter_subset A Z).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null (PhaseBoundary.spectral_target_null e V E hi s (1/10)) hz)
  have hdates : {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F}=outsideDates H s := by
    ext u
    change (Φ (2*u)∈A ∧ Φ (2*u)+Φ (-1)∉B) ↔ _
    rw [←map_add,←sub_eq_add_neg]
    apply and_congr (physical_circuit_approximation_iff_spectral_capture e H s (1/10) (2*u)).symm
    exact (not_congr (physical_circuit_approximation_iff_spectral_capture e H s (9/80) (2*u-1)).symm).trans
      ((not_congr (hasProjectiveCircuitApproximation_iff_infDist ..)).trans not_le)
  have hlimit (o : ℝ→ℝ) := full_date_fraction E hi F hF hf o
  simp_rw [hdates] at hlimit
  refine ⟨volume.real F,hlimit,?_,?_⟩
  · intro hprice
    let F₀ := projectiveContinuousCircuitCaptureTarget e V 0 (1/10)
    have h₀ := full_date_fraction E hi F₀ (isClosed_projectiveContinuousCircuitCaptureTarget e V 0 (1/10)).measurableSet
      (PhaseBoundary.spectral_target_null e V E hi 0 (1/10)) (fun _ => 0)
    have hsub : {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F₀} ⊆ outsideDates H s := by
      intro u hu
      have hfit := (physical_circuit_approximation_iff_spectral_capture e H 0 (1/10) (2*u)).mpr hu
      have hout := hs s hprice (2*u) hfit
      obtain ⟨c,hc,C,hC,he⟩ := hfit
      refine ⟨⟨c,hc,C,hC.trans (Nat.zero_le _),he⟩,?_⟩
      exact lt_trans (by norm_num) hout
    refine ⟨affordable_mass e H 0 (by norm_num),le_of_tendsto_of_tendsto h₀ (hlimit (fun _ => 0)) ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hsub)
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) hT.le
  · by_cases hp : volume.real F=0
    · exact Or.inl hp
    right
    intro o δ hδ
    have h := hc F hF hf (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)) o δ hδ
    rwa [←hdates]

#print axioms gaussian_outside_first_midpoint_windows
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
