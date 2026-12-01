import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FirstEntries
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.PrecisionDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.GaussianLaw

/-! # Conditional null forecasts for the two dates of the actual first excursion -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes NestedPrefixes.SingleObservation PrefixCouplings PrescribedTimes PrescribedTimes.ShortWindows PrecisionReturns
open private crossingTimes crossing_least from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin
noncomputable section

private theorem positive_crossing_spec (n p : ℕ) (x : PrefixIndex n→ℝ) {ε : ℝ}
    (hpos : 0<crossingOrigin n p ε x) :
    let a := crossingOrigin n p ε x
    pathGateDistance n p x a=ε ∧ ∀ t∈Ico 0 a, pathGateDistance n p x t<ε := by
  intro a
  have hne : (crossingTimes n p ε x).Nonempty := by
    by_contra h
    simp only [crossingOrigin,not_nonempty_iff_eq_empty.mp h,Real.sInf_empty,lt_self_iff_false] at hpos
  have h := crossing_least hne
  have hpre (u : ℝ) (hu : u∈Ico 0 a) : pathGateDistance n p x u<ε :=
    lt_of_not_ge fun hh => hu.2.not_ge (h.2 ⟨hu.1,hh⟩)
  have hc : Continuous (fun u => pathGateDistance n p x u) :=
    (continuous_distance n p).comp (show Continuous (fun u : ℝ => (x,u)) from continuous_const.prodMk continuous_id)
  refine ⟨le_antisymm ?_ h.1.2,hpre⟩
  apply le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact (Ioo_mem_nhdsLT hpos).mono fun u hu => (hpre u ⟨hu.1.le,hu.2⟩).le

/-- Resampling the one remaining field preserves the Gaussian chain law. -/
private theorem actual_dates_avoid (k s : ℕ) (hs : s≤nearHilbertContinuousCircuitBudget (k+3))
    (S : Set (PathPauliDisorder×ℝ)) (hm : MeasurableSet S) (hS : ∀ η, volume (Prod.mk η ⁻¹' S)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, 0<prefixCrossing k ω →
      (eraseTerminal k ω,prefixCrossing k ω)∉S ∧ (eraseTerminal k ω,prefixDip k s (1/10) ω)∉S := by
  let σ := prefixCrossing k
  let v := prefixDip k s (1/10)
  let η := eraseTerminal k
  have hσ : Measurable σ := (measurable_crossingOrigin ..).comp (gaussian_pauli_prefix_coordinates_law (k+1)).measurable
  have hv : Measurable v := measurable_prefixDip _ _ (by norm_num)
  have hη : Measurable η := (continuous_eraseTerminal k).measurable
  let A := {ω | 0<σ ω} ∩ ((fun ω => (η ω,σ ω)) ⁻¹' S ∪ (fun ω => (η ω,v ω)) ⁻¹' S)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hσ).inter
    ((hm.preimage (hη.prodMk hσ)).union (hm.preimage (hη.prodMk hv)))
  have hgood : ∀ᵐ ω ∂pathPauliDisorderLaw, ω∈Aᶜ := by
    apply ae_of_resampled_coordinate (gaussianReal 0 1) (terminalCoordinate k) Aᶜ hA.compl
    filter_upwards [gaussian_conditional_excursion_dates] with ω hw
    let i := terminalCoordinate k
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-ω i)).quasiMeasurePreserving
    have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1:ℝ≥0)≠0)
    filter_upwards [hac.ae_le (hshift.ae (hw k _ (hS (η ω))))] with y hy
    let u := Function.update ω i y
    let z := y+ -ω i
    let H : selfAdjoint (Register (k+3)) := ⟨boundaryHamiltonian ω k z,(boundaryHermitian ω k z).isSelfAdjoint⟩
    have hgen : prefixGenerator (k+1) (prefixPoint k u)=H := by
      apply Subtype.ext
      change numberedGenerator (k+1) (prefixPoint k u)=boundaryHamiltonian ω k z
      change numberedGenerator (k+1) (fun j => pathPauliDisorderShell u (k+1) (pathCoeffEquiv (k+1) j)) = _
      rw [numberedGenerator_shell]
      have hh := boundary_update ω k y 0
      simp only [add_zero,sub_eq_add_neg] at hh
      rw [←hh]
      simp only [u,i,boundaryHamiltonian,Complex.ofReal_zero,zero_smul,add_zero]
    have hbefore := positive_crossing_spec (k+1) (nearHilbertContinuousCircuitBudget (k+3)) (prefixPoint k u) (ε:=9/80)
    have herase : η u=η ω := Function.update_idem ..
    intro hbad
    obtain ⟨hpos,hhit⟩ := hbad
    obtain ⟨he,hpre⟩ := hbefore hpos
    have hdist (t : ℝ) : pathGateDistance (k+1) (nearHilbertContinuousCircuitBudget (k+3)) (prefixPoint k u) t=
        orbitCircuitDistance H (nearHilbertContinuousCircuitBudget (k+3)) t := by rw [←hgen]; rfl
    have hpair := hy (σ u) hpos ((hdist _).symm.trans he) (fun t ht => (hdist t).symm.trans_lt (hpre t ht))
    have hdate : v u=firstVisit H (σ u) s (1/10) := congrArg (fun G => firstVisit G (σ u) s (1/10)) hgen
    change (η u,σ u)∈S ∨ (η u,v u)∈S at hhit
    rw [herase,hdate] at hhit
    exact hhit.elim hpair.1 (hpair.2 s hs)
  filter_upwards [hgood] with ω hω hpos
  exact ⟨fun h => hω ⟨hpos,Or.inl h⟩,fun h => hω ⟨hpos,Or.inr h⟩⟩

/-- A measurable family of null date sets based on all revealed coefficients
misses the actual first robust crossing and every subsequent first physical
dip through its gate budget, on the same frozen chain. -/
theorem gaussian_original_excursion_null_dates (S : ℕ→Set (PathPauliDisorder×ℝ))
    (hm : ∀ k, MeasurableSet (S k)) (hS : ∀ k η, volume (Prod.mk η ⁻¹' S k)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        (eraseTerminal k ω,σ)∉S k ∧ ∀ s≤P, (eraseTerminal k ω,firstVisit H σ s (1/10))∉S k := by
  have h (k s : ℕ) : ∀ᵐ ω ∂pathPauliDisorderLaw, s≤nearHilbertContinuousCircuitBudget (k+3) →
      0<prefixCrossing k ω → (eraseTerminal k ω,prefixCrossing k ω)∉S k ∧
        (eraseTerminal k ω,prefixDip k s (1/10) ω)∉S k := by
    by_cases hs : s≤nearHilbertContinuousCircuitBudget (k+3)
    · exact (actual_dates_avoid k s hs (S k) (hm k) (hS k)).mono fun _ hh _ => hh
    · exact .of_forall fun _ hh => (hs hh).elim
  filter_upwards [gaussian_first_crossing_precision_wait,ae_all_iff.mpr fun k => ae_all_iff.mpr (h k)] with ω hc hw
  filter_upwards [hc] with k hk
  intro K H P
  obtain ⟨σ,hpos,he,hpre,_⟩ := hk
  have hgen : prefixGenerator (k+1) (prefixPoint k ω)=H := Subtype.ext (numberedGenerator_shell _)
  have hd (t : ℝ) : pathGateDistance (k+1) P (prefixPoint k ω) t=orbitCircuitDistance H P t := by rw [←hgen]; rfl
  have hσ : prefixCrossing k ω=σ := crossingOrigin_eq_of_first hpos.le ((hd σ).trans he) (fun t ht => (hd t).trans_lt (hpre t ht))
  have ha := hw k 0 (Nat.zero_le P) (hσ.symm ▸ hpos)
  refine ⟨σ,hpos,he,hpre,hσ ▸ ha.1,?_⟩
  intro s hs
  have hb := (hw k s hs (hσ.symm ▸ hpos)).2
  simpa only [prefixDip,hgen,hσ] using hb

#print axioms gaussian_original_excursion_null_dates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
