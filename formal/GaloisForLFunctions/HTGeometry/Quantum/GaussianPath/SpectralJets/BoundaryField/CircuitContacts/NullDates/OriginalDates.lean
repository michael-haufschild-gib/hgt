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

private theorem before_crossing (n p : ℕ) (x : PrefixIndex n→ℝ) (ε : ℝ)
    {t : ℝ} (ht : t∈Ico 0 (crossingOrigin n p ε x)) : pathGateDistance n p x t<ε := by
  apply lt_of_not_ge
  intro hh
  have hlow : BddBelow (crossingTimes n p ε x) := ⟨0,fun _ h => h.1⟩
  have hhit : t∈crossingTimes n p ε x := ⟨ht.1,hh⟩
  exact ht.2.not_ge (csInf_le hlow hhit)

private theorem level_of_least {f : ℝ→ℝ} (hf : Continuous f) {a ε : ℝ} (ha : 0<a)
    (hm : IsLeast {t : ℝ | 0≤t ∧ ε≤f t} a) : f a=ε := by
  have hlim : Tendsto f (𝓝[<] a) (𝓝 (f a)) := (hf.tendsto a).mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ u in 𝓝[<] a, u∈Ioo 0 a := Ioo_mem_nhdsLT ha
  apply le_antisymm (le_of_tendsto hlim (hI.mono fun u hu => ?_)) hm.1.2
  exact (lt_of_not_ge fun hh => hu.2.not_ge (hm.2 ⟨hu.1.le,hh⟩)).le

private theorem crossing_level (n p : ℕ) (ε : ℝ) (x : PrefixIndex n→ℝ)
    (hp : 0<crossingOrigin n p ε x) : pathGateDistance n p x (crossingOrigin n p ε x)=ε := by
  have hne : (crossingTimes n p ε x).Nonempty := by
    by_contra hh
    have hz : crossingOrigin n p ε x=0 := by
      rw [crossingOrigin,not_nonempty_iff_eq_empty.mp hh,Real.sInf_empty]
    exact hp.ne' hz
  have hc : Continuous (pathGateDistance n p x) := (orbitCircuitDistance_lipschitz (prefixGenerator n x) p).continuous
  exact level_of_least hc hp (crossing_least (n:=n) (j:=p) (η:=ε) (x:=x) hne)

private def avoidsCrossingDates (k : ℕ) (H : selfAdjoint (Register (k+3))) (B : Set ℝ) : Prop :=
  let p := nearHilbertContinuousCircuitBudget (k+3)
  ∀ a>0, orbitCircuitDistance H p a=9/80 → (∀ t∈Ico 0 a, orbitCircuitDistance H p t<9/80) →
    a∉B ∧ ∀ s≤p, firstVisit H a s (1/10)∉B

private theorem prefix_dates_avoid (k s : ℕ) (hs : s≤nearHilbertContinuousCircuitBudget (k+3))
    (u : PathPauliDisorder) (B : Set ℝ)
    (h : avoidsCrossingDates k (prefixGenerator (k+1) (prefixPoint k u)) B)
    (ha : 0<prefixCrossing k u) :
    prefixCrossing k u∉B ∧ prefixDip k s (1/10) u∉B := by
  let p := nearHilbertContinuousCircuitBudget (k+3)
  let x := prefixPoint k u
  let a := prefixCrossing k u
  have hd (t : ℝ) : orbitCircuitDistance (prefixGenerator (k+1) x) p t=pathGateDistance (k+1) p x t := rfl
  have he' := (hd a).trans (crossing_level (k+1) p (9/80) x ha)
  have hpre (t : ℝ) (ht : t∈Ico 0 a) := (hd t).trans_lt (before_crossing (k+1) p x (9/80) ht)
  have hpair := h a ha he' hpre
  exact ⟨hpair.1,hpair.2 s hs⟩

private theorem generator_at_update (k : ℕ) (ω : PathPauliDisorder) (y : ℝ) :
    let i := terminalCoordinate k
    let z := y+ -ω i
    prefixGenerator (k+1) (prefixPoint k (Function.update ω i y))=
      (⟨boundaryHamiltonian ω k z,(boundaryHermitian ω k z).isSelfAdjoint⟩ : selfAdjoint (Register (k+3))) := by
  intro i z
  apply Subtype.ext
  change numberedGenerator (k+1) (fun j => pathPauliDisorderShell (Function.update ω i y)
    (k+1) (pathCoeffEquiv (k+1) j))=boundaryHamiltonian ω k z
  rw [numberedGenerator_shell]
  have hh := boundary_update ω k y 0
  simp only [add_zero,sub_eq_add_neg] at hh
  rw [←hh]
  simp only [i,boundaryHamiltonian,Complex.ofReal_zero,zero_smul,add_zero]

private theorem conditional_updates (k : ℕ) (B : PathPauliDisorder→Set ℝ) (hB : ∀ η, volume (B η)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᵐ y ∂gaussianReal 0 1,
      let u := Function.update ω (terminalCoordinate k) y
      avoidsCrossingDates k (prefixGenerator (k+1) (prefixPoint k u)) (B (eraseTerminal k u)) := by
  filter_upwards [gaussian_conditional_excursion_dates] with ω hw
  let i := terminalCoordinate k
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-ω i)).quasiMeasurePreserving
  have hac : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  filter_upwards [hac.ae_le (hshift.ae (hw k _ (hB (eraseTerminal k ω))))] with y hy
  intro u
  have hη : eraseTerminal k u=eraseTerminal k ω := Function.update_idem ..
  rw [hη,generator_at_update]
  exact hy

/-- Resampling the unrevealed Gaussian coordinate transfers the exclusion
for each field line to the original crossing and dip on the frozen chain. -/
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
    filter_upwards [conditional_updates k (fun x => Prod.mk x ⁻¹' S) hS] with ω hw
    filter_upwards [hw] with y hy
    let u := Function.update ω (terminalCoordinate k) y
    rintro ⟨hpos,hhit⟩
    have hp := prefix_dates_avoid k s hs u (Prod.mk (η u) ⁻¹' S) hy hpos
    exact hhit.elim hp.1 hp.2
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
      0<prefixCrossing k ω →
      (eraseTerminal k ω,prefixCrossing k ω)∉S k ∧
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
