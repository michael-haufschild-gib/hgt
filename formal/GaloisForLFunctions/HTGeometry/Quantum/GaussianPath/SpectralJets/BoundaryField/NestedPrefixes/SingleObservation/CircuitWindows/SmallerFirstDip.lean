import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.PrecisionDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.JointActions
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FirstCrossing

/-! # First larger-register wait from the first smaller-register fine return -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open PrescribedTimes PrescribedTimes.ShortWindows PrecisionReturns SharpOccupation
noncomputable section

private theorem gaussian_positive_prefix_crossing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, 0<prefixCrossing k ω := by
  obtain ⟨_,hc⟩ := gaussian_hilbert_first_crossing
  filter_upwards [hc] with ω hw
  filter_upwards [hw] with k hk
  let K := k+3
  let P := nearHilbertContinuousCircuitBudget K
  have hP : P≤2^K/(16*(K+1)) := by
    change 2^K/(64*(K+1))≤2^K/(16*(K+1))
    exact Nat.div_le_div_left (by omega) (by positivity)
  obtain ⟨σ,hpos,he,hpre,_⟩ := hk P hP
  have hgen : numberedGenerator (k+1) (prefixPoint k ω)=
      pathHamiltonian (pathPauliDisorderShell ω (k+1)) := numberedGenerator_shell _
  have hd (u : ℝ) : pathGateDistance (k+1) P (prefixPoint k ω) u=orbitCircuitDistance
      ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩ P u := by
    rw [pathGateDistance,hgen]; rfl
  have hσ := crossingOrigin_eq_of_first hpos.le ((hd σ).trans he)
    (fun u hu => (hd u).trans_lt (hpre u hu))
  change 0<crossingOrigin (k+1) P (9/80) (prefixPoint k ω)
  rw [hσ]
  exact hpos

/-- The very first fine return of the smaller prefix starts a doubly
exponential wait at fixed error one tenth on the immediately larger
prefix. Both registers come from the same infinite draw. Each precision
cutoff is deterministic and works for every prescribed finer schedule. -/
theorem gaussian_first_wait_at_smaller_first_dip :
    ∃ (C : ℕ) (δ : ℕ→ℝ), (∀ j, 0<δ j ∧ δ j≤1/((j:ℝ)+1)) ∧
      ∀ (q : ℕ→ℕ) (ε : ℕ→ℝ), (∀ j, 0<ε j) →
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop,
        q j≤(2^(j+3)-3)/16 → ε j≤δ j →
        let K := (j+1)+3
        let D := 2^K
        let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω ((j+1)+1)),isSelfAdjoint_pathHamiltonian _⟩
        let v := prefixDip j (q j) (ε j) ω
        ∀ s≤nearHilbertContinuousCircuitBudget K, firstVisit H v s (1/10)-v∈Ioc ((2:ℝ)^D) ((2:ℝ)^(D^C)) := by
  obtain ⟨C,h⟩ := gaussian_exterior_first_wait
  obtain ⟨T,hT⟩ := h (fun _ _ => 0) (fun _ => measurable_const)
  obtain ⟨δ,hδ,hlate⟩ := gaussian_first_dip_after_deadlines (fun j _ => (T (j+1):ℝ)) (fun _ => measurable_const)
  refine ⟨C,δ,hδ,?_⟩
  intro q ε hε
  let t (k : ℕ) := prefixDip (k-1) (q (k-1)) (ε (k-1))
  have hm (k : ℕ) : Measurable (t k) := measurable_prefixDip _ _ (hε _)
  filter_upwards [hT t hm,hlate,gaussian_positive_prefix_crossing] with ω hω hw hpos
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hω,hw,hpos] with j hlarge hsmall hj hq he
  have hs : prefixPoint j (eraseTerminal (j+1) ω)=prefixPoint j ω := by
    funext i
    change pathPauliDisorderShell (eraseTerminal (j+1) ω) (j+1) _ = pathPauliDisorderShell ω (j+1) _
    rw [shell_before (Nat.lt_succ_self j)]
  have ht : t (j+1) (eraseTerminal (j+1) ω)=prefixDip j (q j) (ε j) ω := by
    unfold t
    rw [show j+1-1=j by omega]
    exact congrArg (fun x => firstVisit (prefixGenerator (j+1) x)
      (crossingOrigin (j+1) (nearHilbertContinuousCircuitBudget (j+3)) (9/80) x) (q j) (ε j)) hs
  change (T (j+1):ℝ)≤t (j+1) (eraseTerminal (j+1) ω) → _ at hlarge
  rw [ht] at hlarge
  simpa only [zero_add] using hlarge (hsmall hj _ hq _ ⟨hε j,he⟩).le

#print axioms gaussian_first_wait_at_smaller_first_dip
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
