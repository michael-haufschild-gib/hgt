import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.MatrixContacts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.DifferenceLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CrossingDates

/-! # Conditional singular mass of the original elapsed waits at all physical budgets -/

open Set Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open PrecisionReturns PhaseBoundary.FiniteCertificates
noncomputable section

/-- After all but one field are fixed, the singular parts of all original
first-wait laws are supported on a common countable set. The contact
equations permit multiple roots in time and arbitrary two-qubit circuits. -/
theorem gaussian_conditional_elapsed_waits :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∃ C : Set ℝ, C.Countable ∧
      ∀ S : Set ℝ, volume S=0 → ∀ᵐ y : ℝ ∂(volume : Measure ℝ), let K := k+3
        let H : selfAdjoint (Register K) := ⟨boundaryHamiltonian ω k y,(boundaryHermitian ω k y).isSelfAdjoint⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          ∀ s≤P, firstVisit H σ s (1/10)-σ ∉ S \ C := by
  filter_upwards [gaussian_boundary_crossing_return_dates] with ω hc
  filter_upwards [hc] with k hk
  let U (p : ℝ×ℝ) := unitaryEvolution (boundaryHamiltonian ω k p.1) p.2
  have hU (p : ℝ×ℝ) : AnalyticAt ℝ U p := analytic_pencil_evolution
    (pathHamiltonian (pathPauliDisorderShell ω (k+1))) (SpinExtension.lastPauli (k+2) 2) p
  obtain ⟨G,hG,hgraph⟩ := matrix_contact_graphs U hU
  obtain ⟨C,hC,hdiff⟩ := analytic_graph_differences G hG
  refine ⟨C,hC,?_⟩
  intro S hS
  obtain ⟨B,hB,hcross⟩ := hk ∅ countable_empty
  filter_upwards [hdiff S hS,measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero volume)] with y hy hb
  intro K H P
  obtain ⟨σ,hpos,he,hpre,_⟩ := hcross y hb
  refine ⟨σ,hpos,he,hpre,?_⟩
  have hreading (s : ℕ) (r : ℚ) (a v : ℝ) (hav : a<v) (hr : 0<(r:ℝ))
      (hv : orbitCircuitDistance H s v=(r:ℝ)) (hp : ∀ t∈Ioo a v, orbitCircuitDistance H s t≠(r:ℝ)) :
      ∃ g∈G, AnalyticAt ℝ g y ∧ g y=v := hgraph y s r a v hav hr hv hp
  have hσ := hreading P (9/80) 0 σ hpos (by norm_num) (by simpa using he)
    (fun u hu => by simpa using (hpre u ⟨hu.1.le,hu.2⟩).ne)
  obtain ⟨g,hg,hga,hgσ⟩ := hσ
  intro s hs
  have hout : 1/10<orbitCircuitDistance H s σ := by
    by_contra! h
    obtain ⟨z,hz,W,hW,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ s _).mpr h
    have hcheap : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp
      ⟨z,hz,W,hW.trans hs,hfit⟩
    rw [he] at hcheap
    norm_num at hcheap
  obtain ⟨ha,hv,hp⟩ := firstVisit_left_contact H s σ (by norm_num : (0:ℝ)<1/10) hout
  obtain ⟨f,hf,hfa,hfv⟩ := hreading s (1/10) σ _ ha (by norm_num) (by simpa using hv)
    (fun t ht => by simpa using (hp t ht).ne')
  simpa only [hfv,hgσ] using hy f hf g hg hfa hga

#print axioms gaussian_conditional_elapsed_waits
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
