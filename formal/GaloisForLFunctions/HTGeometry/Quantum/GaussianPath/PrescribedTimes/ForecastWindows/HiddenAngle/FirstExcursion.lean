import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.ConditionalAtoms
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.ContactGraphs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.FrozenDisorder
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.DifferenceLaw
import GaloisForLFunctions.HTGeometry.PiMeasureAbsoluteContinuity

/-! # Conditional law of the original fixed-error first wait on frozen Gaussian circles -/

open MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
open SpectralJets.BoundaryField.CircuitContacts
noncomputable section

private theorem circle_wait_law (n j s : ℕ) :
    ∀ᵐ p ∂(volume : Measure ((PrefixIndex n→ℝ) × (PrefixIndex n→ℝ))),
      ∀ S : Set ℝ, volume S=0 → ∀ᵐ u ∂(volume : Measure ℝ),
        let Δ := crossingWait n j s (reading u p)
        0<Δ → Δ∉S := by
  let Δ := crossingWait n j s
  have h := conditional_clock_no_atoms Δ (measurable_crossingWait n j s)
    (fun _ ha x => smul_crossingWait n j s ha x)
  filter_upwards [h] with p hp
  obtain ⟨G,hG,hgraphs⟩ := elapsed_contact_graphs n p
  obtain ⟨C,hC,hchunk⟩ := analytic_graph_differences G hG
  have hcount : ∀ᵐ u ∂(volume : Measure ℝ), ∀ c∈C, c≠0 → Δ (reading u p)≠c := by
    apply (ae_ball_iff hC).mpr
    intro c _
    by_cases hc : c=0
    · exact Filter.Eventually.of_forall fun _ he => (he hc).elim
    · exact (hp c hc).mono fun _ he _ => he
  intro S hS
  filter_upwards [hcount,hchunk S hS] with u hu hsing
  change 0<Δ (reading u p) → Δ (reading u p)∉S
  intro hpos hin
  obtain ⟨f,hf,g,hg,hfa,hga,he⟩ := hgraphs u j s hpos
  apply hsing f hf g hg hfa hga
  rw [he]
  exact ⟨hin,fun hc => hu _ hc hpos.ne' rfl⟩

/-- Numbered physical couplings of a prefix of an infinite chain. -/
abbrev coefficients (n : ℕ) (ω : PathPauliDisorder) : PrefixIndex n → ℝ :=
  fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)

theorem coefficients_mixed (n : ℕ) (u : ℝ) (p : PathPauliDisorder × PathPauliDisorder) :
    coefficients n (mixedDisorder u p)=reading u (coefficients n p.1,coefficients n p.2) := by
  funext i
  change pathPauliDisorderShell (mixedDisorder u p) n (pathCoeffEquiv n i)=
    Real.cos u*pathPauliDisorderShell p.1 n (pathCoeffEquiv n i)+
      Real.sin u*pathPauliDisorderShell p.2 n (pathCoeffEquiv n i)
  cases pathCoeffEquiv n i <;> rfl

/-- After both infinite arrays are fixed, every positive elapsed wait
from the first 9/80 crossing to the first 1/10 circuit visit has an
absolutely continuous angle law. A single pair works for all prefixes
and budgets, and the null forecast may depend on both arrays. -/
theorem gaussian_frozen_positive_wait_law :
    ∀ᵐ p ∂disorderPairs, ∀ (n j s : ℕ) (S : Set ℝ), volume S=0 →
      ∀ᵐ u ∂(volume : Measure ℝ),
        let Δ := crossingWait n j s (coefficients n (mixedDisorder u p))
        0<Δ → Δ∉S := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro s
  let γ := centredProductGaussian (PrefixIndex n) 1
  have hg : γ ≪ volume := productGaussian_absolutelyContinuous _ one_ne_zero (fun _ => 0)
  have hpair : γ.prod γ ≪ (volume : Measure ((PrefixIndex n→ℝ) × (PrefixIndex n→ℝ))) := hg.prod hg
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have h := (gaussian_pauli_prefix_coordinates_law n).prod (gaussian_pauli_prefix_coordinates_law n)
  filter_upwards [h.quasiMeasurePreserving.ae (hpair.ae_le (circle_wait_law n j s))] with p hp
  intro S hS
  have hh := hp S hS
  change ∀ᵐ u ∂(volume : Measure ℝ), 0<crossingWait n j s (reading u (coefficients n p.1,coefficients n p.2)) →
    crossingWait n j s (reading u (coefficients n p.1,coefficients n p.2))∉S at hh
  simpa only [coefficients_mixed] using hh

#print axioms gaussian_frozen_positive_wait_law
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
