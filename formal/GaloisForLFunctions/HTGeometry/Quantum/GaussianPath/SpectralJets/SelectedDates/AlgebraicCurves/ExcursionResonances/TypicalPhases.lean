import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ClockTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CouplingField

/-! # Relative-phase rank at every candidate mixed excursion clock -/

open Set Filter MeasureTheory Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open DifferentialPhases.AnalyticDates
open private liftParameters specialize_lift from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CouplingField
noncomputable section

/-- Every nonparallel candidate retains full phase rank over the sampled
couplings, even when its rows and integer windings are selected after
drawing the Hamiltonian. The angular factor is fixed before the draw. -/
theorem gaussian_mixed_phases (χ : ℂ) (hχ : χ≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let x := fun j => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) j)
      ∀ (a b : Levels k → ℤ) (q l : ℤ) (i : Levels k), l≠0 →
        (∑ j, a j)=0 → (∑ j, b j)=0 → (¬∃ c : ℝ, ∀ j, (a j:ℝ)=c*(b j:ℝ)) →
        x∈regularRows a b → AlgebraicIndependent (sampledField ℚ x) (clockPhase a b q l i χ x) := by
  classical
  apply ae_all_iff.mpr
  intro k
  let n := Fintype.card (ChainLabel (k+3))
  have law (a b : Levels k → ℤ) (q l : ℤ) (i : Levels k) : ∀ᵐ x : Couplings k ∂volume,
      l≠0 → (∑ j, a j)=0 → (∑ j, b j)=0 → (¬∃ c : ℝ, ∀ j, (a j:ℝ)=c*(b j:ℝ)) →
      x∈regularRows a b → AlgebraicIndependent (sampledField ℚ x) (clockPhase a b q l i χ x) := by
    by_cases h : l≠0 ∧ (∑ j, a j)=0 ∧ (∑ j, b j)=0 ∧ (¬∃ c : ℝ, ∀ j, (a j:ℝ)=c*(b j:ℝ))
    · let I := {j : Levels k // j≠i}
      let A := MvPolynomial I (MvPolynomial (Fin n) ℚ)
      letI : Countable (MvPolynomial (Fin n) ℚ) := AddMonoidAlgebra.coeff_injective.countable
      letI : Countable A := AddMonoidAlgebra.coeff_injective.countable
      have hD : 1<2^(k+3) := Nat.one_lt_pow (by omega) (by decide)
      let z : Levels k := ⟨0,Nat.zero_lt_of_lt hD⟩
      let u : Levels k := ⟨1,hD⟩
      have huz : u≠z := fun h => Nat.one_ne_zero (congrArg Fin.val h)
      let j₀ : I := if h : i=z then ⟨u,h ▸ huz⟩ else ⟨z,Ne.symm h⟩
      have hp (p : A) := measure_eq_zero_iff_ae_notMem.mp (mixed_test_null a b q l h.1 h.2.1 h.2.2.1 h.2.2.2 i j₀ χ hχ
        (p.map (liftParameters ℚ n)))
      filter_upwards [ae_all_iff.mpr hp] with x hx _ _ _ _ hreg
      apply independent_of_sampled_tests ℚ x
      intro p hn hz
      exact hx p ⟨hreg,by rwa [MvPolynomial.map_map,specialize_lift],by rwa [MvPolynomial.eval₂_map,specialize_lift]⟩
    · exact .of_forall fun _ hl ha hb hd => (h ⟨hl,ha,hb,hd⟩).elim
  have H := ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun q =>
    ae_all_iff.mpr fun l => ae_all_iff.mpr fun i => law a b q l i
  have hc : centredProductGaussian (Fin n) 1 ≪ volume := productGaussian_absolutelyContinuous _ one_ne_zero _
  exact (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae (hc.ae_le H)

#print axioms gaussian_mixed_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
