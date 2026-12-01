import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.LagTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CouplingField

/-! # Full relative phase rank on candidate algebraic elapsed times -/

open Set Filter Finset MeasureTheory Matrix Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AlgebraicTimes DifferentialPhases.AnalyticDates
open private liftParameters specialize_lift from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CouplingField
noncomputable section

/-- On every frozen prefix, an algebraic lag with transcendental closing
angle leaves all relative phases independent at the proposed crossing.
Both the spectral row and the root may be chosen after the draw. -/
theorem gaussian_lag_phases (κ : ℝ) (hκ : Transcendental ℚ κ) (χ : ℂ) (hχ : χ≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let x := fun j => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) j)
      ∀ (a : Levels k → ℤ) (i : Levels k), (∑ j, a j)=0 → x∈regularRows a a →
        ∀ t, Transcendental ℚ (rowValue a x*t) → IsAlgebraic (parameterField x) t →
          AlgebraicIndependent (sampledField ℚ x) (lagPhase a κ i χ x t) := by
  classical
  apply ae_all_iff.mpr
  intro k
  let n := Fintype.card (ChainLabel (k+3))
  have law (a : Levels k → ℤ) (i : Levels k) : ∀ᵐ x : Couplings k ∂volume,
      (∑ j, a j)=0 → x∈regularRows a a → ∀ t, Transcendental ℚ (rowValue a x*t) →
        IsAlgebraic (parameterField x) t → AlgebraicIndependent (sampledField ℚ x) (lagPhase a κ i χ x t) := by
    by_cases ha : (∑ j, a j)=0
    · let I := {j : Levels k // j≠i}
      let A := MvPolynomial I (Parameters n)
      letI : Countable (Parameters n) := AddMonoidAlgebra.coeff_injective.countable
      letI : Countable (Parameters n)[X] :=
        (AddMonoidAlgebra.coeff_injective.comp (Polynomial.toFinsuppIso (Parameters n)).injective).countable
      letI : Countable A := AddMonoidAlgebra.coeff_injective.countable
      have hD : 1<2^(k+3) := Nat.one_lt_pow (by omega) (by decide)
      let z : Levels k := ⟨0,Nat.zero_lt_of_lt hD⟩
      let u : Levels k := ⟨1,hD⟩
      have huz : u≠z := fun h => Nat.one_ne_zero (congrArg Fin.val h)
      let j₀ : I := if h : i=z then ⟨u,h ▸ huz⟩ else ⟨z,Ne.symm h⟩
      have hp (p : A) (q : (Parameters n)[X]) := measure_eq_zero_iff_ae_notMem.mp
        (lag_phase_test_null a ha κ hκ i j₀ χ hχ q (p.map (liftParameters ℚ n)))
      filter_upwards [ae_all_iff.mpr fun p => ae_all_iff.mpr (hp p)] with x hx _ hreg t htr ht
      obtain ⟨q,hq,hd⟩ := exists_simple_time_equation x ht
      apply independent_of_sampled_tests ℚ x
      intro p hn hz
      exact hx p q ⟨(x,t),⟨hreg,hd,hq,htr,by rwa [MvPolynomial.map_map,specialize_lift],
        by rwa [MvPolynomial.eval₂_map,specialize_lift]⟩,rfl⟩
    · exact .of_forall fun _ h => (ha h).elim
  have H := ae_all_iff.mpr fun a => ae_all_iff.mpr fun i => law a i
  have hc : centredProductGaussian (Fin n) 1 ≪ volume := productGaussian_absolutelyContinuous _ one_ne_zero _
  exact (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae (hc.ae_le H)

#print axioms gaussian_lag_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
