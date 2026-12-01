import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.Threshold.Exact
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.EnergyReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Laboratory

/-! # Exact Fourier tests for a physical gate lower bound -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses.Threshold
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- Excluding every circuit at the physical tolerance is equivalent to
finding one contractive energy reading for each competing circuit. Its
coefficients come from a functional annihilating that very circuit. -/
theorem exclusion_iff_readings {K : ℕ} (H : selfAdjoint (Reg K)) (s : ℕ) (t : ℝ)
    {e : ℝ} (he : 0≤e) (h₂ : e^2<2) :
    ¬HasProjectiveCircuitApproximation K e s (unitaryEvolution H.val t) ↔
      ∀ C : TwoQubitCircuit K, C.gateCount ≤ s →
        ∃ L : Reg K →L[ℂ] ℂ, ‖L‖≤1 ∧ L C.eval.val=0 ∧
          let b := weights H.2.isHermitian.eigenvectorUnitary L
          (∑ i, ‖b i‖)≤1 ∧ Real.sqrt (e^2-e^4/4) <
          ‖∑ i, Complex.exp (-(Complex.I*((t:ℂ)*(H.2.isHermitian.eigenvalues i:ℂ))))*b i‖ := by
  let U : unitary (Reg K) := ⟨unitaryEvolution H.val t,unitaryEvolution_mem_unitary H.2 _⟩
  constructor
  · intro hno C hC
    have hf : ¬∃ z : ℂ, ‖z‖=1 ∧ ‖U.val-z • C.eval.val‖≤e :=
      fun ⟨z,hz,h⟩ => hno ⟨z,hz,C,hC,h⟩
    rw [fit_iff_readings U C.eval he h₂] at hf
    push Not at hf
    obtain ⟨L,hL,hkill,hbig⟩ := hf
    exact ⟨L,hL,hkill,weights_norm _ _ hL,by rwa [weights_orbit]⟩
  · rintro hall ⟨z,hz,C,hC,hfit⟩
    obtain ⟨L,hL,hkill,_,hbig⟩ := hall C hC
    have h := (fit_iff_readings U C.eval he h₂).mp ⟨z,hz,hfit⟩ L hL hkill
    rw [weights_orbit] at hbig
    exact h.not_gt hbig

#print axioms exclusion_iff_readings
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses.Threshold
