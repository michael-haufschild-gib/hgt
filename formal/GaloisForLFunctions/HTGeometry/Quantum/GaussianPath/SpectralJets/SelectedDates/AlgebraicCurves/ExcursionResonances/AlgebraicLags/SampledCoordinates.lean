import GaloisForLFunctions.HTGeometry.ComplexAffineLinePolynomialAvoidance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FrozenChain

/-! # Independence of all sampled Pauli couplings over prescribed constants -/

open Set MeasureTheory Filter MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section
variable (F : Type) [Field F] [Algebra F ℂ] [Countable F]

private theorem ae_coordinates (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), AlgebraicIndependent F (fun i => (x i:ℂ)) := by
  classical
  letI : Countable (MvPolynomial (Fin n) F) := AddMonoidAlgebra.coeff_injective.countable
  have test (p : MvPolynomial (Fin n) F) : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
      p ≠ 0 → aeval (fun i => (x i:ℂ)) p ≠ 0 := by
    by_cases hp : p = 0
    · exact .of_forall fun _ h => (h hp).elim
    let P := p.map (algebraMap F ℂ)
    have hP : P ≠ 0 := by
      simpa only [P,map_zero] using (MvPolynomial.map_injective _ (algebraMap F ℂ).injective).ne hp
    have hnull := mvPolynomial_zero_set_volume_real_fin n _ (mvPolynomialRealShadow_ne_zero hP)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx _
    have h := eval₂_ne_zero_of_eval_mvPolynomialRealShadow_ne_zero (Q:=P) (p:=x) hx
    change eval (fun i => (x i:ℂ)) P ≠ 0 at h
    simpa only [P,eval_map,aeval_def] using h
  filter_upwards [ae_all_iff.mpr test] with x hx
  exact algebraicIndependent_iff.mpr fun p hp => Classical.byContradiction fun h => hx p h hp

/-- Fix any countable subfield of scalars before drawing the chain. On each
prefix the whole parameter tuple is algebraically independent over it. -/
theorem gaussian_sample_coordinates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      AlgebraicIndependent F (fun i => (pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i):ℂ)) := by
  apply ae_all_iff.mpr
  intro k
  have h := ae_coordinates F (Fintype.card (ChainLabel (k+3)))
  exact (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae
    ((productGaussian_absolutelyContinuous _ one_ne_zero _).ae_le h)

#print axioms gaussian_sample_coordinates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
