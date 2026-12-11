import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.PhysicalClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.GaussianDimers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.PrefixPhaseHorizon
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.PhysicalWindows

/-! # A positive density of individual spins witness the fixed-error gate plateau -/
open Filter Set Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
open EigenstatePreparation.BellBlocks EmptyVisitFlux.Subdivisions.PositiveBudget
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ

/-- Beyond any sparse adaptive exclusion set there is a physical spin
for which each Pauli axis separately requires the near-Hilbert gate
budget on all but a doubly exponentially small fraction of dates.
The bound also holds among dates selected by a doubled-phase event. -/
theorem gaussian_spin_plateau :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let P := nearHilbertContinuousCircuitBudget N
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Reg N) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let j := (qubitConfigFin N).trans (prefixPhaseEnergyEquiv k)
      let E := fun i => H.2.isHermitian.eigenvalues (j.symm i)
      ∀ Z : Finset (Fin N), (Z.card:ℝ)<c*N → ∃ v : Fin N, v∉Z ∧ ∀ a : Fin 3,
        let A := finitePauliMatrix (onsiteWord (n:=k+1) v a)
        ∀ F : Set (Fin (2^N-1)→UnitAddCircle), MeasurableSet F → volume (frontier F)=0 → 0<volume.real F →
          ∀ o : ℝ→ℝ, ∀ η > (0:ℝ), ∀ᶠ T : ℝ in atTop,
            conditionalShare (spinFitTimes H A P (1/5))
              {s : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*s)∈F} (o T) T<1/(2:ℝ)^(31*P)+η := by
  obtain ⟨c,hc,hcal⟩ := gaussian_untouched_dimer (1/20) (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [hcal,gaussian_path_all_prefixes_maximally_projective] with ω hcal hspec
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hcal,eventually_ge_atTop 64] with k hk h64
  intro N P u H j E Z hZ
  have hsize : ((k+1:ℕ):ℝ)+2=(N:ℝ) := by dsimp only [N]; push_cast; ring
  obtain ⟨v,hv,_,hdiag⟩ := hk Z (by rwa [hsize])
  refine ⟨v.castSucc,hv,?_⟩
  intro a A F hF hf hp o η hη
  exact physical_spin_share (by dsimp only [N]; omega) j H (maximallyProjectiveEnergy_equiv j.symm (hspec k))
    A (finitePauliMatrix_isHermitian _) (finitePauliMatrix_mem_unitary _) (hdiag a) F hF hf hp o η hη

/-- Among full dates affordable at any positive precision and any gate
budget, all three individual readouts at the selected spin are hard
simultaneously at their half date, up to the stated time fraction. -/
theorem gaussian_spin_at_circuit_returns :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let P := nearHilbertContinuousCircuitBudget N
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Reg N) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      ∀ Z : Finset (Fin N), (Z.card:ℝ)<c*N → ∃ v : Fin N, v∉Z ∧
        ∀ s : ℕ, ∀ ε > (0:ℝ), ∀ o : ℝ→ℝ, ∀ η > (0:ℝ), ∀ᶠ T : ℝ in atTop,
          conditionalShare (⋃ a : Fin 3, spinFitTimes H (finitePauliMatrix (onsiteWord (n:=k+1) v a)) P (1/5))
            {t : ℝ | HasProjectiveCircuitApproximation N ε s (unitaryEvolution H.val (2*t))} (o T) T<
              3/(2:ℝ)^(31*P)+η := by
  obtain ⟨c,hc,h⟩ := gaussian_spin_plateau
  refine ⟨c,hc,?_⟩
  filter_upwards [h,gaussian_path_all_prefixes_maximally_projective] with ω h hs
  filter_upwards [h] with k hk
  intro N P u H Z hZ
  obtain ⟨v,hv,h⟩ := hk Z hZ
  refine ⟨v,hv,fun s ε hε o η hη => ?_⟩
  let e := (qubitConfigFin N).trans (prefixPhaseEnergyEquiv k)
  let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let F := projectiveContinuousCircuitCaptureTarget e V s ε
  let S := {t : ℝ | HasProjectiveCircuitApproximation N ε s (unitaryEvolution H.val (2*t))}
  let B (a : Fin 3) := spinFitTimes H (finitePauliMatrix (onsiteWord (n:=k+1) v a)) P (1/5)
  have hE : MaximallyProjectiveEnergy E := maximallyProjectiveEnergy_equiv e.symm (hs k)
  have he : {t : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*t)∈F}=S :=
    Set.ext fun t => (physical_circuit_approximation_iff_spectral_capture e H s ε (2*t)).symm
  have ha (a : Fin 3) : ∀ᶠ T : ℝ in atTop, conditionalShare (B a) S (o T) T<1/(2:ℝ)^(31*P)+η/3 := by
    rw [←he]
    exact h a F (isClosed_projectiveContinuousCircuitCaptureTarget e V s ε).measurableSet
      (PhaseBoundary.spectral_target_null e V E hE s ε) (affordable_mass e H s hε) o _ (by positivity)
  filter_upwards [Filter.eventually_all.mpr ha] with T hT
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hT a)
  have hshare : conditionalShare (⋃ a, B a) S (o T) T ≤ ∑ a, conditionalShare (B a) S (o T) T := by
    simp only [conditionalShare,iUnion_inter,←Finset.sum_div]
    exact div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) measureReal_nonneg
  apply hshare.trans_lt
  apply hsum.trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

#print axioms gaussian_spin_plateau
#print axioms gaussian_spin_at_circuit_returns
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
