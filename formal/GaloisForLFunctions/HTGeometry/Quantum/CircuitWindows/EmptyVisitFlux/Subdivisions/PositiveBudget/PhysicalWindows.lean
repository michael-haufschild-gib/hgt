import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.OrbitFractions
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.SelectedGrid

/-! # Midpoint excursions of first visits selected at arbitrary circuit budgets -/

open Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
open SharpOccupation ReturnExcursions
noncomputable section

/-- Conditioning on full-date phase information preserves a long hard
window about half of every affordable first date from a nearby origin. -/
theorem gaussian_first_midpoint_conditional :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
      let Q := 2^K/64
      let R := (2:ℝ)^(14*Q)/2
      let G := (2:ℝ)^((2^K)^q)
      ∀ F : Set (Fin (2^K-1)→UnitAddCircle), MeasurableSet F → volume (frontier F)=0 → 0<volume.real F →
      ∀ o : ℝ→ℝ, ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop, conditionalShare (missedFirstWindows H R G)
        {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F} (o T) T < 1/(2:ℝ)^(15*Q)+δ := by
  obtain ⟨q,hrec⟩ := gaussian_full_budget_robust_windows
  refine ⟨q,?_⟩
  filter_upwards [hrec,gaussian_midpoint_window_radius,gaussian_path_all_prefixes_maximally_projective]
    with ω hr hrad hmax
  filter_upwards [hr,hrad,eventually_ge_atTop 64] with k hr hrad hk
  intro K H e E Q R G F hF hf hp o δ hδ
  let L := midpointWindowRadius H K
  let I := Fin (plateauGridCount (2*L) (midpointGridMesh H))
  let b (j : I) := plateauGridPoint (-L) (midpointGridMesh H) j
  have hn : 64≤K := by dsimp only [K]; omega
  have hi : MaximallyProjectiveEnergy E := maximallyProjectiveEnergy_equiv e.symm (hmax k)
  have hm : 0 < midpointGridMesh H := by unfold midpointGridMesh; positivity
  have hc : Fintype.card I=2^(16*Q) := by
    rw [Fintype.card_fin]
    exact midpointGrid_count (Nat.two_pow_pos _) hm rfl
  have hrate : (Fintype.card I:ℝ)/(2:ℝ)^(31*Q)=1/(2:ℝ)^(15*Q) := by
    rw [hc,Nat.cast_pow,Nat.cast_ofNat,show 31*Q=16*Q+15*Q by omega,pow_add]
    field_simp
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hL : 2*R≤L := calc
    2*R = (2:ℝ)^(14*Q) := by dsimp only [R]; ring
    _ ≤ L := hrad
  have hsub : missedFirstWindows H R G ⊆ {u : ℝ | ∃ j : I, HasProjectiveCircuitApproximation K (3/20)
      (nearHilbertContinuousCircuitBudget K) (unitaryEvolution H.val (u+b j))} :=
    fun _ hu => missed_first_grid H hR hL hr.1 hu
  filter_upwards [orbit_grid_share hn e H hi b F hF hf hp o δ hδ] with T hT
  exact (conditionalShare_mono hsub _ (o T) T).trans_lt (by rwa [hrate] at hT)

/-- The affordable spectral event has positive mass at every positive
error because the identity has a whole open neighborhood of strict fits. -/
theorem affordable_mass {K d : ℕ} (e : (Fin K→Bool) ≃ Fin (d+1))
    (H : selfAdjoint (Register K)) (s : ℕ) {ε : ℝ} (hε : 0<ε) :
    0 < volume.real (projectiveContinuousCircuitCaptureTarget e
      (hermitianEigenbasisUnitary H.2.isHermitian) s ε) := by
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
  have hzero : HasProjectiveCircuitApproximation K 0 s (unitaryEvolution H.val 0) := by
    refine ⟨1,by simp,TwoQubitCircuit.one K,Nat.zero_le _,?_⟩
    simp [TwoQubitCircuit.one_eval,unitaryEvolution]
  obtain ⟨c,hc,C,hC,hfit⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff e V s 0 _).mp
    ((physical_circuit_approximation_iff_spectral_capture e H s 0 0).mp hzero)
  let U := {θ | ‖projectiveSpectralMatrix e V θ - c • C.eval.val‖ < ε}
  have hu : IsOpen U := isOpen_lt ((continuous_projectiveSpectralMatrix e V).sub continuous_const).norm continuous_const
  have hn : U.Nonempty := ⟨RHTower.projectivePhysicalPhaseFlow E 0,hfit.trans_lt hε⟩
  have hsub : U ⊆ projectiveContinuousCircuitCaptureTarget e V s ε :=
    fun θ hθ => (mem_projectiveContinuousCircuitCaptureTarget_iff e V s ε θ).mpr ⟨c,hc,C,hC,hθ.le⟩
  exact (ENNReal.toReal_pos (hu.measure_ne_zero volume hn) (measure_ne_top volume U)).trans_le
    (measureReal_mono hsub)

/-- Among full dates admitting s gates at a chosen positive error, all
but a doubly exponentially small limiting fraction support a hard midpoint
window for every first visit selected in the preceding time interval. -/
theorem gaussian_cheap_first_midpoint_windows :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let Q := 2^K/64
      let R := (2:ℝ)^(14*Q)/2
      let G := (2:ℝ)^((2^K)^q)
      ∀ (s : ℕ) (ε : ℝ), 0<ε → ∀ o : ℝ→ℝ, ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
        conditionalShare (missedFirstWindows H R G) {u : ℝ | 2*u∈visitSet H s ε} (o T) T
          < 1/(2:ℝ)^(15*Q)+δ := by
  obtain ⟨q,hcond⟩ := gaussian_first_midpoint_conditional
  refine ⟨q,?_⟩
  filter_upwards [hcond,gaussian_path_all_prefixes_maximally_projective] with ω hw hi
  filter_upwards [hw] with k hk
  intro K H Q R G s ε hε o δ hδ
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let F := projectiveContinuousCircuitCaptureTarget e V s ε
  have hE : MaximallyProjectiveEnergy E := maximallyProjectiveEnergy_equiv e.symm (hi k)
  have hset : {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F} =
      {u : ℝ | 2*u∈visitSet H s ε} :=
    Set.ext fun u => (physical_circuit_approximation_iff_spectral_capture e H s ε (2*u)).symm
  have hh := hk F (isClosed_projectiveContinuousCircuitCaptureTarget e V s ε).measurableSet
    (PhaseBoundary.spectral_target_null e V E hE s ε) (affordable_mass e H s hε) o δ hδ
  rwa [←hset]

#print axioms gaussian_first_midpoint_conditional
#print axioms gaussian_cheap_first_midpoint_windows
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
