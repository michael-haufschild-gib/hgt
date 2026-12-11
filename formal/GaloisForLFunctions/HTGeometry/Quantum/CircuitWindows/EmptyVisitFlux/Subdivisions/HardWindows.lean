import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.ShiftedMidpoints
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PhysicalRadius
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindowGrid

/-! # Doubly exponential return gaps halfway to genuine scalar entries

A common time shift translates the spectral reflections unitarily. Counting
the translated signs on a time grid excludes circuits throughout a window.
The preceding exit and following first return are taken at each tested budget.
-/

open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnExcursions
noncomputable section

/-- Fraction of scalar entry dates t for which the window about t/2+a fails
to lie between the first robust crossing and the next affordable return. -/
def missedExcursionFraction {K : ℕ} (H : selfAdjoint (Register K))
    (P : ℕ) (a R G : ℝ) (F : Finset ℝ) : ℝ :=
  ((F.filter fun t => ¬ IsExcursionWindow H P (t/2+a-R) (2*R) G).card:ℝ)/F.card

/-- At almost every frozen chain, for all large prefixes, all but an upper
fraction 2^(-15 floor(D/64)) of the genuine scalar entries have a window
of radius 2^(14 floor(D/64)) strictly inside a return gap at every budget
up to P. The bound holds uniformly over a common time shift of the centers. -/
theorem gaussian_scalar_entry_midpoint_windows :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let P := nearHilbertContinuousCircuitBudget K
      let V := 2^K/64
      let R := (2:ℝ)^(14*V)
      let G := (2:ℝ)^((2^K)^q)
      ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ a : ℝ,
        missedExcursionFraction H P a R G (entryDates E (physicalArc (1/10)) T)
          < 1/(2:ℝ)^(15*V)+δ := by
  obtain ⟨q,hdeadline⟩ := gaussian_full_budget_robust_windows
  refine ⟨q,?_⟩
  filter_upwards [hdeadline,gaussian_midpoint_window_radius,gaussian_entry_shift_grid]
    with ω hrec hrad hshift
  filter_upwards [hrec,hrad,eventually_ge_atTop 64] with k hrecK hradK hk
  intro K H E P V R G δ hδ
  have hK : 64 ≤ K := by dsimp only [K]; omega
  have hm : 0 < midpointGridMesh H := by unfold midpointGridMesh; positivity
  have hv : ‖H.val‖*midpointGridMesh H ≤ 1/40 := by
    rw [midpointGridMesh,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only
  let L := midpointWindowRadius H K
  let N := (2:ℕ)^(16*V)
  have hcard : plateauGridCount (2*L) (midpointGridMesh H) = N :=
    midpointGrid_count (Nat.two_pow_pos _) hm rfl
  have hmass : (N:ℝ)/(2:ℝ)^(31*V) = 1/(2:ℝ)^(15*V) := by
    dsimp only [N]
    rw [Nat.cast_pow,Nat.cast_ofNat,show 31*V=16*V+15*V by omega,pow_add]
    field_simp
  filter_upwards [hshift k hK δ hδ] with T hT
  intro a
  let S := midpointGrid a L (midpointGridMesh H)
  let F := entryDates E (physicalArc (1/10)) T
  have hS : (S.card:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (midpointGrid_card a L (midpointGridMesh H)).trans hcard.le
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hin : (F.filter fun t => ¬ IsExcursionWindow H P (t/2+a-R) (2*R) G) ⊆
      F.filter fun t => ∃ b ∈ S, HasProjectiveCircuitApproximation K (1/5) P
        (unitaryEvolution H.val (t/2+b)) := by
    intro t ht
    obtain ⟨hF,hbad⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hF,excursion_failure_grid H P
      hR hradK hm hv hrecK.1 t a hbad⟩
  have hle : missedExcursionFraction H P a R G F ≤ cheapShiftGridFraction H P (1/5) S F :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hin)) (Nat.cast_nonneg _)
  refine (hle.trans_lt (hT S (1/5) (by norm_num))).trans_le ?_
  exact add_le_add ((div_le_div_of_nonneg_right hS (by positivity)).trans_eq hmass) le_rfl

#print axioms gaussian_scalar_entry_midpoint_windows
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
