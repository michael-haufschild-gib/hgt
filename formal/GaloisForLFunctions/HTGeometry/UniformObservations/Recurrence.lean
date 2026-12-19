import GaloisForLFunctions.HTGeometry.UniformObservations.Frequencies
import GaloisForLFunctions.HTGeometry.UniversalRecurrenceOccupationConservationLaw
import GaloisForLFunctions.HTGeometry.ProjectiveExactReturnRankOne
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Return geometry from the first losses of distinction

For the logarithmic clock, the number of unlabelled minimal losses equals
the projective temporal rank and the completed-time small-target exponent.
The unitary returns exactly at a positive time precisely when there is at
most one such loss. This includes the one-point source.
-/

open Filter Set
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} [Fintype X] [Nonempty X] {T : Table X}

/-- Checking all phases from any single point suffices for operator equality. -/
theorem Optimal.flow_eq_one_iff (h : Optimal T) [DecidableEq X] (x : X) (t : ℝ) :
    flow T t = 1 ↔ ∀ y, oscillation t (packet T x y) = 1 := by
  unfold flow
  rw [← h.spectral_one, h.spectral_injective]
  constructor
  · exact fun all y => all _ (h.loss_dvd x y)
  · intro phase i hi
    obtain ⟨b, hb⟩ := hi
    obtain ⟨y, hy⟩ := (h.support x i b).mpr hb.symm
    have eq := phase y
    rw [packet, ((h.report_iff _ _ _ _).mp hy).1] at eq
    exact eq

theorem oscillation_one_iff (t s : ℝ) :
    oscillation t s = 1 ↔ ∃ m : ℤ, t*s = 2*Real.pi*(m : ℝ) := by
  rw [oscillation, Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  have eq : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      ↑(2 * Real.pi * (m : ℝ)) * Complex.I := by
    rw [mul_comm (2 * Real.pi) (m : ℝ), Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc (m : ℂ)]
  rw [eq]
  exact ⟨fun h => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h),
    fun h => by rw [h]⟩

variable {d : ℕ} {S : Table (Fin (d+1))}

theorem Optimal.temporal_rank (h : Optimal S) :
    projectiveTemporalRank (packet S 0) = Fintype.card (MinimalLoss (Fin (d+1))) := by
  have span : visibleGapSubspace (projectiveGapPacket (packet S 0)) =
      Submodule.span ℚ (Set.range (packet S 0)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [projectiveGapPacket, h.packet_zero, sub_zero]
      exact Submodule.subset_span ⟨j.succ, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have m := anchoredGap_mem_projectiveGapSubspace (packet S 0) i
      rwa [h.packet_zero, sub_zero] at m
  change Module.finrank ℚ (visibleGapSubspace (projectiveGapPacket (packet S 0))) = _
  rw [span, h.packet_rank]

theorem Optimal.positive_return (h : Optimal S) :
    (∃ t : ℝ, 0 < t ∧ flow S t = 1) ↔ Fintype.card (MinimalLoss (Fin (d+1))) ≤ 1 := by
  have exactReturn : (∃ t : ℝ, 0 < t ∧ flow S t = 1) ↔
      HasPositiveProjectiveReturn (packet S 0) := by
    unfold HasPositiveProjectiveReturn
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [h.flow_eq_one_iff 0]
    simp only [h.packet_zero, sub_zero]
    constructor
    · exact fun phase j => (oscillation_one_iff _ _).mp (phase j.succ)
    · intro all
      refine Fin.cases ?_ (fun j => (oscillation_one_iff _ _).mpr (all j))
      rw [h.packet_zero, oscillation, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [exactReturn, hasPositiveProjectiveReturn_iff_gapRank_le_one, ← h.temporal_rank]
  rfl

/-- The exponent concerns the Haar fraction of a small projective phase ball
in the completed orbit. It is not a bound on a first waiting time. -/
theorem Optimal.recurrence_exponent (h : Optimal S) :
    Tendsto (fun ε => Real.log (projectiveCompletedReturnFraction (packet S 0) ε) /
      Real.log ε) (nhdsWithin 0 (Ioi 0))
      (nhds (Fintype.card (MinimalLoss (Fin (d+1))) : ℝ)) := by
  have eq := Nat.sub_eq_of_eq_add (projectiveTemporalRank_add_relationRank (packet S 0)).symm
  rw [h.temporal_rank] at eq
  have limit := projectiveRecurrenceOccupation_constraint_conservation (packet S 0)
  rwa [eq] at limit

/-- The observation count, temporal rank and exact return criterion in one
statement with existence at every source size. -/
theorem recurrence_from_observations (d : ℕ) :
    (∃ S : Table (Fin (d+1)), Optimal S) ∧
    ∀ S : Table (Fin (d+1)), Optimal S →
      projectiveTemporalRank (packet S 0) = (d+1).primeFactors.card ∧
      ((∃ t : ℝ, 0 < t ∧ flow S t = 1) ↔ (d+1).primeFactors.card ≤ 1) ∧
      Tendsto (fun ε => Real.log (projectiveCompletedReturnFraction (packet S 0) ε) /
        Real.log ε) (nhdsWithin 0 (Ioi 0)) (nhds ((d+1).primeFactors.card : ℝ)) := by
  refine ⟨optimal_exists _, fun S h => ?_⟩
  have e := atom_count (Fin (d+1))
  rw [Fintype.card_fin] at e
  rw [← e]
  exact ⟨h.temporal_rank, h.positive_return, h.recurrence_exponent⟩

#print axioms Optimal.flow_eq_one_iff
#print axioms Optimal.temporal_rank
#print axioms Optimal.positive_return
#print axioms Optimal.recurrence_exponent
#print axioms recurrence_from_observations

end GaloisForLFunctions.HTGeometry.UniformObservations
