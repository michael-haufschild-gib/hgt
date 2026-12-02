import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.Sumsets
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.InverseClock
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.CantorSet
import Mathlib.Topology.GDelta.Basic

/-! # A closed nowhere-dense null set of zeta observation times determines the critical line -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes

open ModeCapacities PacketReadout PacketCalibration MeasureTheory Set

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- Sample times are log(1 + 3 exp(u)) / log 2 for middle-thirds Cantor coordinates u. -/
def cantorSchedule : Set Duration := (fun u => atEnergy two (Real.log 3 + u)) '' cantorSet

private theorem time_floor : inverseTime two (Real.log 3) = 2 := by
  change Real.log (1 + Real.exp (Real.log 3)) / Real.log 2 = 2
  rw [Real.exp_log (by norm_num), show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  exact mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'

theorem cantor_schedule_iff (A : Response) :
    (∀ t ∈ cantorSchedule, readsZeta A t) ↔ UniversalResponse.born A.val := by
  have floor (t : Duration) (ht : t ∈ cantorSchedule) : 2 ≤ t.val := by
    obtain ⟨u, hu, rfl⟩ := ht
    rw [← time_floor]
    exact (inverseTime_strict two).monotone (le_add_of_nonneg_right (cantorSet_subset_unitInterval hu).1)
  have ins (u : ℝ) (hu : u ∈ cantorSet) : Real.log 3 + u ∈ logOdds two '' cantorSchedule :=
    ⟨_, ⟨u, hu, rfl⟩, logOdds_atEnergy two _⟩
  apply schedule_iff A two (S := cantorSchedule) ⟨_, ⟨0, zero_mem_cantorSet, rfl⟩⟩ (by norm_num : (1 : ℝ) < 2) floor
  apply thick_of_pair (show 2 * Real.log 3 < 2 * Real.log 3 + 2 by linarith)
  intro z hz
  obtain ⟨u, hu, v, hv, sum⟩ := cantor_pair (z := z - 2 * Real.log 3)
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  exact ⟨_, ins u hu, _, ins v hv, by linarith only [sum]⟩

/-- The schedule has zero length and gaps in every open time interval. -/
theorem cantor_schedule_geometry :
    IsCompact (Subtype.val '' cantorSchedule) ∧ volume (Subtype.val '' cantorSchedule) = 0 ∧
      IsNowhereDense (Subtype.val '' cantorSchedule) := by
  let f (x : ℝ) := inverseTime two (Real.log 3 + x)
  have image : Subtype.val '' cantorSchedule = f '' cantorSet := Set.image_image _ _ _
  have df : Differentiable ℝ f :=
    (differentiable_inverseTime two).comp (differentiable_id.const_add _)
  have inj : Function.Injective f := (inverseTime_strict two).injective.comp (add_right_injective _)
  rw [image]
  have compact := isCompact_cantorSet.image df.continuous
  have null := null_image df inj isClosed_cantorSet.measurableSet cantor_null
  refine ⟨compact, null, ?_⟩
  rw [IsNowhereDense, compact.isClosed.closure_eq]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro nonempty
  exact (isOpen_interior.measure_pos volume nonempty).ne' (measure_mono_null interior_subset null)

theorem cantor_critical_line_iff (s : ℂ) :
    (∀ t ∈ cantorSchedule, readsZeta (homogeneous s) t) ↔ s.re = 1 / 2 :=
  (cantor_schedule_iff _).trans (homogeneous_born_iff s)

#print axioms cantor_schedule_geometry
#print axioms cantor_schedule_iff
#print axioms cantor_critical_line_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes
