import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes.Span
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes.Readings
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes.Instrument
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Thermal
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.TraceDisagreement
import Mathlib.SetTheory.Cardinal.Continuum

/-! # Exact square-root instruments on an undetecting perfect set of times -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes

open Set MeasureTheory ModeCapacities PacketReadout PacketCalibration ContinuousLinearMap

/-- The ternary schedule viewed as positive physical times. -/
def schedule : Set Duration := {t | t.val ∈ times}

/-- Each independent choice of the square-position digits labels exactly one observation time. -/
theorem cardinal_times : Cardinal.mk times = Cardinal.continuum := by
  calc
    _ = Cardinal.mk Bits := (Cardinal.mk_congr (Equiv.ofInjective sample sample_injective)).symm
    _ = Cardinal.continuum := by
      change Cardinal.mk (ℕ → Bool) = Cardinal.continuum
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
      rfl

theorem schedule_geometry :
    (Subtype.val '' schedule).Nonempty ∧ IsCompact (Subtype.val '' schedule) ∧
      Perfect (Subtype.val '' schedule) ∧ volume (Subtype.val '' schedule) = 0 := by
  have eqn : Subtype.val '' schedule = times := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · rintro ⟨b, rfl⟩
      have pos : 0 < sample b := (by norm_num : (0 : ℝ) < 3).trans_le (sample_mem b).1
      exact ⟨⟨_, pos⟩, ⟨b,rfl⟩, rfl⟩
  rw [eqn]
  exact ⟨⟨_, ⟨fun _ => false, rfl⟩⟩, compact_times, perfect_times, times_null⟩

/-- All scheduled instruments and all thermal zeta traces agree simultaneously.
Outside the schedule every requested alternative occurs in every time window. -/
theorem perfect_schedule (D : Set Probability) (targets : D.Countable) :
    ∃ A : Response, ¬ UniversalResponse.born A.val ∧
      (∀ u v, positive u → positive v → composes A u v) ∧ alternativeReadings A schedule D ∧
      ∀ t ∈ schedule, agreesAt A t ∧ ∀ β : Set.Ici (0 : ℝ),
        ((survivalOperator A β t).IsTraceClass ↔ 1 < β.val + t.val) ∧
        (1 < β.val + t.val → opTrace (survivalOperator A β t) = riemannZeta ((β.val+t.val : ℝ) : ℂ)) := by
  haveI : Countable D := targets.to_subtype
  let V := observedSpan (readout D)
  have proper : V ≠ ⊤ := observedSpan_proper _ (readout_smooth D)
  have base : sample (fun _ => false) ∈ times := ⟨_,rfl⟩
  have prime (p : Nat.Primes) : Real.log (p.val : ℝ) ∈ V := mem_observedSpan (readout D) (.inl p) base
  have br (t : Duration) (ht : t ∈ schedule) (a b : ℕ+) :
      Real.log (branch (emit t.val) (survive t.val) a.val b.val) ∈ V :=
    mem_observedSpan (readout D) (.inr (.inl (a,b))) ht
  have odds (t : Duration) (ht : t ∈ schedule) (p : Nat.Primes) : logOdds p t ∈ V :=
    mem_observedSpan (readout D) (.inr (.inr (.inl p))) ht
  have marks (r : Probability) (hr : r ∈ D) : target r ∈ V :=
    mem_observedSpan (readout D) (.inr (.inr (.inr ⟨r,hr⟩))) base
  obtain ⟨A, wrong, law, agrees, alt⟩ := instrument_of_proper_span V proper schedule D prime br odds marks
  exact ⟨A, wrong, law, alt, fun t ht => ⟨agrees t ht, matched_trace (agrees t ht)⟩⟩

/-- Identical zeta readings on this perfect schedule coexist with full outer measure
of failed zeta readings inside every measurable time set above one. -/
theorem perfect_agreement_full_disagreement (D : Set Probability) (targets : D.Countable) :
    ∃ A : Response, (∀ u v, positive u → positive v → composes A u v) ∧
      alternativeReadings A schedule D ∧ (∀ t ∈ schedule, agreesAt A t ∧ readsZeta A t) ∧
      ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 1 → volume (B ∩ SparseTimes.failureTimes A) = volume B := by
  obtain ⟨A, wrong, law, alt, agree⟩ := perfect_schedule D targets
  refine ⟨A, law, alt, ?_, fun _ hm hb => SparseTimes.failure_outer_measure A wrong hm hb⟩
  intro t ht
  obtain ⟨word, value⟩ := (show t.val ∈ times from ht)
  have above : 1 < t.val := value ▸ lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (sample_mem word).1
  obtain ⟨same, trace⟩ := agree t ht
  have heat := trace zeroPrep
  simp only [zeroPrep, zero_add] at heat
  exact ⟨same, heat.1.mpr above, heat.2 above⟩

/-- All rational probabilities strictly between zero and one. -/
def rationalProbability (q : Set.Ioo (0 : ℚ) 1) : Probability :=
  ⟨(q.val : ℝ), by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩

/-- One prime-gas instrument passes every scheduled wave and thermal measurement,
realizes every rational survival probability densely on each prime, and misses the
unprepared zeta trace on a set of full outer measure in every time window above one. -/
theorem rational_deviations :
    ∃ A : Response, ¬ UniversalResponse.born A.val ∧
      (∀ u v, positive u → positive v → composes A u v) ∧
      alternativeReadings A schedule (range rationalProbability) ∧
      (∀ t ∈ schedule, agreesAt A t ∧ ∀ β : Set.Ici (0 : ℝ),
        ((survivalOperator A β t).IsTraceClass ↔ 1 < β.val + t.val) ∧
        (1 < β.val + t.val → opTrace (survivalOperator A β t) = riemannZeta ((β.val+t.val : ℝ) : ℂ))) ∧
      ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 1 → volume (B ∩ SparseTimes.failureTimes A) = volume B := by
  obtain ⟨A, wrong, law, alt, agrees⟩ :=
    perfect_schedule (range rationalProbability) (Set.countable_range _)
  exact ⟨A, wrong, law, alt, agrees, fun _ hm hb => SparseTimes.failure_outer_measure A wrong hm hb⟩

#print axioms rational_deviations
#print axioms perfect_agreement_full_disagreement
#print axioms cardinal_times
#print axioms schedule_geometry
#print axioms perfect_schedule

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes
