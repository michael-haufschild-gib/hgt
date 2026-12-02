import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.InverseClock
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.Sumsets
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Almost-everywhere agreement of survival and zeta on a positive-measure time set -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes

open ModeCapacities PacketReadout PacketCalibration MeasureTheory Set Filter
open scoped Pointwise Topology ENNReal

/-- A positive-measure set contains a positive-measure part invariant under reflection
about some center. The integral of the fiber measures is the square of the original measure. -/
private theorem positive_reflection {E : Set ℝ} (he : MeasurableSet E) (pos : 0 < volume E) :
    ∃ z : ℝ, 0 < volume {y : ℝ | y ∈ E ∧ z - y ∈ E} := by
  let U := {q : ℝ × ℝ | q.2 ∈ E ∧ q.1 - q.2 ∈ E}
  have meas : MeasurableSet U := (measurable_snd he).inter ((measurable_fst.sub measurable_snd) he)
  have fibers (y : ℝ) : volume ((fun z : ℝ => (z, y)) ⁻¹' U) = E.indicator (fun _ => volume E) y := by
    classical
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      have fiber : (fun z : ℝ => (z, y)) ⁻¹' U = (fun z : ℝ => z + -y) ⁻¹' E := by
        ext z
        change (y ∈ E ∧ z - y ∈ E) ↔ z + -y ∈ E
        simp only [hy, true_and, sub_eq_add_neg]
      exact (congrArg volume fiber).trans (measure_preimage_add_right volume (-y) E)
    · simp only [U, preimage_setOf_eq, hy, false_and, setOf_false, measure_empty, indicator_of_notMem hy]
  by_contra none
  have zero (z : ℝ) : volume ((fun y : ℝ => (z, y)) ⁻¹' U) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt (fun h => none ⟨z,h⟩))
  have first : volume.prod volume U = 0 := by simp only [Measure.prod_apply meas, zero, lintegral_zero]
  rw [Measure.prod_apply_symm meas] at first
  simp only [fibers, lintegral_indicator he, lintegral_const, Measure.restrict_apply_univ] at first
  exact (mul_ne_zero pos.ne' pos.ne') first

/-- Every positive-measure measurable subset of the line has a two-fold sum containing an interval. -/
theorem thick_of_volume {E : Set ℝ} (he : MeasurableSet E) (pos : 0 < volume E) : thickSums E := by
  obtain ⟨z, hz⟩ := positive_reflection he pos
  let B := {y : ℝ | y ∈ E ∧ z - y ∈ E}
  have hb : MeasurableSet B := he.inter ((measurable_const.sub measurable_id) he)
  obtain ⟨ε, hε, cover⟩ := Metric.mem_nhds_iff.mp (Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hb hz)
  apply thick_of_pair (show z - ε < z + ε by linarith only [hε])
  intro x hx
  have small : x - z ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith only [hx.1,hx.2]
  obtain ⟨u, hu, v, hv, diff⟩ := cover small
  exact ⟨u, hu.1, z - v, hv.2, by linarith only [diff]⟩

/-- Zeta readings on any measurable set of positive measure above time one force the Born law. -/
theorem positive_schedule_iff (A : Response) {S : Set ℝ} (meas : MeasurableSet S)
    (pos : 0 < volume S) (above : S ⊆ Ioi 1) :
    (∀ t : Duration, t.val ∈ S → readsZeta A t) ↔ UniversalResponse.born A.val := by
  refine ⟨?_, fun law t ht => born_zeta A law t (above ht)⟩
  intro reads
  obtain ⟨K, sub, compact, mass⟩ := meas.exists_lt_isCompact pos
  obtain ⟨m, hm, least⟩ := compact.exists_isMinOn (nonempty_of_measure_ne_zero mass.ne') continuous_id.continuousOn
  have aboveOne : 1 < m := above (sub hm)
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let T := {t : Duration | t.val ∈ K}
  let E := inverseTime p ⁻¹' K
  have hE : MeasurableSet E := compact.isClosed.measurableSet.preimage (differentiable_inverseTime p).continuous.measurable
  have rich : thickSums E := by
    apply thick_of_volume hE
    by_contra small
    have null : volume E = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt small)
    have imageNull := null_image (differentiable_inverseTime p) (inverseTime_strict p).injective hE null
    have covered : K ⊆ inverseTime p '' E := by
      intro x hx
      have posx : (0 : ℝ) < x := lt_trans zero_lt_one (show 1 < x from above (sub hx))
      let t : Duration := ⟨x, posx⟩
      have eqn : inverseTime p (logOdds p t) = x := inverse_logOdds p t
      exact ⟨logOdds p t, (show inverseTime p (logOdds p t) ∈ K from eqn.symm ▸ hx), eqn⟩
    exact mass.ne' (measure_mono_null covered imageNull)
  have full := schedule_iff A p (S := T) ⟨⟨m,zero_lt_one.trans aboveOne⟩, hm⟩ aboveOne
    (fun t ht => isMinOn_iff.mp least t.val ht) ((clock_image p K).symm ▸ rich)
  exact full.mp (fun t ht => reads t (sub ht))

/-- The exceptional times can be discarded without measurability of the instrument. -/
theorem ae_schedule_iff (A : Response) {S : Set ℝ} (meas : MeasurableSet S)
    (pos : 0 < volume S) (above : S ⊆ Ioi 1) :
    (∀ᵐ x ∂volume.restrict S, ∀ h : 0 < x, readsZeta A ⟨x,h⟩) ↔ UniversalResponse.born A.val := by
  rw [ae_restrict_iff' meas]
  refine ⟨?_, fun law => Eventually.of_forall (fun x hx h => born_zeta A law ⟨x,h⟩ (above hx))⟩
  intro ae
  obtain ⟨N, bad, hn, null⟩ := exists_measurable_superset_of_null (ae_iff.mp ae)
  have remain : 0 < volume (S \ N) := (measure_sdiff_null null).symm ▸ pos
  apply (positive_schedule_iff A (meas.diff hn) remain (fun _ hx => above hx.1)).mp
  intro t ht
  by_contra fail
  exact ht.2 (bad (fun h => fail (h ht.1 t.property)))

theorem ae_critical_line_iff (s : ℂ) {S : Set ℝ} (meas : MeasurableSet S)
    (pos : 0 < volume S) (above : S ⊆ Ioi 1) :
    (∀ᵐ x ∂volume.restrict S, ∀ h : 0 < x, readsZeta (homogeneous s) ⟨x,h⟩) ↔ s.re = 1 / 2 :=
  (ae_schedule_iff _ meas pos above).trans (homogeneous_born_iff s)

#print axioms thick_of_volume
#print axioms positive_schedule_iff
#print axioms ae_schedule_iff
#print axioms ae_critical_line_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes
