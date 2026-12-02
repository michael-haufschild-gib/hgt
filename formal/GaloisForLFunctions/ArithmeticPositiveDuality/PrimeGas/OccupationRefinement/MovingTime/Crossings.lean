import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.Scaling

/-! # Exact off-critical zeta measurements and their displacement from time one -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime

open Set Filter ModeCapacities PacketCalibration NormalizedTrace ScheduledOdds
open scoped Topology

private theorem parameter_continuous (s : ℂ) (b : TraceTemperature) :
    Continuous (fun y : ℝ => scaled s (shifted y b) b / slopeTwo (2*s.re)) := by
  have times : Continuous (fun y : ℝ => shifted y b) := by
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const))
  exact (((discrepancy_continuous s b).comp times).div_const _).div_const _

/-- The measured trace has an exact crossing in every fixed bracket about the
predicted displacement, at all sufficiently large real inverse temperatures. -/
theorem bracket (s : ℂ) (off : s.re ≠ 1/2) {x y : ℝ}
    (pos : 0 < x) (left : x < displacement (2*s.re)) (right : displacement (2*s.re) < y) :
    ∀ᶠ b : TraceTemperature in atTop, ∃ z ∈ Ioo x y, ScheduledOdds.thermalReading (homogeneous s) (shifted z b) b := by
  let c := 2*s.re
  have diff : c ≠ 1 := fun eqn => off (by dsimp only [c] at eqn; linarith only [eqn])
  have nz := slope_ne diff
  have limit (z : ℝ) (hz : 0 < z) : Tendsto (fun b => scaled s (shifted z b) b / slopeTwo c)
      atTop (𝓝 (displacement c-z)) := by
    have h := (profile_limit s hz).div_const (slopeTwo c)
    have eqn : (errorThree c-z*slopeTwo c)/slopeTwo c = displacement c-z := by
      rw [sub_div, mul_div_cancel_right₀ _ nz, displacement]
    exact eqn ▸ h
  have signs := (limit x pos).eventually_const_lt (sub_pos.mpr left)
  have ends := (limit y (pos.trans (left.trans right))).eventually_lt_const (sub_neg.mpr right)
  filter_upwards [signs,ends] with b hx hy
  obtain ⟨z,hz,zero⟩ := intermediate_value_Ioo' (left.trans right).le
    (parameter_continuous s b).continuousOn (show _ ∈ Ioo _ _ from ⟨hy,hx⟩)
  refine ⟨z,hz,(scaled_iff_reading _ _ _).mp ?_⟩
  exact (div_eq_zero_iff.mp zero).resolve_right nz

/-- Allowing the observation time to change with the preparation produces exact zeta
readings off the critical line. Their distance from time one has a positive leading constant. -/
theorem moving_time_crossings (s : ℂ) (off : s.re ≠ 1/2) :
    ∃ t : TraceTemperature → Duration,
      (∀ᶠ b in atTop, ScheduledOdds.thermalReading (homogeneous s) (t b) b ∧ (t b).val < 1) ∧
      Tendsto (fun b => (t b).val) atTop (𝓝 1) ∧
      Tendsto (fun b => (1-(t b).val)/scale b) atTop (𝓝 (displacement (2*s.re))) := by
  classical
  let K := displacement (2*s.re)
  have hk : 0 < K := displacement_pos (fun eqn => off (by linarith only [eqn]))
  let good (b : TraceTemperature) (z : ℝ) :=
    z ∈ Ioo (K/2) (2*K) ∧ ScheduledOdds.thermalReading (homogeneous s) (shifted z b) b
  have many : ∀ᶠ b in atTop, ∃ z, good b z :=
    bracket s off (half_pos hk) (half_lt_self hk) (by linarith only [hk])
  let z (b : TraceTemperature) := if h : ∃ x, good b x then h.choose else K
  have picked : ∀ᶠ b in atTop, good b (z b) := many.mono fun b h => by
    dsimp only [z]
    rw [dif_pos h]
    exact h.choose_spec
  let t (b : TraceTemperature) := shifted (z b) b
  have small : Tendsto (fun b => z b * scale b) atTop (𝓝 0) := by
    apply squeeze_zero' (picked.mono (fun b h => mul_nonneg ((half_pos hk).trans h.1.1).le (scale_pos b).le))
      (picked.mono (fun b h => mul_le_mul_of_nonneg_right h.1.2.le (scale_pos b).le))
    simpa only [mul_zero] using scale_vanishes.const_mul (2*K)
  have lim : Tendsto (fun b => 1-z b*scale b) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub small
  have same : ∀ᶠ b in atTop, (t b).val = 1-z b*scale b :=
    (lim.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).mono fun _ h => max_eq_right h.le
  have near : Tendsto (fun b => (t b).val) atTop (𝓝 1) := lim.congr' (same.mono fun _ h => h.symm)
  have hits : ∀ᶠ b in atTop, ScheduledOdds.thermalReading (homogeneous s) (t b) b := picked.mono fun _ h => h.2
  have below : ∀ᶠ b in atTop, (t b).val < 1 := by
    filter_upwards [same,picked] with b eqn h
    rw [eqn]
    exact sub_lt_self _ (mul_pos ((half_pos hk).trans h.1.1) (scale_pos b))
  exact ⟨t,hits.and below,near,crossing_rate s off id tendsto_id t near below hits⟩

/-- Every positive window immediately below one eventually contains an exact reading. -/
theorem crossings_in_window (s : ℂ) (off : s.re ≠ 1/2) (a : Duration) (before : a.val < 1) :
    ∀ᶠ b : TraceTemperature in atTop, ∃ t : Duration, a < t ∧ t.val < 1 ∧ ScheduledOdds.thermalReading (homogeneous s) t b := by
  obtain ⟨t,hits,near,_⟩ := moving_time_crossings s off
  filter_upwards [hits,near.eventually_const_lt before] with b hb later
  exact ⟨t b,later,hb.2,hb.1⟩

private theorem readings_on_line (s : ℂ) (line : s.re = 1/2) (t : Duration) (b : TraceTemperature) :
    ScheduledOdds.thermalReading (homogeneous s) t b := by
  have pop := born_population _ ((homogeneous_born_iff s).mpr line) t
  have h := trace_of_population _ t pop (ScheduledOdds.prep b)
  have later : 1 < b.val+t.val := b.property.trans (lt_add_of_pos_right _ t.property)
  exact ⟨h.1.mpr later,h.2 later⟩

/-- Fixing the observation time preserves critical-line identification even after
discarding every measurement below an arbitrary inverse-temperature threshold. -/
theorem fixed_time_iff (s : ℂ) (t : Duration) :
    (∀ᶠ b : TraceTemperature in atTop, ScheduledOdds.thermalReading (homogeneous s) t b) ↔ s.re = 1/2 := by
  refine ⟨?_,fun line => Eventually.of_forall (readings_on_line s line t)⟩
  intro hits
  let seq (j : ℕ) : TraceTemperature := ⟨(j:ℝ)+2, by linarith only [Nat.cast_nonneg (α := ℝ) j]⟩
  have grows : Tendsto (fun j => (seq j).val) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have cofinal : Tendsto seq atTop atTop := tendsto_atTop.mpr (fun b => grows.eventually_ge_atTop b.val)
  apply (first_prime_critical_iff s t seq grows).mp
  apply tendsto_const_nhds.congr'
  filter_upwards [cofinal.eventually hits] with j hj
  rw [(reading_iff_zero _ _ _).mp hj,zero_div]

/-- At a temperature-dependent observation time every complex power can reproduce
the zeta trace inside any window ending at one. -/
theorem movable_time_all_powers (s : ℂ) (a : Set.Ioo (0:ℝ) 1) :
    ∀ᶠ b : TraceTemperature in atTop, ∃ t : Duration,
      a.val < t.val ∧ t.val < 1 ∧ ScheduledOdds.thermalReading (homogeneous s) t b := by
  by_cases line : s.re = 1/2
  · let t : Duration := ⟨(a.val+1)/2, show 0 < (a.val+1)/2 from
      div_pos (add_pos a.property.1 zero_lt_one) (by norm_num)⟩
    have bounds : a.val < t.val ∧ t.val < 1 := by
      change a.val < (a.val+1)/2 ∧ (a.val+1)/2 < 1
      constructor <;> linarith only [a.property.2]
    exact Eventually.of_forall (fun b => ⟨t,bounds.1,bounds.2,readings_on_line s line t b⟩)
  · exact crossings_in_window s line ⟨a.val,a.property.1⟩ a.property.2

#print axioms fixed_time_iff
#print axioms movable_time_all_powers
#print axioms bracket
#print axioms moving_time_crossings
#print axioms crossings_in_window

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime
