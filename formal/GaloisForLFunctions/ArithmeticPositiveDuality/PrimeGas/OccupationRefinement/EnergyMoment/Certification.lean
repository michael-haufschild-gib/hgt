import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment.Readings
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations.Certification

/-! # Detecting the critical exponent with weight and energy in one preparation -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment

open Filter Set ModeCapacities PacketReadout PacketCalibration NormalizedTrace MovingTime ScheduledOdds
open TwoPreparations
open scoped Topology

/-- At an exact weight reading approaching unit time, the energy difference has a signed leading term. -/
theorem crossing_energy {ι : Type*} {l : Filter ι} (s : ℂ) (b : ι → TraceTemperature)
    (coldTemps : Tendsto b l atTop) (t : ι → Duration)
    (near : Tendsto (fun i => (t i).val) l (𝓝 1))
    (hits : ∀ᶠ i in l, ScheduledOdds.thermalReading (homogeneous s) (t i) (b i)) :
    Tendsto (fun i => (3:ℝ)^(b i).val * bias (homogeneous s) (t i) (b i))
      l (𝓝 (spacing * errorThree (2*s.re))) := by
  let A := homogeneous s
  have tail : Tendsto (fun i => centered A (t i) (b i) - spacing * error A (t i) 3) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (envelope_vanishes.comp coldTemps)
    filter_upwards [(cold.comp coldTemps).eventually_ge_atTop (3:ℝ)] with i hb
    exact centered_bound A (t i) (b i) hb
  have atThree (i : ι) : error A (t i) 3 = primeError (2*s.re) 3 (t i).val := by
    let p : Nat.Primes := ⟨3,Nat.prime_three⟩
    have eqn := prime_error_formula s p (t i)
    rw [←prime_weight p (t i).val] at eqn
    exact eqn
  have prime : Tendsto (fun i => error A (t i) 3) l (𝓝 (errorThree (2*s.re))) := by
    rw [funext atThree,←three_at_one]
    exact (three_continuous _).tendsto.comp near
  have limit := tail.add (prime.const_mul spacing)
  rw [zero_add] at limit
  apply limit.congr'
  filter_upwards [hits] with i hit
  rw [sub_add_cancel,centered,(reading_iff_zero _ _ _).mp hit,mul_zero,sub_zero,div_eq_mul_inv,mul_comm]
  have expForm : (boltzmann (b i).val 3)⁻¹ = (3:ℝ)^(b i).val := by
    rw [boltzmann,neg_mul,Real.exp_neg,inv_inv,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
    change Real.exp ((b i).val * Real.log (3:ℝ)) = _
    rw [mul_comm]
  rw [expForm]

/-- The signed coefficient determines the real part of the exponent, including on the line. -/
theorem coefficient_strictAnti : StrictAnti (fun x : ℝ => spacing * errorThree (2*x)) := by
  intro x y lt
  apply mul_lt_mul_of_pos_left _ spacing_pos
  apply sub_lt_sub_right
  apply one_div_lt_one_div_of_lt (add_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _))
  apply add_lt_add_right
  exact Real.strictMono_rpow_of_base_gt_one (by norm_num) (mul_lt_mul_of_pos_left lt (by norm_num))

theorem coefficient_zero (x : ℝ) : spacing * errorThree (2*x) = 0 ↔ x = 1/2 := by
  have atHalf : spacing * errorThree (2*(1/2)) = 0 := by norm_num [errorThree]
  rw [←atHalf]
  exact coefficient_strictAnti.injective.eq_iff

/-- At any sufficiently cold temperature an off-line gas cannot match both ordinary readings
at the same time in a prescribed compact set. -/
theorem no_joint_reading (s : ℂ) (off : s.re ≠ 1/2) (K : Set Duration) (compact : IsCompact K)
    (inh : K.Nonempty) : ∀ᶠ b : TraceTemperature in atTop, ∀ t ∈ K,
      ¬ (ScheduledOdds.thermalReading (homogeneous s) t b ∧ bias (homogeneous s) t b = 0) := by
  obtain ⟨δ,pos,separate⟩ := uniform_separation s off K compact inh
  have vanishes : Tendsto (fun b : TraceTemperature => envelope b + envelope b / spacing) atTop (𝓝 0) := by
    simpa only [zero_div,add_zero] using envelope_vanishes.add (envelope_vanishes.div_const spacing)
  filter_upwards [separate,vanishes.eventually_lt_const pos,cold.eventually_ge_atTop (3:ℝ)]
    with b lower small hb
  intro t ht joint
  let A := homogeneous s
  let h : Duration := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
  have mass := (reading_iff_zero _ _ _).mp joint.1
  have base : normalized A t b = 0 := by rw [normalized,mass,zero_div]
  have energy : centered A t b = 0 := by rw [centered,joint.2,mass,mul_zero,sub_zero,zero_div]
  have diff := (measurement_bounds A t b h hb).2
  have bound := centered_bound A t b hb
  rw [energy,zero_sub,abs_neg,abs_mul,abs_of_pos spacing_pos] at bound
  have state : |error A t 3| ≤ envelope b / spacing :=
    (le_div_iff₀ spacing_pos).mpr ((mul_comm _ _).trans_le bound)
  have triangle := abs_add_le (contrast A t b h - error A t 3) (error A t 3)
  rw [sub_add_cancel] at triangle
  have far := lower t ht h
  rw [show normalized (homogeneous s) t b=0 from base,abs_zero,zero_add] at far
  exact small.not_ge (far.trans (triangle.trans (add_le_add diff state)))

/-- Matching both traces at arbitrarily cold single preparations, with an adjustable
clock in a compact window, characterizes the critical line. -/
theorem joint_criterion (s : ℂ) (K : Set Duration) (compact : IsCompact K) (inh : K.Nonempty) :
    (∃ᶠ b : TraceTemperature in atTop, ∃ t ∈ K,
      ScheduledOdds.thermalReading (homogeneous s) t b ∧
        ContinuousLinearMap.opTrace (energyOperator (homogeneous s) t b) =
          -deriv riemannZeta ((b.val+t.val : ℝ) : ℂ)) ↔
        s.re = 1/2 := by
  constructor
  · intro frequent
    by_contra off
    obtain ⟨b,⟨t,ht,hits⟩,impossible⟩ := (frequent.and_eventually (no_joint_reading s off K compact inh)).exists
    exact impossible t ht ⟨hits.1,(bias_zero_iff _ _ _).mpr hits.2⟩
  · intro line
    obtain ⟨t,ht⟩ := inh
    apply Eventually.frequently
    apply Eventually.of_forall
    intro b
    have pop := born_population _ ((homogeneous_born_iff s).mpr line) t
    have law := trace_of_population _ t pop (ScheduledOdds.prep b)
    exact ⟨t,ht,⟨law.1.mpr (later b t).property,law.2 (later b t).property⟩,(bias_zero_iff _ _ _).mp (critical_bias s line t b)⟩

/-- In the same fixed clock window, weight alone always has an exact reading at sufficiently low
temperature. Requiring the energy as well selects the line. -/
theorem fixed_window (s : ℂ) :
    let lo : Duration := ⟨1/2,show (0:ℝ)<1/2 by norm_num⟩
    let hi : Duration := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
    (∀ᶠ b : TraceTemperature in atTop, ∃ t ∈ Icc lo hi, ScheduledOdds.thermalReading (homogeneous s) t b) ∧
    ((∃ᶠ b : TraceTemperature in atTop, ∃ t ∈ Icc lo hi,
      ScheduledOdds.thermalReading (homogeneous s) t b ∧
        ContinuousLinearMap.opTrace (energyOperator (homogeneous s) t b) =
          -deriv riemannZeta ((b.val+t.val : ℝ) : ℂ)) ↔ s.re=1/2) := by
  let a : Ioo (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  dsimp only
  refine ⟨(adjustable_clock s a).1,joint_criterion s _ ?_ ?_⟩
  · apply Subtype.isCompact_iff.mpr
    convert (isCompact_Icc : IsCompact (Icc (1/2:ℝ) 1)) using 1
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hx
      exact ⟨⟨x,show 0 < x from (by norm_num : (0:ℝ)<1/2).trans_le hx.1⟩,hx,rfl⟩
  · exact nonempty_Icc.mpr (show (1/2:ℝ)≤1 by norm_num)

#print axioms fixed_window
#print axioms crossing_energy
#print axioms coefficient_strictAnti
#print axioms coefficient_zero
#print axioms no_joint_reading
#print axioms joint_criterion

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment
