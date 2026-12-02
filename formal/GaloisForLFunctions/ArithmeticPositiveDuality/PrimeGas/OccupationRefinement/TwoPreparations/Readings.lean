import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations.Envelope

/-! # The measured two-temperature contrast and its uniform error bounds -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations

open Filter ModeCapacities PacketReadout PacketCalibration NormalizedTrace MovingTime ScheduledOdds
open scoped Topology

def normalized (A : Response) (t : Duration) (b : TraceTemperature) :=
  discrepancy A t b / boltzmann b.val 2

/-- A secant between two actual prepared traces, with the state-three finite difference as its scale. -/
def contrast (A : Response) (t : Duration) (b : TraceTemperature) (h : Duration) :=
  (normalized A t b - normalized A t (later b h)) / (clockRatio b.val*(1-clockRatio h.val))

private def piece (A : Response) (t : Duration) (b : TraceTemperature) (k : ℕ) :=
  (fraction 3 k)^b.val * error A t (label k)

/-- Contribution of integer state k+4 to the normalized temperature difference. -/
def adjusted (A : Response) (t : Duration) (b : TraceTemperature) (h : Duration) (k : ℕ) :=
  (fraction 3 k)^b.val * multiplier h k * error A t (label k)

private theorem coeff (b : TraceTemperature) (k : ℕ) :
    boltzmann b.val (label k)/boltzmann b.val 3 = (fraction 3 k)^b.val := by
  simpa only [fraction,PNat.val_ofNat,Nat.cast_ofNat] using weight_ratio b.val 3 (label k)

private theorem piece_summable (A : Response) (t : Duration) (b : TraceTemperature) :
    Summable (piece A t b) := by
  have s := Equiv.pnatEquivNat.symm.summable_iff.mpr ((summable_boltzmann_iff b.val).mpr b.property)
  have weights : Summable fun k => boltzmann b.val (label k)/boltzmann b.val 3 :=
    ((summable_nat_add_iff 3).mpr s).div_const _
  apply weights.of_norm_bounded
  intro k
  rw [coeff,piece,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (base_pos 3 (by norm_num) k).le _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (base_pos 3 (by norm_num) k).le _) (error_norm _ _ _)

private theorem remaining (A : Response) (t : Duration) (b : TraceTemperature) :
    remainder A t b = ∑' k, piece A t b k := by
  change (∑' k, boltzmann b.val (label k)*error A t (label k))/boltzmann b.val 3 = _
  rw [←tsum_div_const]
  exact tsum_congr fun k => by rw [piece,←coeff]; ring

private theorem normalize (A : Response) (t : Duration) (b : TraceTemperature) :
    normalized A t b = error A t 2 + clockRatio b.val * (error A t 3 + ∑' k, piece A t b k) := by
  have eqn := scaled_discrepancy A t b
  have base : normalized A t b = scale b * (discrepancy A t b / boltzmann b.val 3) := by
    rw [normalized,scale]
    field_simp [(boltzmann_pos b.val 2).ne',(boltzmann_pos b.val 3).ne']
  rw [base,eqn,remaining,scale_clock]
  field_simp [(clockRatio_pos b.val).ne']
  ring

private theorem term_difference (A : Response) (t : Duration) (b : TraceTemperature) (h : Duration) (k : ℕ) :
    clockRatio b.val * piece A t b k - clockRatio (later b h).val * piece A t (later b h) k =
      (clockRatio b.val*(1-clockRatio h.val))*adjusted A t b h k := by
  have shift : (fraction 3 k)^(later b h).val = (fraction 3 k)^b.val * (fraction 3 k)^h.val :=
    Real.rpow_add (base_pos 3 (by norm_num) k) _ _
  rw [piece,piece,adjusted,multiplier,clock_later,shift,←mode_product k h.val]
  field_simp [(sub_pos.mpr (clockRatio_lt h.property)).ne']

/-- After subtraction state two cancels and the coefficient of state three is exactly one. -/
theorem contrast_series (A : Response) (t : Duration) (b : TraceTemperature) (h : Duration) :
    contrast A t b h = error A t 3 + ∑' k, adjusted A t b h k := by
  let r := clockRatio b.val
  let u := clockRatio h.val
  let v := clockRatio (later b h).val
  have nz : r*(1-u) ≠ 0 := (mul_pos (clockRatio_pos _) (sub_pos.mpr (clockRatio_lt h.property))).ne'
  have amount : r*(∑' k, piece A t b k) - v*(∑' k, piece A t (later b h) k) =
      (r*(1-u))*(∑' k, adjusted A t b h k) := by
    rw [←tsum_mul_left,←tsum_mul_left,←tsum_mul_left,
      ←((piece_summable A t b).mul_left r).tsum_sub ((piece_summable A t _).mul_left v)]
    exact tsum_congr (term_difference A t b h)
  rw [contrast,normalize,normalize]
  apply (div_eq_iff nz).mpr
  change error A t 2+r*(error A t 3+_) - (error A t 2+v*(error A t 3+_)) = _*(r*(1-u))
  rw [show v=r*u from clock_later b h] at amount ⊢
  linarith only [amount]

private theorem sum_bound (b : TraceTemperature) (hb : 3≤b.val) (f : ℕ → ℝ)
    (bound : ∀ k, ‖f k‖ ≤ major b k) : ‖∑' k, f k‖ ≤ envelope b := by
  have s := summable_major b hb
  have sf := s.of_norm_bounded bound
  exact (norm_tsum_le_tsum_norm sf.norm).trans (sf.norm.tsum_le_tsum bound s)

/-- Both estimates are uniform over observation times, temperature gaps and sequential responses. -/
theorem measurement_bounds (A : Response) (t : Duration) (b : TraceTemperature) (h : Duration)
    (hb : 3≤b.val) :
    |normalized A t b-error A t 2| ≤ clockRatio b.val*(1+envelope b) ∧
      |contrast A t b h-error A t 3| ≤ envelope b := by
  have bound := sum_bound b hb (piece A t b) (term_norm A t b)
  have diff := sum_bound b hb (adjusted A t b h) (difference_norm A t b h)
  have e := error_norm A t 3
  rw [Real.norm_eq_abs] at bound diff e
  rw [normalize,contrast_series,add_sub_cancel_left,add_sub_cancel_left,abs_mul,
    abs_of_pos (clockRatio_pos b.val)]
  exact ⟨mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add e bound))
    (clockRatio_pos _).le,diff⟩

#print axioms contrast_series
#print axioms measurement_bounds

/-- At an exact initial crossing near unit time, the next prepared trace has the
signed state-three bias, with its exact gap-dependent scale. -/
theorem next_reading_limit {ι : Type*} {l : Filter ι} (s : ℂ) (b : ι → TraceTemperature)
    (grows : Tendsto b l atTop) (t h : ι → Duration) (near : Tendsto (fun i => (t i).val) l (𝓝 1))
    (hits : ∀ᶠ i in l, ScheduledOdds.thermalReading (homogeneous s) (t i) (b i)) :
    Tendsto (fun i => normalized (homogeneous s) (t i) (later (b i) (h i)) /
      (clockRatio (b i).val*(1-clockRatio (h i).val))) l (𝓝 (-errorThree (2*s.re))) := by
  let A := homogeneous s
  have vanishes : Tendsto (fun i => contrast A (t i) (b i) (h i) - error A (t i) 3) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (envelope_vanishes.comp grows)
    filter_upwards [(cold.comp grows).eventually_ge_atTop (3:ℝ)] with i hb
    exact (measurement_bounds A (t i) (b i) (h i) hb).2
  have atThree (i : ι) : error A (t i) 3 = primeError (2*s.re) 3 (t i).val := by
    let p : Nat.Primes := ⟨3,Nat.prime_three⟩
    have eqn := prime_error_formula s p (t i)
    rw [←prime_weight p (t i).val] at eqn
    exact eqn
  have prime : Tendsto (fun i => error A (t i) 3) l (𝓝 (errorThree (2*s.re))) := by
    rw [funext atThree,←three_at_one]
    exact (three_continuous _).tendsto.comp near
  have limit := (vanishes.add prime).neg
  rw [zero_add] at limit
  apply limit.congr'
  filter_upwards [hits] with i hit
  have zero : normalized A (t i) (b i) = 0 := by rw [normalized,(reading_iff_zero _ _ _).mp hit,zero_div]
  change -(contrast A (t i) (b i) (h i)-error A (t i) 3 + error A (t i) 3) = _
  rw [sub_add_cancel,contrast,zero,zero_sub,neg_div,neg_neg]

#print axioms next_reading_limit

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations
