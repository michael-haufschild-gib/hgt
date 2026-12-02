import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.PrimeErrors
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.Remainder

/-! # The scaled zeta discrepancy for times approaching the balance of state two -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime

open Set ModeCapacities PacketCalibration ScheduledOdds Filter NormalizedTrace
open scoped Topology

private theorem two_term (s : ℂ) (t : Duration) :
    error (homogeneous s) t 2 = primeError (2*s.re) 2 t.val := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have h := prime_error_formula s p t
  rw [← prime_weight p t.val] at h
  change error (homogeneous s) t (SquareTest.rayState p 1) = primeError (2*s.re) (p.val:ℝ) t.val at h
  rw [show SquareTest.rayState p 1 = 2 from rfl] at h
  simpa only [p,Nat.cast_ofNat] using h

private theorem three_term (s : ℂ) (t : Duration) :
    error (homogeneous s) t 3 = primeError (2*s.re) 3 t.val := by
  let p : Nat.Primes := ⟨3,Nat.prime_three⟩
  have h := prime_error_formula s p t
  rw [← prime_weight p t.val] at h
  change error (homogeneous s) t (SquareTest.rayState p 1) = primeError (2*s.re) (p.val:ℝ) t.val at h
  rw [show SquareTest.rayState p 1 = 3 from rfl] at h
  simpa only [p,Nat.cast_ofNat] using h

/-- Difference quotient at the prime-two balance. -/
def quotient (c x : ℝ) := (primeError c 2 x - primeError c 2 1)/(x-1)

private theorem slope_limit {ι : Type*} {l : Filter ι} (c : ℝ) (t : ι → Duration)
    (near : Tendsto (fun b => (t b).val) l (𝓝 1))
    (below : ∀ᶠ b in l, (t b).val < 1) :
    Tendsto (fun b => quotient c (t b).val) l (𝓝 (slopeTwo c)) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp (two_derivative c)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨near,below.mono fun _ ht => ne_of_lt ht⟩)
  simpa only [Function.comp_def,slope_def_field,quotient] using h

def scaled (s : ℂ) (t : Duration) (b : TraceTemperature) :=
  discrepancy (homogeneous s) t b / boltzmann b.val 3

private theorem expansion (s : ℂ) (t : Duration) (b : TraceTemperature) (below : t.val < 1) :
    scaled s t b = -((1-t.val)/scale b)*quotient (2*s.re) t.val +
      primeError (2*s.re) 3 t.val + remainder (homogeneous s) t b := by
  rw [scaled, scaled_discrepancy, two_term, three_term]
  have h : t.val-1 ≠ 0 := sub_ne_zero.mpr below.ne
  rw [quotient,balanced,sub_zero]
  field_simp [h,(scale_pos b).ne']
  ring

theorem scaled_iff_reading (s : ℂ) (t : Duration) (b : TraceTemperature) :
    scaled s t b = 0 ↔ ScheduledOdds.thermalReading (homogeneous s) t b := by
  rw [reading_iff_zero,scaled,div_eq_zero_iff]
  simp only [(boltzmann_pos b.val 3).ne', or_false]

/-- Every exact crossing approaching time one from below has the same scaled displacement. -/
theorem crossing_rate {ι : Type*} {l : Filter ι} (s : ℂ) (off : s.re ≠ 1/2)
    (β : ι → TraceTemperature) (grows : Tendsto β l atTop) (t : ι → Duration)
    (near : Tendsto (fun b => (t b).val) l (𝓝 1))
    (below : ∀ᶠ b in l, (t b).val < 1)
    (hits : ∀ᶠ b in l, ScheduledOdds.thermalReading (homogeneous s) (t b) (β b)) :
    Tendsto (fun b => (1-(t b).val)/scale (β b)) l (𝓝 (displacement (2*s.re))) := by
  let c := 2*s.re
  have diff : c ≠ 1 := fun eqn => off (by dsimp only [c] at eqn; linarith only [eqn])
  have deriv := slope_limit c t near below
  have rest := ((three_continuous c).tendsto.comp near).add (remainder_along (homogeneous s) β grows t)
  rw [three_at_one,add_zero] at rest
  apply (rest.div deriv (slope_ne diff)).congr'
  filter_upwards [below,hits,deriv.eventually_ne (slope_ne diff)] with b hb hit nz
  have eqn := expansion s (t b) (β b) hb
  rw [(scaled_iff_reading _ _ _).mpr hit] at eqn
  apply (div_eq_iff nz).mpr
  change primeError (2*s.re) 3 (t b).val + remainder (homogeneous s) (t b) (β b) =
    ((1-(t b).val)/scale (β b))*quotient (2*s.re) (t b).val
  linarith only [eqn]

/-- A positive extension makes the apparatus defined even for warm inputs. Along
cold preparations any fixed displacement y gives the actual time 1 − y (2/3)^β. -/
def shifted (y : ℝ) (b : TraceTemperature) : Duration :=
  ⟨max (1/2) (1-y*scale b), lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)⟩

theorem shifted_eq (y : ℝ) : ∀ᶠ b in atTop, (shifted y b).val = 1-y*scale b := by
  have h : Tendsto (fun b => 1-y*scale b) atTop (𝓝 (1:ℝ)) := by
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds (x := (1:ℝ)) |>.sub (scale_vanishes.const_mul y)
  exact (h.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).mono fun _ hb => max_eq_right hb.le

/-- The limiting scaled trace is affine in the displacement, with a simple zero at K. -/
theorem profile_limit (s : ℂ) {y : ℝ} (pos : 0 < y) :
    Tendsto (fun b => scaled s (shifted y b) b) atTop (𝓝 (errorThree (2*s.re)-y*slopeTwo (2*s.re))) := by
  let t := shifted y
  have near : Tendsto (fun b => (t b).val) atTop (𝓝 (1:ℝ)) := by
    apply Filter.Tendsto.congr' ((shifted_eq y).mono (fun _ h => h.symm))
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds (x := (1:ℝ)) |>.sub (scale_vanishes.const_mul y)
  have below : ∀ᶠ b in atTop, (t b).val < 1 := by
    filter_upwards [shifted_eq y] with b hb
    rw [show (t b).val=1-y*scale b from hb]
    exact sub_lt_self _ (mul_pos pos (scale_pos b))
  have h := ((slope_limit (2*s.re) t near below).const_mul (-y)).add
    ((three_continuous (2*s.re)).tendsto.comp near)
  have limit := h.add (remainder_along (homogeneous s) id tendsto_id t)
  rw [three_at_one,add_zero,neg_mul,neg_add_eq_sub] at limit
  apply limit.congr'
  filter_upwards [shifted_eq y,below] with b eqn hb
  rw [expansion s (t b) b hb]
  have ratio : (1-(t b).val)/scale b=y := by
    rw [show (t b).val=1-y*scale b from eqn, sub_sub_cancel, mul_div_cancel_right₀ _ (scale_pos b).ne']
  rw [ratio]
  rfl

#print axioms crossing_rate
#print axioms profile_limit

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime
