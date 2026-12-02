import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings.Tail
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings.Jets

/-! # The second displacement of an exact thermal zeta reading -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings

open ModeCapacities PacketCalibration ScheduledOdds NormalizedTrace MovingTime Filter
open scoped Topology

def correction (c : ℝ) := errorFour c / slopeTwo c

def secondReading (b : TraceTemperature) (t : Duration) (K : ℝ) :=
  ((1-t.val)-K*scale b)/(scale b*relative b)

theorem second_formula (b : TraceTemperature) (t : Duration) (K : ℝ) :
    secondReading b t K = (2:ℝ)^b.val * ((1-t.val)-K*(2/3:ℝ)^b.val) := by
  rw [secondReading,joined_scale,scale_rpow,Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2),Real.one_rpow,
    div_div_eq_mul_div,div_one,mul_comm]

private theorem prime_term (s : ℂ) (t : Duration) (p : Nat.Primes) :
    error (homogeneous s) t (SquareTest.rayState p 1) = primeError (2*s.re) p.val t.val := by
  have h := prime_error_formula s p t
  rw [←prime_weight p t.val] at h
  exact h

private theorem rescale {d r q A K B C R : ℝ} (hr : r ≠ 0) (hq : q ≠ 0) (ha : A ≠ 0)
    (measured : 0 = (-d*A+d^2*B)/r + (K*A-d*C) + R) :
    (d-K*r)/(r*q) = (R/q + (r/q)*((d/r)^2*B - (d/r)*C))/A := by
  have eqn : (d-K*r)*A = r*R+d^2*B-r*d*C := by
    field_simp [hr] at measured
    linarith only [measured]
  calc
    _ = ((d-K*r)*A)/((r*q)*A) := (mul_div_mul_right _ _ ha).symm
    _ = _ := by rw [eqn]; field_simp [hr,hq,ha]; ring

private theorem exact_rescaling (s : ℂ) (off : s.re ≠ 1/2) (b : TraceTemperature) (t : Duration)
    (hit : ScheduledOdds.thermalReading (homogeneous s) t b) :
    let c := 2*s.re
    let d := (1-t.val)/scale b
    secondReading b t (displacement c) =
      (remainder (homogeneous s) t b / relative b +
       (scale b/relative b)*(d^2*curvature c t.val-d*tangentThree c t.val))/slopeTwo c := by
  let c := 2*s.re
  have off' : c ≠ 1 := fun h => off (by dsimp only [c] at h; linarith only [h])
  have eqn := scaled_discrepancy (homogeneous s) t b
  rw [(reading_iff_zero _ _ _).mp hit, zero_div] at eqn
  have prime2 := prime_term s t ⟨2,Nat.prime_two⟩
  have prime3 := prime_term s t ⟨3,Nat.prime_three⟩
  change error (homogeneous s) t 2 = primeError c 2 t.val at prime2
  change error (homogeneous s) t 3 = primeError c 3 t.val at prime3
  rw [prime2,prime3,two_jet,three_jet] at eqn
  apply rescale (scale_pos b).ne' (relative_pos b).ne' (slope_ne off')
  rwa [displacement,div_mul_cancel₀ _ (slope_ne off')]

/-- State four determines the first correction to the displacement caused by primes
two and three. The formula holds along any family of exact crossings approaching one from below. -/
theorem second_limit {ι : Type*} {l : Filter ι} (s : ℂ) (off : s.re ≠ 1/2)
    (b : ι → TraceTemperature) (coldPrep : Tendsto b l atTop) (t : ι → Duration)
    (near : Tendsto (fun i => (t i).val) l (𝓝 1)) (below : ∀ᶠ i in l, (t i).val < 1)
    (hits : ∀ᶠ i in l, ScheduledOdds.thermalReading (homogeneous s) (t i) (b i)) :
    Tendsto (fun i => secondReading (b i) (t i) (displacement (2*s.re))) l (𝓝 (correction (2*s.re))) := by
  let c := 2*s.re
  have u := crossing_rate s off b coldPrep t near below hits
  have v := (curvature_continuous c).tendsto.comp near
  have w := (tangent_continuous c).tendsto.comp near
  have bounded := ((u.pow 2).mul v).sub (u.mul w)
  have tiny := (relative_decay.comp coldPrep).mul bounded
  have limit := ((pair_from_tail s b coldPrep t near).add tiny).div_const (slopeTwo c)
  rw [zero_mul,add_zero] at limit
  apply limit.congr'
  exact hits.mono (fun i h => (exact_rescaling s off (b i) (t i) h).symm)

#print axioms second_limit
#print axioms second_formula

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings
