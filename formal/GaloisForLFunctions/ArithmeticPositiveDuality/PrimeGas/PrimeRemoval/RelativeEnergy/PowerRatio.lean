import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy.WindowProfile

/-! # Two successive removals measure the real exponent without an energy unit -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
open Filter Finset Topology Set

def ratio (t : ℝ) (N : ℕ) := window t 4 N / window t 2 N
def ratioLimit (t : ℝ) := 1 + (1/2:ℝ)^t/2

private theorem upper_pos (t : ℝ) {N : ℕ} (hN : 0 < N) : 0 < window t 2 N :=
  Finset.sum_pos (fun i _ => power_pos t i) (Finset.nonempty_Ico.mpr (Nat.div_lt_self hN (by decide)))

/-- Every index in the lower half precedes every index in the upper half. Comparing
one lower and one upper weight and summing proves monotonicity for all exponents. -/
theorem antitone_ratio {N : ℕ} (hN : 0 < N) : Antitone (fun t => ratio t N) := by
  intro t u htu
  let L := Finset.Ico (N/4) (N/2)
  let U := Finset.Ico (N/2) N
  have parts (v : ℝ) : window v 4 N = (∑ i ∈ L, power v i) + window v 2 N := by
    rw [window_eq,window_eq,Finset.sum_Ico_eq_sub _ (by omega : N/4 ≤ N/2)]
    unfold mass
    ring
  have pair (i : ℕ) (hi : i ∈ L) (j : ℕ) (hj : j ∈ U) :
      power u i * power t j ≤ power t i * power u j := by
    have pw (k : ℕ) : power u k = power t k * power (u-t) k := by
      unfold power
      rw [←Real.rpow_add (by positivity : 0 < (k:ℝ)+1)]
      congr 1
      ring
    have ij : i ≤ j := (Finset.mem_Ico.mp hi).2.le.trans (Finset.mem_Ico.mp hj).1
    have step : power (u-t) i ≤ power (u-t) j :=
      Real.rpow_le_rpow (by positivity) (add_le_add (Nat.cast_le.mpr ij) le_rfl) (sub_nonneg.mpr htu)
    rw [pw i,pw j]
    calc
      _ = (power t i * power t j) * power (u-t) i := by ring
      _ ≤ (power t i * power t j) * power (u-t) j :=
        mul_le_mul_of_nonneg_left step (mul_pos (power_pos t i) (power_pos t j)).le
      _ = _ := by ring
  have bound : (∑ i ∈ L, power u i) * window t 2 N ≤ (∑ i ∈ L, power t i) * window u 2 N := by
    simp only [Finset.sum_mul]
    simp only [window,Finset.mul_sum]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => pair i hi j hj
  change window u 4 N / window u 2 N ≤ window t 4 N / window t 2 N
  rw [parts t,parts u]
  apply (div_le_div_iff₀ (upper_pos u hN) (upper_pos t hN)).mpr
  nlinarith only [bound]

private theorem interval_cont (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => x^t) (Set.Icc a b) :=
  continuousOn_id.rpow_const fun _ hx => Or.inl (ha.trans_le hx.1).ne'

private theorem upperIntegral_pos (t : ℝ) : 0 < ∫ x in (1/2:ℝ)..1, x^t :=
  intervalIntegral.integral_pos (by norm_num) (interval_cont t (by norm_num))
    (fun x hx => (Real.rpow_pos_of_pos (lt_trans (by norm_num) hx.1) t).le)
    ⟨1,⟨by norm_num,le_rfl⟩,by simp⟩

/-- Dilating the lower integration interval by two gives precisely the upper one. -/
private theorem integral_ratio (t : ℝ) :
    (∫ x in (1/4:ℝ)..1, x^t) / (∫ x in (1/2:ℝ)..1, x^t) = ratioLimit t := by
  let H := ∫ x in (1/2:ℝ)..1, x^t
  let L := ∫ x in (1/4:ℝ)..(1/2), x^t
  have pos : 0 < H := upperIntegral_pos t
  have map := intervalIntegral.integral_comp_mul_right (a:=(1/2:ℝ)) (b:=1)
    (fun x : ℝ => x^t) (c:=(1/2:ℝ)) (by norm_num)
  have terms : (∫ x in (1/2:ℝ)..1, (x*(1/2))^t) = H*(1/2:ℝ)^t := by
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact Real.mul_rpow (le_trans (by norm_num) hx.1) (by norm_num)
  rw [terms] at map
  have lower : H*(1/2:ℝ)^t = 2*L := by
    convert map using 1
    norm_num [L,smul_eq_mul]
  have integrable (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun x : ℝ => x^t) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (by simpa [Set.uIcc_of_le hab] using (interval_cont t (b:=b) ha))
  have add := intervalIntegral.integral_add_adjacent_intervals
    (integrable (1/4) (1/2) (by norm_num) (by norm_num)) (integrable (1/2) 1 (by norm_num) (by norm_num))
  change L + H = _ at add
  rw [←add]
  change (L+H)/H = 1+(1/2:ℝ)^t/2
  apply (div_eq_iff pos.ne').mpr
  linarith only [lower]

theorem fixed_ratio (t : ℝ) : Tendsto (ratio t) atTop (𝓝 (ratioLimit t)) := by
  have base := upperIntegral_pos t
  have lim := (profile_limit t (by decide : 0 < 4)).div (profile_limit t (by decide : 0 < 2)) base.ne'
  rw [←integral_ratio t]
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have p : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  change profile t 4 N / profile t 2 N = window t 4 N / window t 2 N
  rw [profile_eq,profile_eq]
  field_simp [(Real.rpow_pos_of_pos p t).ne',p.ne',(upper_pos t hN).ne']

theorem strictAnti_limit : StrictAnti ratioLimit := by
  intro x y h
  change 1+(1/2:ℝ)^y/2 < 1+(1/2:ℝ)^x/2
  linarith only [Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) h]

#print axioms antitone_ratio
#print axioms fixed_ratio
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
