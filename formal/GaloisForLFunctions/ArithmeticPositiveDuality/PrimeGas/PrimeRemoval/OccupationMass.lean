import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.EnergyWindow
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries

/-! # Limiting proportions of power-weighted integer occupations -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset Asymptotics

theorem summable_power_iff (t : ℝ) : Summable (power t) ↔ t < -1 := by
  change Summable (fun i : ℕ => ((i:ℝ)+1)^t) ↔ _
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^t) 1).trans Real.summable_nat_rpow

theorem mass_diverges {t : ℝ} (ht : -1 ≤ t) : Tendsto (mass t) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (power_pos t i).le)).mp
    (fun h => ht.not_gt ((summable_power_iff t).mp h))

/-- Ratios of positive divergent partial sums inherit the limit of their summand ratios. -/
private theorem average {f g : ℕ → ℝ} {c : ℝ} (hg : ∀ i, 0<g i)
    (diverges : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop)
    (h : Tendsto (fun i => f i / g i) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i ∈ range n, f i)/(∑ i ∈ range n, g i)) atTop (𝓝 c) := by
  have small : (fun i => f i-c*g i) =o[atTop] g := by
    apply (isLittleO_iff_tendsto' (.of_forall fun i hi => ((hg i).ne' hi).elim)).mpr
    simpa only [sub_div,mul_div_cancel_right₀ _ (hg _).ne',sub_self] using h.sub_const c
  have summed := small.sum_range (fun i => (hg i).le) diverges
  have nz := diverges.eventually_ne_atTop 0
  have limit := (isLittleO_iff_tendsto' (nz.mono fun _ hn hz => (hn hz).elim)).mp summed
  apply tendsto_sub_nhds_zero_iff.mp
  apply limit.congr'
  filter_upwards [nz] with n hn
  rw [sum_sub_distrib,←mul_sum,sub_div,mul_div_cancel_right₀ _ hn]

/-- After dividing by the reference weight, each residue in a block of d labels
approaches the same factor d^t. The offset b stays fixed. -/
private theorem term_ratio (t : ℝ) {d : ℕ} (hd : 0<d) (b : ℕ) :
    Tendsto (fun n : ℕ => power t (d*n+b)/power t n) atTop (𝓝 ((d:ℝ)^t)) := by
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have sm := inf.inv_tendsto_atTop.const_mul ((b:ℝ)+1-d)
  have lim := sm.const_add (d:ℝ)
  simp only [mul_zero,add_zero] at lim
  have cont := (Real.continuousAt_rpow_const (d:ℝ) t
    (Or.inl (Nat.cast_ne_zero.mpr hd.ne'))).tendsto.comp lim
  apply cont.congr
  intro n
  change ((d:ℝ)+((b:ℝ)+1-d)*((n:ℝ)+1)⁻¹)^t = _
  rw [power,power,←Real.div_rpow (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

private def block (t : ℝ) (d b n : ℕ) :=
  ∑ j ∈ range d, power t (b+d*n+j)

private theorem mass_blocks (t : ℝ) (d b n : ℕ) :
    mass t (b+d*n) = mass t b + ∑ k ∈ range n, block t d b k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show mass t (b+d*n+d) =
        mass t (b+d*n) + block t d b n from sum_range_add _ _ _,ih,sum_range_succ,add_assoc]

private theorem blocks_ratio {t : ℝ} (ht : -1 ≤ t) {d : ℕ} (hd : 0<d) (b : ℕ) :
    Tendsto (fun n => mass t (b+d*n)/mass t n) atTop (𝓝 ((d:ℝ)*(d:ℝ)^t)) := by
  have each (j : ℕ) : Tendsto (fun n : ℕ => power t (b+d*n+j)/power t n) atTop (𝓝 ((d:ℝ)^t)) := by
    exact (term_ratio t hd (b+j)).congr fun n => by rw [show b+d*n+j = d*n+(b+j) by omega]
  have hb : Tendsto (fun n => block t d b n / power t n) atTop (𝓝 ((d:ℝ)*(d:ℝ)^t)) := by
    simpa only [block,div_eq_mul_inv,sum_mul,sum_const,card_range,nsmul_eq_mul] using
      (tendsto_finsetSum (range d) (fun j _ => each j))
  have avg := average (fun i => power_pos t i) (mass_diverges ht) hb
  have first := (mass_diverges ht).inv_tendsto_atTop.const_mul (mass t b)
  have both := first.add avg
  simp only [mul_zero,zero_add] at both
  apply both.congr
  intro n
  rw [mass_blocks,add_div,div_eq_mul_inv (mass t b)]
  rfl

/-- On and below the summability threshold, the mass up to the cutoff divided by
the mass up to its d-th part tends to d times the local weight dilation. -/
theorem cutoff_ratio {t : ℝ} (ht : -1 ≤ t) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => mass t N / mass t (N/d)) atTop (𝓝 ((d:ℝ)*(d:ℝ)^t)) := by
  have floorInf := Nat.tendsto_div_const_atTop hd.ne'
  have lower := (blocks_ratio ht hd 0).comp floorInf
  have upper := (blocks_ratio ht hd d).comp floorInf
  simp only [Nat.zero_add] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro N
    apply div_le_div_of_nonneg_right _ (sum_nonneg fun i _ => (power_pos t i).le)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self N d))
      fun i _ _ => (power_pos t i).le
  · intro N
    apply div_le_div_of_nonneg_right _ (sum_nonneg fun i _ => (power_pos t i).le)
    apply sum_le_sum_of_subset_of_nonneg (range_mono ?_) fun i _ _ => (power_pos t i).le
    change N ≤ d + d*(N/d)
    have h := Nat.mod_add_div N d
    have r := Nat.mod_lt N hd
    omega

/-- In the summable regime both cutoffs exhaust the same positive mass. -/
theorem cutoff_ratio_summable {t : ℝ} (ht : t < -1) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => mass t N / mass t (N/d)) atTop (𝓝 1) := by
  have hs := (summable_power_iff t).mpr ht
  have h : Tendsto (mass t) atTop (𝓝 (∑' n, power t n)) := hs.hasSum.tendsto_sum_nat
  have pos := (power_pos t 0).trans_le (hs.le_tsum 0 fun i _ => (power_pos t i).le)
  simpa only [Pi.div_def,Function.comp_def,div_self pos.ne'] using
    h.div (h.comp (Nat.tendsto_div_const_atTop hd.ne')) pos.ne'

#print axioms cutoff_ratio
#print axioms cutoff_ratio_summable
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
