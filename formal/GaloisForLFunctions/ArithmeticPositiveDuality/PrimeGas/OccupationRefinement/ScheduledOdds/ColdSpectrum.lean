import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights
import GaloisForLFunctions.RHTower.GeneralizedDirichletSeriesInjectivity

/-! # Recovering each integer-state population along a cold sequence of Gibbs traces -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open NormalizedTrace Filter
open scoped Topology

private abbrev label := Equiv.pnatEquivNat.symm

private def freq (n : ℕ) := 1 + energy (label n)

private theorem freq_strict : StrictMono freq := by
  intro i j hij
  change 1 + Real.log ((i+1 : ℕ) : ℝ) < 1 + Real.log ((j+1 : ℕ) : ℝ)
  have positive : (0 : ℝ) < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have order : ((i+1 : ℕ) : ℝ) < ((j+1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.succ_lt_succ hij)
  exact add_lt_add_right (Real.log_lt_log positive order) 1

/-- Translating the inverse temperature and shifting every frequency by one only
multiplies the difference of the two thermal traces by a scalar. -/
private theorem shifted_term (r s : ℝ) (n : ℕ+) (u v : ℝ) :
    (boltzmann r n * u - boltzmann r n * v) * Real.exp (-(1 + energy n)*(s-r)) =
      Real.exp (-(s-r)) * (boltzmann s n * u - boltzmann s n * v) := by
  have split : -(1 + energy n)*(s-r) = -(s-r) + (-(s-r)*energy n) := by ring
  have weight : boltzmann s n = boltzmann r n * boltzmann (s-r) n := by
    rw [← boltzmann_add, show r + (s-r) = s by ring]
  rw [split, Real.exp_add, weight]
  change _ = Real.exp (-(s-r)) * ((boltzmann r n * Real.exp (-(s-r)*energy n))*u -
    (boltzmann r n * Real.exp (-(s-r)*energy n))*v)
  ring

private def damped (f g : ℕ+ → ℝ) (r : ℝ) (k : ℕ) : ℂ :=
  ((boltzmann r (label k) * f (label k) - boltzmann r (label k) * g (label k) : ℝ) : ℂ)

private theorem summable_damped {f g : ℕ+ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    {r : ℝ} (sf : Summable fun n => boltzmann r n * f n) (sg : Summable fun n => boltzmann r n * g n) :
    Summable fun k => ‖damped f g r k‖ := by
  have major := (label.summable_iff).mpr (sf.add sg)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ major
  intro k
  let n := label k
  have left := mul_nonneg (boltzmann_pos r n).le (hf n)
  have right := mul_nonneg (boltzmann_pos r n).le (hg n)
  change ‖((boltzmann r n * f n - boltzmann r n * g n : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  change -(boltzmann r n*f n + boltzmann r n*g n) ≤ _ ∧ _ ≤ boltzmann r n*f n + boltzmann r n*g n
  constructor <;> linarith only [left,right]

private theorem series_difference (f g : ℕ+ → ℝ) (r s : ℝ)
    (sf : Summable fun n => boltzmann s n * f n) (sg : Summable fun n => boltzmann s n * g n) :
    GaloisForLFunctions.RHTower.generalizedDirichletSeries freq (damped f g r) ((s-r : ℝ) : ℂ) =
      (Real.exp (-(s-r)) : ℂ) * (((∑' n, boltzmann s n*f n) - ∑' n, boltzmann s n*g n : ℝ) : ℂ) := by
  let d (n : ℕ+) := boltzmann s n*f n - boltzmann s n*g n
  have term (k : ℕ) : damped f g r k * Complex.exp (-(freq k : ℂ) * ((s-r : ℝ) : ℂ)) =
      ((Real.exp (-(s-r)) * d (label k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    unfold damped
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (shifted_term r s _ _ _)
  calc
    _ = ∑' k : ℕ, ((Real.exp (-(s-r)) * d (label k) : ℝ) : ℂ) := tsum_congr term
    _ = ∑' n : ℕ+, ((Real.exp (-(s-r)) * d n : ℝ) : ℂ) :=
      label.tsum_eq (fun n : ℕ+ => ((Real.exp (-(s-r)) * d n : ℝ) : ℂ))
    _ = _ := by rw [← Complex.ofReal_tsum, tsum_mul_left, show (∑' n, d n) = _ from sf.tsum_sub sg, Complex.ofReal_mul]

private theorem rescale (E r s d : ℝ) :
    Real.exp ((1+E)*(s-r)) * (Real.exp (-(s-r)) * d) / Real.exp (-r*E) = d / Real.exp (-s*E) := by
  have factor : Real.exp ((1+E)*(s-r)) * Real.exp (-(s-r)) * Real.exp (-s*E) = Real.exp (-r*E) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  apply (div_eq_div_iff (Real.exp_ne_zero _) (Real.exp_ne_zero _)).mpr
  calc
    _ = (Real.exp ((1+E)*(s-r)) * Real.exp (-(s-r)) * Real.exp (-s*E)) * d := by ring
    _ = _ := by rw [factor,mul_comm]

/-- Once all smaller integer states agree, dividing the measured trace difference by
the Boltzmann weight of state k+1 recovers exactly its population difference in the cold limit. -/
theorem first_population_limit {f g : ℕ+ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (β : ℕ → ℝ) (cold : Tendsto β atTop atTop)
    (sf : ∀ j, Summable (fun n => boltzmann (β j) n * f n))
    (sg : ∀ j, Summable (fun n => boltzmann (β j) n * g n))
    (k : ℕ) (earlier : ∀ i < k, f i.succPNat = g i.succPNat) :
    Tendsto (fun j => ((∑' n, boltzmann (β j) n * f n) - ∑' n, boltzmann (β j) n * g n) /
      boltzmann (β j) k.succPNat) atTop (𝓝 (f k.succPNat - g k.succPNat)) := by
  let r := β 0
  let m := k.succPNat
  have low : Tendsto (fun j => β j - r) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-r) cold
  have hz (i : ℕ) (hi : i < k) : damped f g r i = 0 := by
    change ((boltzmann r i.succPNat * f i.succPNat - boltzmann r i.succPNat * g i.succPNat : ℝ) : ℂ) = 0
    rw [earlier i hi, sub_self, Complex.ofReal_zero]
  have base : (1 : ℝ) ≤ ((label 0).val : ℝ) := by exact_mod_cast (label 0).property
  have pos : 0 < freq 0 := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg base)
  have limit := (GaloisForLFunctions.RHTower.generalizedDirichletSeries_tendsto_scaled freq_strict pos
    (summable_damped hf hg (sf 0) (sg 0)) hz).comp low
  have result := ((Complex.continuous_re.tendsto _).comp limit).div_const (boltzmann r m)
  convert result using 1
  · funext j
    change _ = ((Real.exp (freq k * (β j-r)) : ℂ) *
      GaloisForLFunctions.RHTower.generalizedDirichletSeries freq (damped f g r) ((β j-r : ℝ) : ℂ)).re / _
    rw [series_difference _ _ _ _ (sf j) (sg j), ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact (rescale (energy m) r (β j) _).symm
  · congr 1
    change f m - g m = (boltzmann r m * f m - boltzmann r m * g m) / boltzmann r m
    rw [← mul_sub, mul_div_cancel_left₀ _ (boltzmann_pos r m).ne']

/-- Equality of nonnegative Gibbs traces along any cold sequence determines every
population. Summability is only required at the measured inverse temperatures. -/
theorem recover_populations {f g : ℕ+ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (β : ℕ → ℝ) (cold : Tendsto β atTop atTop)
    (sf : ∀ j, Summable (fun n => boltzmann (β j) n * f n))
    (sg : ∀ j, Summable (fun n => boltzmann (β j) n * g n))
    (same : ∀ j, (∑' n, boltzmann (β j) n * f n) = ∑' n, boltzmann (β j) n * g n) :
    f = g := by
  have recover (k : ℕ) : f k.succPNat = g k.succPNat := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have limit := first_population_limit hf hg β cold sf sg k ih
      have zero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (f k.succPNat - g k.succPNat)) := by
        simpa only [same, sub_self, zero_div] using limit
      exact sub_eq_zero.mp (tendsto_nhds_unique zero tendsto_const_nhds)
  funext n
  have h : f (label (Equiv.pnatEquivNat n)) = g (label (Equiv.pnatEquivNat n)) := recover _
  simpa only [label, Equiv.symm_apply_apply] using h

#print axioms first_population_limit
#print axioms recover_populations

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
