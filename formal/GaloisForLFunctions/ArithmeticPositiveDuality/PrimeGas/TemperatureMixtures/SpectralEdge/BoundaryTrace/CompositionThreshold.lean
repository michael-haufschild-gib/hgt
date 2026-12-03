import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.BornThreshold
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.RepeatedState

/-! # The critical line from two sums over powers of a single input -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
open Filter Topology

private theorem mass_power (μ : Law) (s : ℂ) (n : ℕ+) (t : ℝ) :
    (outputMass μ s n)^t = (gain μ s n)^((2:ℝ)*t) := by
  rw [outputMass_eq,← Real.rpow_two,← Real.rpow_mul (gain_nonnegative μ s n)]

/-- Inside the bounded half-plane every positive power of the outgoing mass is summable
along repetitions of each excited input, for every temperature law. -/
theorem interior_power_sum (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) < 1)
    (p : ℕ+) (hp : 2 ≤ p) {t : ℝ} (ht : 0<t) :
    Summable fun k : ℕ => (outputMass μ s (p^k))^t := by
  let b := edge μ * scale (1/2-s.re)
  have hb : 0 ≤ b := mul_nonneg (edge_mem μ).1 (scale_pos _).le
  have ep : 0 < exponent p := by
    have le := exponent_mono.monotone hp
    rw [exponent_two] at le
    exact zero_lt_one.trans_le le
  have tau : 0 < 2*t := mul_pos (by norm_num) ht
  let c := (b^exponent p)^(2*t)
  have base := Real.rpow_nonneg hb (exponent p)
  have hc : c < 1 := Real.rpow_lt_one base (Real.rpow_lt_one hb h ep) tau
  apply (summable_geometric_of_lt_one (Real.rpow_nonneg base _) hc).of_nonneg_of_le
    (fun k => by rw [mass_power]; exact Real.rpow_nonneg (gain_nonnegative μ s _) _)
  intro k
  have up := gain_upper μ s (p^k)
  change gain μ s (p^k) ≤ b^exponent (p^k) at up
  rw [mass_power]
  apply (Real.rpow_le_rpow (gain_nonnegative _ _ _) up tau.le).trans_eq
  change (b^exponent (p^k))^(2*t) = c^k
  rw [exponent_power,← Real.rpow_mul hb,← Real.rpow_natCast c k]
  dsimp only [c]
  rw [← Real.rpow_mul base,← Real.rpow_mul hb]
  congr 1
  ring

/-- Outside the bounded half-plane the norm on successive powers tends to infinity. -/
theorem exterior_power_sum (μ : Law) (s : ℂ) (h : 1 < edge μ * scale (1/2-s.re))
    (p : ℕ+) (hp : 2 ≤ p) {t : ℝ} (ht : 0<t) :
    ¬ Summable fun k : ℕ => (outputMass μ s (p^k))^t := by
  intro sum
  have grow := (gain_diverges μ s h).comp (powers_atTop p hp)
  obtain ⟨k,hg,hl⟩ := ((grow.eventually (eventually_ge_atTop (1:ℝ))).and
    (sum.tendsto_atTop_zero.eventually_lt_const (zero_lt_one : (0:ℝ)<1))).exists
  rw [mass_power] at hl
  exact hl.not_ge (Real.one_le_rpow hg (mul_nonneg (by norm_num) ht.le))

/-- If two positive orders disagree about summability, the measurement is on the boundedness
boundary, regardless of the distribution of temperatures. -/
theorem different_orders_force_boundary (μ : Law) (s : ℂ) (p : ℕ+) (hp : 2 ≤ p)
    {u v : ℝ} (hu : 0<u) (hv : 0<v)
    (finite : Summable fun k : ℕ => (outputMass μ s (p^k))^u)
    (infinite : ¬Summable fun k : ℕ => (outputMass μ s (p^k))^v) :
    edge μ * scale (1/2-s.re)=1 := by
  apply le_antisymm
  · exact le_of_not_gt (fun h => exterior_power_sum μ s h p hp hu finite)
  · exact le_of_not_gt (fun h => infinite (interior_power_sum μ s h p hp hv))

theorem power_sum_phase (s : ℂ) (p : ℕ+) (hp : 2 ≤ p) {t : ℝ} (ht : 0<t) :
    (Summable fun k : ℕ => (outputMass uniformGas s (p^k))^t) ↔
      1/2 < s.re ∨ (s.re=1/2 ∧ 1/2<t) := by
  rcases lt_trichotomy s.re (1/2) with left | eqn | right
  · have h : 1 < edge uniformGas * scale (1/2-s.re) := by
      rw [uniform_edge,one_mul,scale,Real.one_lt_exp_iff]
      exact mul_pos (sub_pos.mpr left) log_two_pos
    exact iff_of_false (exterior_power_sum _ _ h _ hp ht)
      (fun claim => claim.elim (fun x => left.asymm x) (fun x => left.ne x.1))
  · rw [born_threshold s eqn p hp,eqn]
    simp
  · have h : edge uniformGas * scale (1/2-s.re) < 1 := by
      rw [uniform_edge,one_mul,scale,Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr right) log_two_pos
    exact iff_of_true (interior_power_sum _ _ h _ hp ht) (Or.inl right)

/-- On the zeta gas equipped with uniform attenuation readout, summable squared outgoing norms
and nonsummable outgoing norms characterize the critical line using any fixed excited input. -/
theorem two_sums_iff (s : ℂ) (p : ℕ+) (hp : 2 ≤ p) :
    ((Summable fun k : ℕ => outputMass uniformGas s (p^k)) ∧
      ¬ Summable (fun k : ℕ => Real.sqrt (outputMass uniformGas s (p^k)))) ↔ s.re=1/2 := by
  have one := power_sum_phase s p hp (t := 1) zero_lt_one
  have half := power_sum_phase s p hp (t := 1/2) (by norm_num)
  simp only [Real.rpow_one] at one
  simp only [← Real.sqrt_eq_rpow] at half
  rw [one,half]
  constructor
  · rintro ⟨high,low⟩
    exact high.elim (fun x => (low (Or.inl x)).elim) And.left
  · intro line
    rw [line]
    norm_num

/-- One attenuated prime-two readout detects isometry of the unattenuated split on the full gas. -/
theorem prime_two_detects_isometry (s : ℂ) :
    ((Summable fun k : ℕ => outputMass uniformGas s (2^k)) ∧
      ¬ Summable (fun k : ℕ => Real.sqrt (outputMass uniformGas s (2^k)))) ↔
      ∃ V : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, V f x=split s f x :=
  (two_sums_iff s 2 le_rfl).trans (split_isometric_iff s).symm

#print axioms power_sum_phase
#print axioms different_orders_force_boundary
#print axioms two_sums_iff
#print axioms prime_two_detects_isometry
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
