import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.SparseResonanceExceptionLawAndBilinearSignBarrier
import GaloisForLFunctions.RHTower.Sieve.SmoothRough
import GaloisForLFunctions.RHTower.Sieve.PerronFiniteSum
import GaloisForLFunctions.RHTower.Sieve.MatomakiTeravainenDualPerron
import GaloisForLFunctions.RHTower.Sieve.JutilaLocalLargeValues
import GaloisForLFunctions.RHTower.Sieve.TypeIIShortEnergyPower

/-!
# Smooth–Rough Head Factorization, Exact Rough-Sheet Opposition of `jetClearedDyadicTypeIIMode`, and Sub-`X^{2α}` Bilinear Perron–Montgomery Large-Values Dispersion

This module advances the arithmetic sign-opposition and frequency-dispersion analysis of
`SparseResonanceExceptionLawAndBilinearSignBarrier` in three unconditional steps:

1. **Unique smooth–rough factorization, smooth-head reduction of `jetClearedDualFactor`, and exact
   Buchstab rough-sheet opposition identity
   (`smoothPart_mul_roughPart_and_unique`,
   `jetClearedDualFactor_eq_neg_zeta_mul_smoothPart`,
   `jetClearedDyadicTypeIIMode_eq_rough_sub_smoothHeadedSheets`)**:
   - Every `n ≥ 1` factors uniquely into `_root_.RHTower.Sieve.smoothPart W n` (`W`-smooth) and
     `_root_.RHTower.Sieve.roughPart W n` (`W`-rough).
   - At `W = 32 V`, **every** integer `b > V` satisfies
     `jetClearedDualFactor V b = -((ζ * μ̂_V)(smoothPart (32 V) b))`, vanishing identically
     whenever `2 ≤ smoothPart (32 V) b ≤ V` and decomposing `jetClearedDyadicTypeIIMode U V s X`
     into the exact opposition between `-pureRoughCompositeMode U (32 V) s X` (`m = 1, r > 1`) and
     the trans-horizon `32 V`-smooth-headed rough prime packets (`m > V`).

2. **Bilinear Perron–Montgomery–Cauchy–Schwarz separated sum and large-values cardinality bounds
   (`sum_norm_jetClearedDyadicTypeIIMode_finset_le_bilinear`,
   `card_largeValues_jetClearedDyadicTypeIIMode_le_bilinear`)**:
   - Partitioning `(a, b)` into dyadic cells `(2^j, 2^k)` via `(Nat.log 2 a, Nat.log 2 b)`,
     decoupling `X ≤ a b < 2 X` on each active cell by finite-sum truncated Perron
     (`norm_sum_lt_sub_perron_integral_le` at half-integers `X - 1 / 2` and `2 X - 1 / 2`,
     abscissa `1 / log(4 X)`, height `4 X²`), and applying translation-invariant discrete
     Montgomery–Vaughan (`sum_normSq_dirPoly_finset_le`) with Cauchy–Schwarz across `S` at each
     Perron ordinate `η` bounds any `1`-separated large-values set `S ⊆ [-T, T]` (`T ≥ 1`) by
     `|S| ≤ (2 C_bilin / K) (log(4 X))⁸ (T X^{α - 1/2} + √(T / U) X^α + √(T / V) X^α + X^α)`.

3. **Sub-`X^{2α}` sparse-resonance phase diagram for pure Type-II and full `D_Λ - S_dyad`
   (`tendsto_zero_largeValues_typeII_bilinear`,
   `tendsto_zero_largeValues_fullMode_sub_two_alpha`)**:
   - Along fixed `(u, v)` in the critical-line triangle `u + v < 1 / 2`, pure Type-II `1`-separated
     large-values sets `S_X ⊆ [-X^θ, X^θ]` satisfy `|S_X| / X^θ → 0` across **all**
     `max α (2α - min u v) < θ ≤ 1` (reaching `α → 1 / 2` inside fixed sublinear bandwidth
     `3 / 4 < θ ≤ 1`) and `|S_X| / X^{2α} → 0` across `θ < min (1 / 2 + α) (min u v + 2α)`.
   - Combining coupled-order Euler–Maclaurin + Kuzmin–Landau Type-I decoupling with optimized
     symmetric Vaughan cutoffs `u = v` proves **100% `ζ`-free** (without `riemannZeta`,
     `zeroReSup`, or PNT) that `|S_X| / X^θ → 0` for `D_Λ - S_dyad` across **every**
     `0 < α < 1 / 2` and **every** `max α (4α - 1) < θ ≤ 1`, strictly below `2α` throughout
     `0 < α < 1 / 2` (halving `2α` to `α` across `0 < α ≤ 1 / 3`).
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Unique Smooth–Rough Factorization, Smooth-Head Reduction, and Rough-Sheet Opposition -/

/-- `m` is `W`-smooth if every prime factor of `m` is at most `W`. -/
def IsSmooth (W m : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ W

/-- `r` is `W`-rough if every prime factor of `r` strictly exceeds `W`. -/
def IsRough (W r : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ r → W < p

noncomputable instance instDecidablePredIsSmooth (W : ℕ) : DecidablePred (IsSmooth W) :=
  Classical.decPred _

noncomputable instance instDecidablePredIsRough (W : ℕ) : DecidablePred (IsRough W) :=
  Classical.decPred _

private lemma coprime_of_isSmooth_of_isRough {W m r : ℕ}
    (hs : IsSmooth W m) (hr : IsRough W r) : Nat.Coprime m r :=
  Nat.coprime_of_dvd fun p hp hpm hpr =>
    Nat.lt_irrefl W (lt_of_lt_of_le (hr p hp hpr) (hs p hp hpm))

/-- **Unique `W`-smooth / `W`-rough factorization of positive integers:**
every `n ≥ 1` factors as `smoothPart W n * roughPart W n = n` with coprime `W`-smooth and
`W`-rough factors `≥ 1`, and any such factorization `m * r` (`m, r ≥ 1`) recovers
`smoothPart W (m * r) = m` and `roughPart W (m * r) = r`. -/
theorem smoothPart_mul_roughPart_and_unique (W : ℕ) :
    (∀ {n : ℕ}, 1 ≤ n →
      1 ≤ _root_.RHTower.Sieve.smoothPart W n ∧
      1 ≤ _root_.RHTower.Sieve.roughPart W n ∧
      IsSmooth W (_root_.RHTower.Sieve.smoothPart W n) ∧
      IsRough W (_root_.RHTower.Sieve.roughPart W n) ∧
      Nat.Coprime (_root_.RHTower.Sieve.smoothPart W n) (_root_.RHTower.Sieve.roughPart W n) ∧
      _root_.RHTower.Sieve.smoothPart W n * _root_.RHTower.Sieve.roughPart W n = n) ∧
    (∀ {m r : ℕ}, 1 ≤ m → 1 ≤ r → IsSmooth W m → IsRough W r →
      _root_.RHTower.Sieve.smoothPart W (m * r) = m ∧
      _root_.RHTower.Sieve.roughPart W (m * r) = r) := by
  have hfact : ∀ {n : ℕ}, 1 ≤ n →
      1 ≤ _root_.RHTower.Sieve.smoothPart W n ∧
      1 ≤ _root_.RHTower.Sieve.roughPart W n ∧
      IsSmooth W (_root_.RHTower.Sieve.smoothPart W n) ∧
      IsRough W (_root_.RHTower.Sieve.roughPart W n) ∧
      Nat.Coprime (_root_.RHTower.Sieve.smoothPart W n) (_root_.RHTower.Sieve.roughPart W n) ∧
      _root_.RHTower.Sieve.smoothPart W n * _root_.RHTower.Sieve.roughPart W n = n := by
    intro n hn1
    have hn0 : n ≠ 0 := Nat.ne_zero_of_lt hn1
    have hs1 : 1 ≤ _root_.RHTower.Sieve.smoothPart W n := _root_.RHTower.Sieve.smoothPart_pos W n
    have hr1 : 1 ≤ _root_.RHTower.Sieve.roughPart W n := _root_.RHTower.Sieve.roughPart_pos W n
    have hsm : IsSmooth W (_root_.RHTower.Sieve.smoothPart W n) := by
      intro p hp hpd
      have hmem : p ∈ (_root_.RHTower.Sieve.smoothPart W n).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.ne_zero_of_lt hs1⟩
      rw [_root_.RHTower.Sieve.primeFactors_smoothPart hn0 W] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hrg : IsRough W (_root_.RHTower.Sieve.roughPart W n) := by
      intro p hp hpd
      have hmem : p ∈ (_root_.RHTower.Sieve.roughPart W n).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.ne_zero_of_lt hr1⟩
      rw [_root_.RHTower.Sieve.primeFactors_roughPart hn0 W] at hmem
      exact Nat.lt_of_not_ge (Finset.mem_filter.mp hmem).2
    exact ⟨hs1, hr1, hsm, hrg, coprime_of_isSmooth_of_isRough hsm hrg,
      _root_.RHTower.Sieve.smoothPart_mul_roughPart hn0 W⟩
  refine ⟨hfact, fun {m r} hm1 hr1 hsm hrg => ?_⟩
  obtain ⟨_, _, hs_mr, hr_mr, _, hprod_mr⟩ := hfact (Nat.mul_pos hm1 hr1)
  set s := _root_.RHTower.Sieve.smoothPart W (m * r)
  set t := _root_.RHTower.Sieve.roughPart W (m * r)
  have h_ms : m ∣ s := by
    have hdvd : m ∣ s * t := by rw [hprod_mr]; exact dvd_mul_right m r
    exact (coprime_of_isSmooth_of_isRough hsm hr_mr).dvd_of_dvd_mul_right hdvd
  have h_sm : s ∣ m := by
    have hdvd : s ∣ m * r := by rw [← hprod_mr]; exact dvd_mul_right s t
    exact (coprime_of_isSmooth_of_isRough hs_mr hrg).dvd_of_dvd_mul_right hdvd
  have hsm_eq : s = m := Nat.dvd_antisymm h_sm h_ms
  have htr_eq : t = r := by
    apply Nat.eq_of_mul_eq_mul_left hm1
    calc m * t = s * t := by rw [hsm_eq]
      _ = m * r := hprod_mr
  exact ⟨hsm_eq, htr_eq⟩

/-- **Smooth-head reduction and sub-horizon smooth-head extinction of `jetClearedDualFactor V`:**
for every `V ≥ 1` and every `b > V`, `jetClearedDualFactor V b` depends solely on the `32 V`-smooth
part of `b` via `-(ζ * μ̂_V)(smoothPart (32 V) b)`, and vanishes whenever
`2 ≤ smoothPart (32 V) b ≤ V`. -/
theorem jetClearedDualFactor_eq_neg_zeta_mul_smoothPart
    {V b : ℕ} (hV : 1 ≤ V) (hb : V < b) :
    jetClearedDualFactor V b =
      -(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V)
          (_root_.RHTower.Sieve.smoothPart (32 * V) b)) ∧
    (2 ≤ _root_.RHTower.Sieve.smoothPart (32 * V) b →
      _root_.RHTower.Sieve.smoothPart (32 * V) b ≤ V →
      jetClearedDualFactor V b = 0) := by
  have hb1 : 1 ≤ b := by omega
  obtain ⟨hs1, hr1, _, hrg, _, hprod⟩ := (smoothPart_mul_roughPart_and_unique (32 * V)).1 hb1
  have hgt1 : 1 < _root_.RHTower.Sieve.smoothPart (32 * V) b *
      _root_.RHTower.Sieve.roughPart (32 * V) b := by rw [hprod]; omega
  have hid := (jetClearedDualFactor_mul_rough_eq hV hs1 hr1 hrg).2 hgt1
  rw [hprod] at hid
  refine ⟨hid, fun hm2 hmV => ?_⟩
  have h0 := (jetClearedDualFactor_sign_opposition_trichotomy hV hr1 hrg).2.1 hm2 hmV
  rwa [hprod] at h0

/-- Rough-multiples prime packet at fixed smooth head `m`:
`∑_{U < a < 2 X, 1 ≤ r < 2 X, IsRough W r, X ≤ a m r < 2 X} Λ(a) (a m r)^{-s}`. -/
def roughPrimeDyadicMode (U W : ℕ) (s : ℂ) (X m : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Ioo U (2 * X)) ×ˢ ((Finset.Ico 1 (2 * X)).filter (IsRough W))).filter
      (fun p => X ≤ p.1 * m * p.2 ∧ p.1 * m * p.2 < 2 * X),
    ((ArithmeticFunction.vonMangoldt p.1 : ℝ) : ℂ) * ((p.1 * m * p.2 : ℕ) : ℂ) ^ (-s)

/-- Pure `W`-rough composite sheet (`m = 1, r > 1`):
`∑_{U < a < 2 X, 1 < r < 2 X, IsRough W r, X ≤ a r < 2 X} Λ(a) (a r)^{-s}`. -/
def pureRoughCompositeMode (U W : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Ioo U (2 * X)) ×ˢ ((Finset.Ioo 1 (2 * X)).filter (IsRough W))).filter
      (fun p => X ≤ p.1 * p.2 ∧ p.1 * p.2 < 2 * X),
    ((ArithmeticFunction.vonMangoldt p.1 : ℝ) : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)

private lemma jetClearedDyadicTypeIIMode_eq_sum_pairs
    (U : ℕ) {V X : ℕ} (hV : 1 ≤ V) (hX1 : 1 ≤ X) (s : ℂ) :
    jetClearedDyadicTypeIIMode U V s X =
      ∑ q ∈ ((Finset.Ioo U (2 * X)) ×ˢ (Finset.Ioo V (2 * X))).filter
          (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X),
        ((ArithmeticFunction.vonMangoldt q.1 * jetClearedDualFactor V q.2 : ℝ) : ℂ) *
          ((q.1 * q.2 : ℕ) : ℂ) ^ (-s) := by
  obtain ⟨_, _, hprops⟩ := jetClearedDualFactor_properties
  have hτ_zero : ∀ b : ℕ, b ≤ V → jetClearedDualFactor V b = 0 := by
    intro b hbV
    rcases eq_or_ne b 0 with rfl | hb0
    · exact (jetClearedDualFactor V).map_zero
    · exact (hprops hV).2.1 (Nat.pos_of_ne_zero hb0) hbV
  unfold jetClearedDyadicTypeIIMode
  have hlhs :
      (∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.vonMangoldt -
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
              jetClearedDualFactor V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ w ∈ ((Finset.Ico X (2 * X)).sigma fun n => n.divisorsAntidiagonal).filter
            (fun w => U < w.2.1 ∧ V < w.2.2),
          ((ArithmeticFunction.vonMangoldt w.2.1 * jetClearedDualFactor V w.2.2 : ℝ) : ℂ) *
            (w.1 : ℂ) ^ (-s) := by
    simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    rw [(Finset.sum_sigma (Finset.Ico X (2 * X)) (fun n => n.divisorsAntidiagonal)
      (fun w =>
        ((((ArithmeticFunction.vonMangoldt -
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) w.2.1) *
            jetClearedDualFactor V w.2.2 : ℝ) : ℂ) * (w.1 : ℂ) ^ (-s))).symm]
    trans (∑ w ∈ ((Finset.Ico X (2 * X)).sigma fun n => n.divisorsAntidiagonal).filter
        (fun w => U < w.2.1 ∧ V < w.2.2),
      ((((ArithmeticFunction.vonMangoldt -
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) w.2.1) *
          jetClearedDualFactor V w.2.2 : ℝ) : ℂ) * (w.1 : ℂ) ^ (-s))
    · symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hor : ¬(U < w.2.1 ∧ V < w.2.2) := fun hc => hnot ⟨hw, hc⟩
      rw [af_sub_apply, _root_.RHTower.Sieve.truncAF_apply]
      by_cases h1 : w.2.1 ≤ U
      · rw [if_pos h1, sub_self, zero_mul, Complex.ofReal_zero, zero_mul]
      · have h2 : w.2.2 ≤ V := by omega
        rw [hτ_zero w.2.2 h2, mul_zero, Complex.ofReal_zero, zero_mul]
    · refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨_, hU_lt, _⟩ := Finset.mem_filter.mp hw
      rw [af_sub_apply, _root_.RHTower.Sieve.truncAF_apply,
        if_neg (not_le.mpr hU_lt), sub_zero]
  rw [hlhs]
  refine Finset.sum_nbij' (fun w => w.2) (fun q => ⟨q.1 * q.2, q⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨a, b⟩⟩ hw
    obtain ⟨hsig, haU, hbV⟩ := Finset.mem_filter.mp hw
    obtain ⟨hn_ico, hanti⟩ := Finset.mem_sigma.mp hsig
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn_ico
    dsimp only at haU hbV hn_lo hn_hi hanti ⊢
    have hprod : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hanti).1
    have hn0 : n ≠ 0 := by omega
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hprod.symm ▸ hn0))
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hprod.symm ▸ hn0))
    have ha_hi : a < 2 * X :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb1) (by rw [hprod]; exact hn_hi)
    have hb_hi : b < 2 * X :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha1) (by rw [hprod]; exact hn_hi)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨haU, ha_hi⟩, Finset.mem_Ioo.mpr ⟨hbV, hb_hi⟩⟩,
        by rw [hprod]; exact ⟨hn_lo, hn_hi⟩⟩
  · rintro ⟨a, b⟩ hq
    obtain ⟨hprod_mem, hab_lo, hab_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha_ioo, hb_ioo⟩ := Finset.mem_product.mp hprod_mem
    dsimp only at hab_lo hab_hi ⊢
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hab_lo, hab_hi⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_zero_of_lt (le_trans hX1 hab_lo)⟩⟩,
        (Finset.mem_Ioo.mp ha_ioo).1, (Finset.mem_Ioo.mp hb_ioo).1⟩
  · rintro ⟨n, ⟨a, b⟩⟩ hw
    have hprod : a * b = n :=
      (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hw).1).2).1
    dsimp only at hprod ⊢; subst hprod; rfl
  · rintro ⟨_, _⟩ _; rfl
  · rintro ⟨n, ⟨a, b⟩⟩ hw
    have hprod : a * b = n :=
      (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hw).1).2).1
    dsimp only at hprod ⊢; subst hprod; rfl

/-- **Exact Buchstab rough-sheet opposition decomposition of `jetClearedDyadicTypeIIMode`:**
for every `V ≥ 1`, `X ≥ 1`, `U : ℕ`, and `s : ℂ`, `jetClearedDyadicTypeIIMode U V s X` splits
identically into `-pureRoughCompositeMode U (32 V) s X` (`m = 1, r > 1`) minus the `32 V`-smooth-headed
trans-horizon sheets `m ∈ (V, 2 X)` weighted by `(ζ * μ̂_V)(m)`. -/
theorem jetClearedDyadicTypeIIMode_eq_rough_sub_smoothHeadedSheets
    (U : ℕ) {V X : ℕ} (hV : 1 ≤ V) (hX1 : 1 ≤ X) (s : ℂ) :
    jetClearedDyadicTypeIIMode U V s X =
      -pureRoughCompositeMode U (32 * V) s X -
        ∑ m ∈ (Finset.Ioo V (2 * X)).filter (IsSmooth (32 * V)),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) m : ℝ) : ℂ) *
            roughPrimeDyadicMode U (32 * V) s X m := by
  rw [jetClearedDyadicTypeIIMode_eq_sum_pairs U hV hX1 s]
  set W : ℕ := 32 * V
  set P_all := ((Finset.Ioo U (2 * X)) ×ˢ (Finset.Ioo V (2 * X))).filter
    (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X)
  let term (q : ℕ × ℕ) : ℂ :=
    ((ArithmeticFunction.vonMangoldt q.1 * jetClearedDualFactor V q.2 : ℝ) : ℂ) *
      ((q.1 * q.2 : ℕ) : ℂ) ^ (-s)
  -- Drop `2 ≤ smoothPart W b ≤ V` where `jetClearedDualFactor V b = 0`.
  have hsplit_head :
      (∑ q ∈ P_all, term q) =
        (∑ q ∈ P_all.filter (fun q => _root_.RHTower.Sieve.smoothPart W q.2 = 1), term q) +
        (∑ q ∈ P_all.filter (fun q => V < _root_.RHTower.Sieve.smoothPart W q.2), term q) := by
    have hdisj : Disjoint
        (P_all.filter (fun q => _root_.RHTower.Sieve.smoothPart W q.2 = 1))
        (P_all.filter (fun q => V < _root_.RHTower.Sieve.smoothPart W q.2)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have heq1 := (Finset.mem_filter.mp h1).2
      have hgtV := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun q hq hnot => ?_
    have hnot1 : _root_.RHTower.Sieve.smoothPart W q.2 ≠ 1 := fun h1 =>
      hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, h1⟩)))
    have hnot2 : ¬(V < _root_.RHTower.Sieve.smoothPart W q.2) := fun h2 =>
      hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, h2⟩)))
    have hb_gtV : V < q.2 := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).1
    have hs_pos : 1 ≤ _root_.RHTower.Sieve.smoothPart W q.2 :=
      _root_.RHTower.Sieve.smoothPart_pos W q.2
    have hm2 : 2 ≤ _root_.RHTower.Sieve.smoothPart W q.2 := by omega
    have hmV : _root_.RHTower.Sieve.smoothPart W q.2 ≤ V := not_lt.mp hnot2
    have h0 := (jetClearedDualFactor_eq_neg_zeta_mul_smoothPart hV hb_gtV).2 hm2 hmV
    dsimp only [term, W] at h0 ⊢
    rw [h0, mul_zero, Complex.ofReal_zero, zero_mul]
  change (∑ q ∈ P_all, term q) = _
  rw [hsplit_head]
  -- Evaluate the `smoothPart W q.2 = 1` sheet (`= -pureRoughCompositeMode U W s X`).
  have hsheet1 :
      (∑ q ∈ P_all.filter (fun q => _root_.RHTower.Sieve.smoothPart W q.2 = 1), term q) =
        -pureRoughCompositeMode U W s X := by
    unfold pureRoughCompositeMode
    rw [← Finset.sum_neg_distrib]
    have hset1 :
        P_all.filter (fun q => _root_.RHTower.Sieve.smoothPart W q.2 = 1) =
          ((Finset.Ioo U (2 * X)) ×ˢ ((Finset.Ioo 1 (2 * X)).filter (IsRough W))).filter
            (fun p => X ≤ p.1 * p.2 ∧ p.1 * p.2 < 2 * X) := by
      ext ⟨a, b⟩
      simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨⟨ha, hb_lo, hb_hi⟩, hprod_bd⟩, hs1⟩
        have hb1 : 1 ≤ b := by omega
        obtain ⟨_, _, _, hrg, _, hmul⟩ := (smoothPart_mul_roughPart_and_unique W).1 hb1
        rw [hs1, one_mul] at hmul
        rw [hmul] at hrg
        exact ⟨⟨ha, ⟨by omega, hb_hi⟩, hrg⟩, hprod_bd⟩
      · rintro ⟨⟨ha, ⟨hb_gt1, hb_hi⟩, hrg⟩, hprod_bd⟩
        obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
        have hp_gt : W < p := hrg p hp hpb
        have hp_le : p ≤ b := Nat.le_of_dvd (by omega) hpb
        have hb_gtV : V < b := by dsimp only [W] at hp_gt; omega
        have hs1 : _root_.RHTower.Sieve.smoothPart W b = 1 := by
          have h := (smoothPart_mul_roughPart_and_unique W).2 (m := 1) (r := b)
            le_rfl (by omega) (fun q hq hq1 => absurd (Nat.dvd_one.mp hq1) hq.ne_one) hrg
          rw [one_mul] at h
          exact h.1
        exact ⟨⟨⟨ha, hb_gtV, hb_hi⟩, hprod_bd⟩, hs1⟩
    rw [← hset1]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq_all, hs1⟩ := Finset.mem_filter.mp hq
    have hb_gtV : V < q.2 :=
      (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq_all).1).2).1
    have hb1 : 1 ≤ q.2 := by omega
    obtain ⟨_, _, _, hrg, _, hmul⟩ := (smoothPart_mul_roughPart_and_unique W).1 hb1
    rw [hs1, one_mul] at hmul
    rw [hmul] at hrg
    have hτ_neg1 : jetClearedDualFactor V q.2 = -1 :=
      (jetClearedDualFactor_sign_opposition_trichotomy hV hb1 hrg).1 (by omega)
    dsimp only [term]
    rw [hτ_neg1]
    push_cast; ring
  -- Evaluate the `V < smoothPart W q.2` sheets fiberwise over `m = smoothPart W q.2`.
  have hsheets_gt :
      (∑ q ∈ P_all.filter (fun q => V < _root_.RHTower.Sieve.smoothPart W q.2), term q) =
        -(∑ m ∈ (Finset.Ioo V (2 * X)).filter (IsSmooth W),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) m : ℝ) : ℂ) *
              roughPrimeDyadicMode U W s X m) := by
    set S_gt := P_all.filter (fun q => V < _root_.RHTower.Sieve.smoothPart W q.2)
    set M_set := (Finset.Ioo V (2 * X)).filter (IsSmooth W)
    have hmaps : ∀ q ∈ S_gt, _root_.RHTower.Sieve.smoothPart W q.2 ∈ M_set := by
      intro q hq
      obtain ⟨hq_all, hm_gtV⟩ := Finset.mem_filter.mp hq
      obtain ⟨hb_gtV, hb_hi⟩ := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq_all).1).2
      have hb1 : 1 ≤ q.2 := by omega
      obtain ⟨_, hr1, hsm, _, _, hmul⟩ := (smoothPart_mul_roughPart_and_unique W).1 hb1
      have hm_le_b : _root_.RHTower.Sieve.smoothPart W q.2 ≤ q.2 :=
        calc _root_.RHTower.Sieve.smoothPart W q.2
            ≤ _root_.RHTower.Sieve.smoothPart W q.2 * _root_.RHTower.Sieve.roughPart W q.2 :=
              Nat.le_mul_of_pos_right _ hr1
          _ = q.2 := hmul
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hm_gtV, lt_of_le_of_lt hm_le_b hb_hi⟩, hsm⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm_ioo, hsm_m⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm_gtV, hm_lt2X⟩ := Finset.mem_Ioo.mp hm_ioo
    have hm1 : 1 ≤ m := by omega
    unfold roughPrimeDyadicMode
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun q => (q.1, _root_.RHTower.Sieve.roughPart W q.2))
      (fun p => (p.1, m * p.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq
      obtain ⟨hq_gt, hm_eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq_all, _⟩ := Finset.mem_filter.mp hq_gt
      obtain ⟨hprod_mem, hab_lo, hab_hi⟩ := Finset.mem_filter.mp hq_all
      obtain ⟨ha_ioo, hb_ioo⟩ := Finset.mem_product.mp hprod_mem
      obtain ⟨hb_gtV, hb_hi⟩ := Finset.mem_Ioo.mp hb_ioo
      have hb1 : 1 ≤ b := by omega
      obtain ⟨_, hr1, _, hrg, _, hmul⟩ := (smoothPart_mul_roughPart_and_unique W).1 hb1
      dsimp only at hm_eq
      rw [hm_eq] at hmul
      have hr_le_b : _root_.RHTower.Sieve.roughPart W b ≤ b :=
        calc _root_.RHTower.Sieve.roughPart W b
            ≤ m * _root_.RHTower.Sieve.roughPart W b := Nat.le_mul_of_pos_left _ hm1
          _ = b := hmul
      have hr_lt : _root_.RHTower.Sieve.roughPart W b < 2 * X := lt_of_le_of_lt hr_le_b hb_hi
      have hamr : a * m * _root_.RHTower.Sieve.roughPart W b = a * b := by
        rw [mul_assoc, hmul]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha_ioo, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, hrg⟩⟩,
          by rw [hamr]; exact ⟨hab_lo, hab_hi⟩⟩
    · rintro ⟨a, r⟩ hp
      obtain ⟨hprod_mem, hamr_lo, hamr_hi⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha_ioo, hr_filt⟩ := Finset.mem_product.mp hprod_mem
      obtain ⟨hr_ico, hrg_r⟩ := Finset.mem_filter.mp hr_filt
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr_ico).1
      have ha1 : 1 ≤ a := by have := (Finset.mem_Ioo.mp ha_ioo).1; omega
      have hmr_gtV : V < m * r := lt_of_lt_of_le hm_gtV (Nat.le_mul_of_pos_right m hr1)
      have hmr_lt2X : m * r < 2 * X :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left (m * r) ha1) (by rwa [← mul_assoc])
      have huniq := (smoothPart_mul_roughPart_and_unique W).2 hm1 hr1 hsm_m hrg_r
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha_ioo, Finset.mem_Ioo.mpr ⟨hmr_gtV, hmr_lt2X⟩⟩,
            by rw [← mul_assoc]; exact ⟨hamr_lo, hamr_hi⟩⟩,
          by dsimp only; rw [huniq.1]; exact hm_gtV⟩,
          huniq.1⟩
    · rintro ⟨a, b⟩ hq
      obtain ⟨hq_gt, hm_eq⟩ := Finset.mem_filter.mp hq
      have hb_gtV : V < b :=
        (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq_gt).1).1).2).1
      obtain ⟨_, _, _, _, _, hmul⟩ := (smoothPart_mul_roughPart_and_unique W).1 (by omega : 1 ≤ b)
      dsimp only at hm_eq ⊢
      rw [← hm_eq, hmul]
    · rintro ⟨a, r⟩ hp
      obtain ⟨hprod_mem, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hr_filt⟩ := Finset.mem_product.mp hprod_mem
      obtain ⟨hr_ico, hrg_r⟩ := Finset.mem_filter.mp hr_filt
      have huniq := (smoothPart_mul_roughPart_and_unique W).2 hm1 (Finset.mem_Ico.mp hr_ico).1 hsm_m hrg_r
      dsimp only
      rw [huniq.2]
    · rintro ⟨a, b⟩ hq
      obtain ⟨hq_gt, hm_eq⟩ := Finset.mem_filter.mp hq
      have hb_gtV : V < b :=
        (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq_gt).1).1).2).1
      obtain ⟨_, _, _, _, _, hmul⟩ := (smoothPart_mul_roughPart_and_unique W).1 (by omega : 1 ≤ b)
      have hτ := (jetClearedDualFactor_eq_neg_zeta_mul_smoothPart hV hb_gtV).1
      dsimp only [term] at hm_eq ⊢
      change (((ArithmeticFunction.vonMangoldt a * jetClearedDualFactor V b : ℝ) : ℂ) *
          ((a * b : ℕ) : ℂ) ^ (-s)) = _
      rw [hτ, show _root_.RHTower.Sieve.smoothPart (32 * V) b = m from hm_eq]
      have hamr : a * m * _root_.RHTower.Sieve.roughPart W b = a * b := by
        rw [mul_assoc, ← hm_eq, hmul]
      rw [hamr]
      push_cast; ring
  rw [hsheet1, hsheets_gt, sub_eq_add_neg]

/-! ### Part 2: Bilinear Perron–Montgomery–Cauchy–Schwarz Large-Values Bound on `jetClearedDyadicTypeIIMode` -/

/-- Active dyadic hyperbola cells `(j, k)` with `M = 2^j`, `L = 2^k` covering
`U < a < 2 X`, `V < b < 2 X`, `X ≤ a b < 2 X`. -/
private def activeTypeIICells (U V X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.log 2 (2 * X) + 1)) ×ˢ (Finset.range (Nat.log 2 (2 * X) + 1))).filter
    fun jk => X < 4 * 2 ^ jk.1 * 2 ^ jk.2 ∧ 2 ^ jk.1 * 2 ^ jk.2 < 2 * X ∧
      U < 2 * 2 ^ jk.1 ∧ V < 2 * 2 ^ jk.2

private lemma two_le_log_four_mul {X : ℕ} (hX16 : 16 ≤ X) :
    2 ≤ Real.log (4 * (X : ℝ)) := by
  have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    nlinarith only [he1_pos, he1_lt3, hX16_r]
  have h := Real.log_le_log (Real.exp_pos 2) he2
  rwa [Real.log_exp] at h

private lemma card_activeTypeIICells_le (U V : ℕ) {X : ℕ} (hX16 : 16 ≤ X) :
    ((activeTypeIICells U V X).card : ℝ) ≤ 9 * (Real.log (4 * (X : ℝ))) ^ 2 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul hX16
  set L_X := Nat.log 2 (2 * X)
  have hcard_nat : (activeTypeIICells U V X).card ≤ (L_X + 1) * (L_X + 1) := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_product, Finset.card_range]
  have hpow_le : (2 : ℝ) ^ L_X ≤ 2 * (X : ℝ) := by
    have h1 : 2 ^ L_X ≤ 2 * X := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast h1
  have hLX_le : ((L_X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (4 * (X : ℝ)) := by
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L_X) hpow_le
    rw [Real.log_pow] at hlog_pow
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hL_bound : (L_X : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) := by nlinarith
    push_cast; linarith
  calc ((activeTypeIICells U V X).card : ℝ)
      ≤ (((L_X + 1) * (L_X + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = ((L_X + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    _ ≤ (3 * Real.log (4 * (X : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hLX_le 2
    _ = 9 * (Real.log (4 * (X : ℝ))) ^ 2 := by ring

private lemma sum_card_divisors_Icc_le {N B : ℕ} (hN1 : 1 ≤ N) (hNB : N ≤ B)
    (hlogB : 1 ≤ Real.log (B : ℝ)) :
    (∑ b ∈ Finset.Icc 1 N, ((b.divisors.card : ℕ) : ℝ)) ≤
      4 * (N : ℝ) * (Real.log (B : ℝ)) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun _ => (1 : ℝ)) (fun b => ((b.divisors.card : ℕ) : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hcs
  have hsq_div := _root_.RHTower.Sieve.sum_card_divisors_sq_le N
  have hinv_le : _root_.RHTower.Sieve.invSum N ≤ 2 * Real.log (B : ℝ) := by
    have h1 := _root_.RHTower.Sieve.invSum_le_one_add_log (by omega : 0 < N)
    have h2 : Real.log (N : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hNB)
    linarith
  have hinv_nn := _root_.RHTower.Sieve.invSum_nonneg N
  have hcube : _root_.RHTower.Sieve.invSum N ^ 3 ≤ 16 * (Real.log (B : ℝ)) ^ 4 := by
    calc _root_.RHTower.Sieve.invSum N ^ 3
        ≤ (2 * Real.log (B : ℝ)) ^ 3 := pow_le_pow_left₀ hinv_nn hinv_le 3
      _ = 8 * (Real.log (B : ℝ)) ^ 3 := by ring
      _ ≤ 16 * (Real.log (B : ℝ)) ^ 4 := by
          have : 0 ≤ (Real.log (B : ℝ)) ^ 3 := by positivity
          nlinarith
  have hsq_bound :
      (∑ b ∈ Finset.Icc 1 N, ((b.divisors.card : ℕ) : ℝ)) ^ 2 ≤
        (4 * (N : ℝ) * (Real.log (B : ℝ)) ^ 2) ^ 2 := by
    calc (∑ b ∈ Finset.Icc 1 N, ((b.divisors.card : ℕ) : ℝ)) ^ 2
        ≤ (N : ℝ) * ((N : ℝ) * _root_.RHTower.Sieve.invSum N ^ 3) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsq_div (Nat.cast_nonneg N))
      _ ≤ (N : ℝ) * ((N : ℝ) * (16 * (Real.log (B : ℝ)) ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg N)) (Nat.cast_nonneg N)
      _ = (4 * (N : ℝ) * (Real.log (B : ℝ)) ^ 2) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2

private lemma integral_perronDiffKernel_le {X : ℕ} (hX16 : 16 ≤ X) :
    let x₁ : ℝ := (X : ℝ) - 1 / 2
    let x₂ : ℝ := 2 * (X : ℝ) - 1 / 2
    let c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
    let T_P : ℝ := 4 * (X : ℝ) ^ 2
    (∫ η in (-T_P)..T_P,
        ‖((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
            (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)) /
          ((c_X : ℂ) + (η : ℂ) * Complex.I)‖) ≤
      36 * Real.log (4 * (X : ℝ)) := by
  intro x₁ x₂ c_X T_P
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; linarith
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul hX16
  have hcX_pos : 0 < c_X := by dsimp only [c_X]; positivity
  have hTP_ge1 : 1 ≤ T_P := by dsimp only [T_P]; nlinarith
  let K_fn : ℝ → ℝ := fun η =>
    ‖((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
        (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)) /
      ((c_X : ℂ) + (η : ℂ) * Complex.I)‖
  have hden_ne : ∀ η : ℝ, (c_X : ℂ) + (η : ℂ) * Complex.I ≠ 0 := fun η h => by
    have hre : ((c_X : ℂ) + (η : ℂ) * Complex.I).re = c_X := by simp
    rw [h, Complex.zero_re] at hre
    linarith
  have hK_cont : Continuous K_fn := by
    refine Continuous.norm (Continuous.div ?_ (by fun_prop) hden_ne)
    exact (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx₂_pos.ne'))).sub
      (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx₁_pos.ne')))
  have hnum_le6 : ∀ η : ℝ,
      ‖(x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
        (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)‖ ≤ 6 := by
    intro η
    have hre : ((c_X : ℂ) + (η : ℂ) * Complex.I).re = c_X := by simp
    have h4X_c : (4 * (X : ℝ)) ^ c_X = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith)]
      dsimp only [c_X]
      rw [mul_one_div, div_self (by linarith)]
    have he1_le3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h1 : x₁ ^ c_X ≤ 3 :=
      (Real.rpow_le_rpow (y := 4 * (X : ℝ)) hx₁_pos.le (by dsimp only [x₁]; linarith) hcX_pos.le).trans
        (by rw [h4X_c]; exact he1_le3)
    have h2 : x₂ ^ c_X ≤ 3 :=
      (Real.rpow_le_rpow (y := 4 * (X : ℝ)) hx₂_pos.le (by dsimp only [x₂]; linarith) hcX_pos.le).trans
        (by rw [h4X_c]; exact he1_le3)
    have htri := norm_sub_le
      ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I))
      ((x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₂_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos, hre] at htri
    linarith
  -- Split `(-T_P)..T_P` into `(-T_P)..(-1)`, `(-1)..1`, and `1..T_P`.
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hK_cont.intervalIntegrable (-T_P) (-1))
    (hK_cont.intervalIntegrable (-1) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hK_cont.intervalIntegrable (-T_P) 1)
    (hK_cont.intervalIntegrable 1 T_P)
  rw [← hsplit2, ← hsplit1]
  have hmid : (∫ η in (-1 : ℝ)..1, K_fn η) ≤ 12 * Real.log (4 * (X : ℝ)) := by
    have hpt : ∀ η ∈ Set.Icc (-1 : ℝ) 1, K_fn η ≤ 6 * Real.log (4 * (X : ℝ)) := by
      intro η _
      dsimp only [K_fn]
      rw [norm_div]
      have hden_ge : c_X ≤ ‖(c_X : ℂ) + (η : ℂ) * Complex.I‖ := by
        have h := Complex.abs_re_le_norm ((c_X : ℂ) + (η : ℂ) * Complex.I)
        have hre : ((c_X : ℂ) + (η : ℂ) * Complex.I).re = c_X := by simp
        rwa [hre, abs_of_pos hcX_pos] at h
      calc ‖(x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
              (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)‖ /
            ‖(c_X : ℂ) + (η : ℂ) * Complex.I‖
          ≤ 6 / c_X := div_le_div₀ (by norm_num) (hnum_le6 η) hcX_pos hden_ge
        _ = 6 * Real.log (4 * (X : ℝ)) := by dsimp only [c_X]; field_simp
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hK_cont.intervalIntegrable (-1) 1) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hlog_TP : Real.log T_P ≤ 2 * Real.log (4 * (X : ℝ)) := by
    have hTP_le : T_P ≤ (4 * (X : ℝ)) ^ 2 := by dsimp only [T_P]; nlinarith
    calc Real.log T_P ≤ Real.log ((4 * (X : ℝ)) ^ 2) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one hTP_ge1) hTP_le
      _ = 2 * Real.log (4 * (X : ℝ)) := by rw [Real.log_pow]; norm_num
  have hright : (∫ η in (1 : ℝ)..T_P, K_fn η) ≤ 12 * Real.log (4 * (X : ℝ)) := by
    have hinv_ii : IntervalIntegrable (fun η : ℝ => 6 * η⁻¹) volume 1 T_P :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun η hη =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one hη.1))).intervalIntegrable_of_Icc hTP_ge1
    have hpt : ∀ η ∈ Set.Icc (1 : ℝ) T_P, K_fn η ≤ 6 * η⁻¹ := by
      intro η hη
      have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη.1
      dsimp only [K_fn]
      rw [norm_div, ← div_eq_mul_inv]
      have hden_ge : η ≤ ‖(c_X : ℂ) + (η : ℂ) * Complex.I‖ := by
        have h := Complex.abs_im_le_norm ((c_X : ℂ) + (η : ℂ) * Complex.I)
        have him : ((c_X : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
        rwa [him, abs_of_pos hη_pos] at h
      exact div_le_div₀ (by norm_num) (hnum_le6 η) hη_pos hden_ge
    have hm := intervalIntegral.integral_mono_on (μ := volume) hTP_ge1
      (hK_cont.intervalIntegrable 1 T_P) hinv_ii hpt
    have hd : ∀ η ∈ Set.uIcc (1 : ℝ) T_P,
        HasDerivAt (fun y : ℝ => 6 * Real.log y) (6 * η⁻¹) η := by
      intro η hη; rw [Set.uIcc_of_le hTP_ge1] at hη
      exact (Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hη.1).ne').const_mul 6
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv_ii, Real.log_one, mul_zero,
      sub_zero] at hm
    linarith
  have hleft : (∫ η in (-T_P)..(-1 : ℝ), K_fn η) ≤ 12 * Real.log (4 * (X : ℝ)) := by
    have hneg_le : -T_P ≤ (-1 : ℝ) := by linarith
    have hinv_ii : IntervalIntegrable (fun η : ℝ => -(6 * η⁻¹)) volume (-T_P) (-1) :=
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun η hη =>
        ne_of_lt (lt_of_le_of_lt hη.2 (by norm_num)))).neg).intervalIntegrable_of_Icc hneg_le
    have hpt : ∀ η ∈ Set.Icc (-T_P) (-1 : ℝ), K_fn η ≤ -(6 * η⁻¹) := by
      intro η hη
      have hη_neg : η < 0 := lt_of_le_of_lt hη.2 (by norm_num)
      have hneg_pos : 0 < -η := neg_pos.mpr hη_neg
      dsimp only [K_fn]
      rw [norm_div, show -(6 * η⁻¹) = 6 / (-η) by field_simp [hη_neg.ne]]
      have hden_ge : -η ≤ ‖(c_X : ℂ) + (η : ℂ) * Complex.I‖ := by
        have h := Complex.abs_im_le_norm ((c_X : ℂ) + (η : ℂ) * Complex.I)
        have him : ((c_X : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
        rwa [him, abs_of_neg hη_neg] at h
      exact div_le_div₀ (by norm_num) (hnum_le6 η) hneg_pos hden_ge
    have hm := intervalIntegral.integral_mono_on (μ := volume) hneg_le
      (hK_cont.intervalIntegrable (-T_P) (-1)) hinv_ii hpt
    have hd : ∀ η ∈ Set.uIcc (-T_P) (-1 : ℝ),
        HasDerivAt (fun y : ℝ => -(6 * Real.log y)) (-(6 * η⁻¹)) η := by
      intro η hη; rw [Set.uIcc_of_le hneg_le] at hη
      have hη_ne : η ≠ 0 := ne_of_lt (lt_of_le_of_lt hη.2 (by norm_num))
      exact ((Real.hasDerivAt_log hη_ne).const_mul 6).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv_ii, Real.log_neg_eq_log,
      Real.log_neg_eq_log, Real.log_one, mul_zero, neg_zero, zero_sub, neg_neg] at hm
    linarith
  linarith

private def typeIICellI (U X j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun a => U < a ∧ a < 2 * X)

private def typeIICellJ (V X k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun b => V < b ∧ b < 2 * X)

private def typeIICellVal (U V X : ℕ) (σ : ℝ) (jk : ℕ × ℕ) (ω : ℝ) : ℂ :=
  ∑ q ∈ (typeIICellI U X jk.1 ×ˢ typeIICellJ V X jk.2).filter
      (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X),
    ((ArithmeticFunction.vonMangoldt q.1 * jetClearedDualFactor V q.2 : ℝ) : ℂ) *
      ((q.1 * q.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))

private def typeIICellAlphaVec (U X j : ℕ) (σ : ℝ) (η : ℝ) (idx : Fin (2 * 2 ^ j)) : ℂ :=
  let a := (idx : ℕ) + 1
  let c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  if a ∈ typeIICellI U X j then
    ((ArithmeticFunction.vonMangoldt a * (a : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
      Complex.exp (((-η * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I)
  else 0

private def typeIICellBetaVec (V X k : ℕ) (σ : ℝ) (η : ℝ) (idx : Fin (2 * 2 ^ k)) : ℂ :=
  let b := (idx : ℕ) + 1
  let c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  if b ∈ typeIICellJ V X k then
    ((jetClearedDualFactor V b * (b : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
      Complex.exp (((-η * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I)
  else 0

private lemma jetClearedDyadicTypeIIMode_eq_sum_activeTypeIICells
    (U : ℕ) {V X : ℕ} (hV1 : 1 ≤ V) (hX1 : 1 ≤ X) (σ ω : ℝ) :
    jetClearedDyadicTypeIIMode U V (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X =
      ∑ jk ∈ activeTypeIICells U V X, typeIICellVal U V X σ jk ω := by
  rw [jetClearedDyadicTypeIIMode_eq_sum_pairs U hV1 hX1]
  set P_all := ((Finset.Ioo U (2 * X)) ×ˢ (Finset.Ioo V (2 * X))).filter
    (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X)
  have hmaps : ∀ q ∈ P_all, (Nat.log 2 q.1, Nat.log 2 q.2) ∈ activeTypeIICells U V X := by
    rintro ⟨a, b⟩ hq
    obtain ⟨hprod_mem, hab_lo, hab_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha_ioo, hb_ioo⟩ := Finset.mem_product.mp hprod_mem
    obtain ⟨haU, ha2X⟩ := Finset.mem_Ioo.mp ha_ioo
    obtain ⟨hbV, hb2X⟩ := Finset.mem_Ioo.mp hb_ioo
    dsimp only at haU ha2X hbV hb2X hab_lo hab_hi ⊢
    have ha_lo : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
    have ha_hi : a < 2 * 2 ^ Nat.log 2 a := by
      simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two a
    have hb_lo : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
    have hb_hi : b < 2 * 2 ^ Nat.log 2 b := by
      simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two b
    have hj_le : Nat.log 2 a ≤ Nat.log 2 (2 * X) := Nat.log_mono_right ha2X.le
    have hk_le : Nat.log 2 b ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hb2X.le
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)⟩,
        ?_, ?_, lt_trans haU ha_hi, lt_trans hbV hb_hi⟩
    · calc X ≤ a * b := hab_lo
        _ < (2 * 2 ^ Nat.log 2 a) * (2 * 2 ^ Nat.log 2 b) := Nat.mul_lt_mul'' ha_hi hb_hi
        _ = 4 * 2 ^ Nat.log 2 a * 2 ^ Nat.log 2 b := by ring
    · exact lt_of_le_of_lt (Nat.mul_le_mul ha_lo hb_lo) hab_hi
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
  unfold typeIICellVal
  congr 1
  ext ⟨a, b⟩
  simp only [P_all, typeIICellI, typeIICellJ, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ioo, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨haU, ha2X⟩, ⟨hbV, hb2X⟩⟩, hprod_bd⟩, rfl, rfl⟩
    have ha_lo : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
    have ha_hi : a < 2 * 2 ^ Nat.log 2 a := by
      simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two a
    have hb_lo : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
    have hb_hi : b < 2 * 2 ^ Nat.log 2 b := by
      simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two b
    exact ⟨⟨⟨⟨ha_lo, ha_hi⟩, haU, ha2X⟩, ⟨hb_lo, hb_hi⟩, hbV, hb2X⟩, hprod_bd⟩
  · rintro ⟨⟨⟨⟨ha_lo, ha_hi⟩, haU, ha2X⟩, ⟨hb_lo, hb_hi⟩, hbV, hb2X⟩, hprod_bd⟩
    have hj_eq : Nat.log 2 a = j :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
        ⟨ha_lo, by simpa [pow_succ, mul_comm] using ha_hi⟩
    have hk_eq : Nat.log 2 b = k :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
        ⟨hb_lo, by simpa [pow_succ, mul_comm] using hb_hi⟩
    exact ⟨⟨⟨⟨haU, ha2X⟩, ⟨hbV, hb2X⟩⟩, hprod_bd⟩, hj_eq, hk_eq⟩

private lemma norm_typeIICellVal_le_perron
    {σ C_BV : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hC_BV1 : 1 ≤ C_BV)
    (hdiv_bd : ∀ {V m : ℕ}, 1 ≤ V → 1 ≤ m →
      |jetClearedDualFactor V m| ≤ (C_BV + 1) * ((m.divisors.card : ℕ) : ℝ))
    {U V X j k : ℕ} (hV1 : 1 ≤ V) (hX16 : 16 ≤ X)
    (hML_lt : 2 ^ j * 2 ^ k < 2 * X) (ω : ℝ) :
    let c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
    let T_P : ℝ := 4 * (X : ℝ) ^ 2
    let x₁ : ℝ := (X : ℝ) - 1 / 2
    let x₂ : ℝ := 2 * (X : ℝ) - 1 / 2
    ‖typeIICellVal U V X σ (j, k) ω‖ ≤
      (1 / (2 * Real.pi)) *
        (∫ η in (-T_P)..T_P,
          ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖ *
            ‖((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
                (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)) /
              ((c_X : ℂ) + (η : ℂ) * Complex.I)‖) +
      160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ)) := by
  intro c_X T_P x₁ x₂
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul hX16
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by linarith
  set M : ℕ := 2 ^ j
  set L : ℕ := 2 ^ k
  have hM1 : 1 ≤ M := Nat.one_le_pow j 2 two_pos
  have hL1 : 1 ≤ L := Nat.one_le_pow k 2 two_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hM_le2X : M ≤ 2 * X := le_trans (Nat.le_mul_of_pos_right M hL1) hML_lt.le
  have hL_le2X : L ≤ 2 * X := le_trans (Nat.le_mul_of_pos_left L hM1) hML_lt.le
  have hcX_pos : 0 < c_X := by dsimp only [c_X]; positivity
  have hTP_pos : 0 < T_P := by dsimp only [T_P]; positivity
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; linarith
  set s_box : Finset ℕ := Finset.Icc 1 (8 * X)
  have hs0 : (0 : ℕ) ∉ s_box := by simp [s_box]
  let c_box (n : ℕ) : ℂ :=
    ∑ q ∈ (typeIICellI U X j ×ˢ typeIICellJ V X k).filter (fun q => q.1 * q.2 = n),
      ((ArithmeticFunction.vonMangoldt q.1 * jetClearedDualFactor V q.2 : ℝ) : ℂ) *
        (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
  have hmaps_box : ∀ q ∈ typeIICellI U X j ×ˢ typeIICellJ V X k, q.1 * q.2 ∈ s_box := by
    rintro ⟨a, b⟩ hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    have hab1 : 1 ≤ a * b := Nat.mul_pos (le_trans hM1 ha_lo) (le_trans hL1 hb_lo)
    have h1 : a * b < 4 * (M * L) :=
      calc a * b < (2 * M) * (2 * L) := Nat.mul_lt_mul'' ha_hi hb_hi
        _ = 4 * (M * L) := by ring
    have h2 : 4 * (M * L) < 8 * X :=
      calc 4 * (M * L) < 4 * (2 * X) := Nat.mul_lt_mul_of_pos_left hML_lt (by norm_num)
        _ = 8 * X := by ring
    exact Finset.mem_Icc.mpr ⟨hab1, h1.le.trans h2.le⟩
  have hdir_factor : ∀ η : ℝ,
      (∑ n ∈ s_box, c_box n * (n : ℂ) ^ (-((c_X : ℂ) + (η : ℂ) * Complex.I))) =
        _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
          _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω := by
    intro η
    have hlhs :
        (∑ n ∈ s_box, c_box n * (n : ℂ) ^ (-((c_X : ℂ) + (η : ℂ) * Complex.I))) =
          ∑ q ∈ typeIICellI U X j ×ˢ typeIICellJ V X k,
            ((ArithmeticFunction.vonMangoldt q.1 * jetClearedDualFactor V q.2 : ℝ) : ℂ) *
              ((q.1 * q.2 : ℕ) : ℂ) ^
                (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
                  ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      dsimp only [c_box]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_box]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q hq => ?_
      have hprod : q.1 * q.2 = n := (Finset.mem_filter.mp hq).2
      subst hprod
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have ha1 : 1 ≤ q.1 := le_trans hM1 (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
      have hb1 : 1 ≤ q.2 := le_trans hL1 (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
      have hne0 : ((q.1 * q.2 : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (Nat.mul_pos ha1 hb1))
      rw [← Complex.cpow_add _ _ hne0, ← sub_eq_add_neg]
    rw [hlhs, Finset.sum_product]
    have hcpow_split : ∀ (m : ℕ), 1 ≤ m →
        (m : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
            ((c_X : ℂ) + (η : ℂ) * Complex.I)) =
          (((m : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
            Complex.exp (((-η * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((ω * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      rw [← Complex.ofReal_natCast m,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
        ← Complex.ofReal_log hm_pos.le,
        Real.rpow_def_of_pos hm_pos, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hfac_A :
        _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω =
          ∑ a ∈ typeIICellI U X j,
            ((ArithmeticFunction.vonMangoldt a : ℝ) : ℂ) *
              (a : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
                ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      unfold _root_.RHTower.Sieve.dirPoly typeIICellAlphaVec
      trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * M) => (idx : ℕ) + 1 ∈ typeIICellI U X j),
        ((ArithmeticFunction.vonMangoldt ((idx : ℕ) + 1) *
            (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
          Complex.exp (((-η * Real.log (((idx : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hmem : (idx : ℕ) + 1 ∈ typeIICellI U X j
        · simp only [hmem, ↓reduceIte]
          dsimp only [c_X]
        · simp only [hmem, ↓reduceIte, zero_mul]
      · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun a => if h : a - 1 < 2 * M then ⟨a - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro a ha
          obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
          have ha1 : 1 ≤ a := le_trans hM1 ha_lo
          have hlt : a - 1 < 2 * M := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos hlt]; rw [Nat.sub_add_cancel ha1]; exact ha
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < 2 * M := by have := idx.isLt; omega
          simp only [dif_pos hlt]; ext; dsimp only; omega
        · intro a ha
          obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
          have ha1 : 1 ≤ a := le_trans hM1 ha_lo
          have hlt : a - 1 < 2 * M := by omega
          simp only [dif_pos hlt]; exact Nat.sub_add_cancel ha1
        · intro idx _
          rw [hcpow_split ((idx : ℕ) + 1) (Nat.succ_pos _)]
          push_cast; ring
    have hfac_B :
        _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω =
          ∑ b ∈ typeIICellJ V X k,
            ((jetClearedDualFactor V b : ℝ) : ℂ) *
              (b : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
                ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      unfold _root_.RHTower.Sieve.dirPoly typeIICellBetaVec
      trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * L) => (idx : ℕ) + 1 ∈ typeIICellJ V X k),
        ((jetClearedDualFactor V ((idx : ℕ) + 1) *
            (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
          Complex.exp (((-η * Real.log (((idx : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hmem : (idx : ℕ) + 1 ∈ typeIICellJ V X k
        · simp only [hmem, ↓reduceIte]
          dsimp only [c_X]
        · simp only [hmem, ↓reduceIte, zero_mul]
      · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun b => if h : b - 1 < 2 * L then ⟨b - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro b hb
          obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
          have hb1 : 1 ≤ b := le_trans hL1 hb_lo
          have hlt : b - 1 < 2 * L := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos hlt]; rw [Nat.sub_add_cancel hb1]; exact hb
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < 2 * L := by have := idx.isLt; omega
          simp only [dif_pos hlt]; ext; dsimp only; omega
        · intro b hb
          obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
          have hb1 : 1 ≤ b := le_trans hL1 hb_lo
          have hlt : b - 1 < 2 * L := by omega
          simp only [dif_pos hlt]; exact Nat.sub_add_cancel hb1
        · intro idx _
          rw [hcpow_split ((idx : ℕ) + 1) (Nat.succ_pos _)]
          push_cast; ring
    rw [hfac_A, hfac_B, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha1 : 1 ≤ a := le_trans hM1 (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
    have hb1 : 1 ≤ b := le_trans hL1 (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
    rw [hcpow_split (a * b) (Nat.mul_pos ha1 hb1), hcpow_split a ha1, hcpow_split b hb1,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b),
      Real.log_mul (Nat.cast_pos.mpr ha1).ne' (Nat.cast_pos.mpr hb1).ne']
    have hexp1 :
        Complex.exp (((-η * (Real.log (a : ℝ) + Real.log (b : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-η * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-η * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 :
        Complex.exp (((ω * (Real.log (a : ℝ) + Real.log (b : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((ω * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((ω * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2]
    push_cast; ring
  let K_c : ℝ → ℂ := fun η =>
    ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
        (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)) /
      ((c_X : ℂ) + (η : ℂ) * Complex.I)
  have hx₁_eq : x₁ = ((X - 1 : ℤ) : ℝ) + 1 / 2 := by dsimp only [x₁]; push_cast; ring
  have hx₂_eq : x₂ = ((2 * X - 1 : ℤ) : ℝ) + 1 / 2 := by dsimp only [x₂]; push_cast; ring
  have hne₁ : ∀ n ∈ s_box, (n : ℝ) ≠ x₁ := fun n _ h => by
    have := _root_.RHTower.Sieve.half_le_abs_natCast_sub_intCast_add_half n (X - 1 : ℤ)
    rw [← hx₁_eq, ← h, sub_self, abs_zero] at this; norm_num at this
  have hne₂ : ∀ n ∈ s_box, (n : ℝ) ≠ x₂ := fun n _ h => by
    have := _root_.RHTower.Sieve.half_le_abs_natCast_sub_intCast_add_half n (2 * X - 1 : ℤ)
    rw [← hx₂_eq, ← h, sub_self, abs_zero] at this; norm_num at this
  have hp₂ := _root_.RHTower.Sieve.norm_sum_lt_sub_perron_integral_le
    (c := c_box) hs0 hx₂_pos hne₂ hcX_pos hTP_pos
  have hp₁ := _root_.RHTower.Sieve.norm_sum_lt_sub_perron_integral_le
    (c := c_box) hs0 hx₁_pos hne₁ hcX_pos hTP_pos
  have hsum_diff :
      (∑ n ∈ s_box.filter (fun n : ℕ => (n : ℝ) < x₂), c_box n) -
        (∑ n ∈ s_box.filter (fun n : ℕ => (n : ℝ) < x₁), c_box n) =
      typeIICellVal U V X σ (j, k) ω := by
    have hsub_filt : s_box.filter (fun n : ℕ => (n : ℝ) < x₁) ⊆
        s_box.filter (fun n : ℕ => (n : ℝ) < x₂) :=
      fun _ hn => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn).1,
          lt_trans (Finset.mem_filter.mp hn).2 (by dsimp only [x₁, x₂]; linarith)⟩
    rw [← Finset.sum_sdiff_eq_sub hsub_filt]
    have hsdiff_eq :
        (s_box.filter (fun n : ℕ => (n : ℝ) < x₂)) \
          (s_box.filter (fun n : ℕ => (n : ℝ) < x₁)) =
          s_box.filter (fun n : ℕ => X ≤ n ∧ n < 2 * X) := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, hx₁_eq, hx₂_eq,
        _root_.RHTower.Sieve.natCast_lt_intCast_add_half_iff]
      constructor
      · rintro ⟨⟨hn, h2⟩, hnot⟩
        have h1 : ¬((n : ℤ) ≤ (X : ℤ) - 1) := fun hc => hnot ⟨hn, hc⟩
        exact ⟨hn, by omega, by omega⟩
      · rintro ⟨hn, h1, h2⟩
        exact ⟨⟨hn, by omega⟩, fun ⟨_, hc⟩ => by omega⟩
    rw [hsdiff_eq]
    unfold typeIICellVal
    dsimp only [c_box]
    have hmaps_ico :
        ∀ q ∈ (typeIICellI U X j ×ˢ typeIICellJ V X k).filter
            (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X),
          q.1 * q.2 ∈ s_box.filter (fun n : ℕ => X ≤ n ∧ n < 2 * X) := by
      rintro ⟨a, b⟩ hq
      obtain ⟨_, hab_lo, hab_hi⟩ := Finset.mem_filter.mp hq
      dsimp only at hab_lo hab_hi ⊢
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_trans hX1 hab_lo, le_trans hab_hi.le (by omega)⟩, hab_lo, hab_hi⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_ico]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨_, hn_lo, hn_hi⟩ := Finset.mem_filter.mp hn
    have hfeq :
        (typeIICellI U X j ×ˢ typeIICellJ V X k).filter (fun q => q.1 * q.2 = n) =
          ((typeIICellI U X j ×ˢ typeIICellJ V X k).filter
              (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X)).filter
            (fun q => q.1 * q.2 = n) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by rw [h2]; exact ⟨hn_lo, hn_hi⟩⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [hfeq]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.mp hq).2]
  let D_fn : ℝ → ℂ := fun η =>
    ∑ n ∈ s_box, c_box n * (n : ℂ) ^ (-((c_X : ℂ) + (η : ℂ) * Complex.I))
  have hi₂ : IntervalIntegrable
      (fun η : ℝ => D_fn η * ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
        ((c_X : ℂ) + (η : ℂ) * Complex.I))) volume (-T_P) T_P := by
    have hpt : (fun η : ℝ => D_fn η * ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
        ((c_X : ℂ) + (η : ℂ) * Complex.I))) =
        fun η : ℝ => ∑ n ∈ s_box, c_box n * ((((x₂ / n : ℝ)) : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
          ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      ext η; dsimp only [D_fn]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      rw [_root_.RHTower.Sieve.ofReal_div_cpow_eq_mul_cpow_neg hx₂_pos hn0]; push_cast; ring
    rw [hpt]
    exact (continuous_finsetSum s_box fun n hn =>
      _root_.RHTower.Sieve.continuous_perronTerm
        (div_pos hx₂_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)) hcX_pos (c_box n)).intervalIntegrable _ _
  have hi₁ : IntervalIntegrable
      (fun η : ℝ => D_fn η * ((x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
        ((c_X : ℂ) + (η : ℂ) * Complex.I))) volume (-T_P) T_P := by
    have hpt : (fun η : ℝ => D_fn η * ((x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
        ((c_X : ℂ) + (η : ℂ) * Complex.I))) =
        fun η : ℝ => ∑ n ∈ s_box, c_box n * ((((x₁ / n : ℝ)) : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
          ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      ext η; dsimp only [D_fn]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      rw [_root_.RHTower.Sieve.ofReal_div_cpow_eq_mul_cpow_neg hx₁_pos hn0]; push_cast; ring
    rw [hpt]
    exact (continuous_finsetSum s_box fun n hn =>
      _root_.RHTower.Sieve.continuous_perronTerm
        (div_pos hx₁_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)) hcX_pos (c_box n)).intervalIntegrable _ _
  have hint_sub :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P, D_fn η * ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
            ((c_X : ℂ) + (η : ℂ) * Complex.I))) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P, D_fn η * ((x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
            ((c_X : ℂ) + (η : ℂ) * Complex.I))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ η in (-T_P)..T_P,
          _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
            _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω * K_c η) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hi₂ hi₁]
    congr 1
    refine intervalIntegral.integral_congr fun η _ => ?_
    dsimp only [D_fn, K_c]
    rw [← hdir_factor η]
    ring
  have hweight_le : ∀ (m : ℤ), (m = (X - 1 : ℤ) ∨ m = (2 * X - 1 : ℤ)) →
      ∀ n ∈ s_box,
        ((((m : ℝ) + 1 / 2) / (n : ℝ)) ^ c_X /
          (Real.pi * T_P * |Real.log (((m : ℝ) + 1 / 2) / (n : ℝ))|)) ≤
        5 / (X : ℝ) := by
    intro m hm_or n hn
    obtain ⟨hn1, hn8X⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    set x : ℝ := (m : ℝ) + 1 / 2
    have hx_pos : 0 < x := by
      rcases hm_or with rfl | rfl <;> (dsimp only [x]; push_cast; linarith)
    have hx_le2X : x ≤ 2 * (X : ℝ) := by
      rcases hm_or with rfl | rfl <;> (dsimp only [x]; push_cast; linarith)
    have hhalf : 1 / 2 ≤ |x - (n : ℝ)| :=
      _root_.RHTower.Sieve.half_le_abs_natCast_sub_intCast_add_half n m
    have hdlog := _root_.RHTower.Sieve.div_div_abs_log_le hx_pos hn_pos hhalf
    have hinv_log : 1 / |Real.log (x / (n : ℝ))| ≤ 20 * (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdlog (div_nonneg hn_pos.le hx_pos.le)
      have hlhs_id : ((n : ℝ) / x) * ((x / (n : ℝ)) / |Real.log (x / (n : ℝ))|) =
          1 / |Real.log (x / (n : ℝ))| := by field_simp [hx_pos.ne', hn_pos.ne']
      have hrhs_id : ((n : ℝ) / x) * (2 * x ^ 2 / (n : ℝ) + 2 * x) = 2 * x + 2 * (n : ℝ) := by
        field_simp [hx_pos.ne', hn_pos.ne']
      rw [hlhs_id, hrhs_id] at h1
      have hn_r : (n : ℝ) ≤ 8 * (X : ℝ) := by exact_mod_cast hn8X
      linarith
    have hcX_pow : (x / (n : ℝ)) ^ c_X ≤ 3 := by
      have hxn_le : x / (n : ℝ) ≤ 4 * (X : ℝ) :=
        (div_le_self hx_pos.le (Nat.one_le_cast.mpr hn1)).trans (by linarith)
      have h4X_c : (4 * (X : ℝ)) ^ c_X = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by linarith)]
        dsimp only [c_X]
        rw [mul_one_div, div_self (by linarith)]
      exact (Real.rpow_le_rpow (div_nonneg hx_pos.le hn_pos.le) hxn_le hcX_pos.le).trans
        (by rw [h4X_c]; exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    calc (x / (n : ℝ)) ^ c_X / (Real.pi * T_P * |Real.log (x / (n : ℝ))|)
        = ((x / (n : ℝ)) ^ c_X * (1 / |Real.log (x / (n : ℝ))|)) / (Real.pi * T_P) := by ring
      _ ≤ (3 * (20 * (X : ℝ))) / (Real.pi * T_P) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hcX_pow hinv_log (by positivity) (by norm_num))
            (mul_nonneg Real.pi_pos.le hTP_pos.le)
      _ ≤ (60 * (X : ℝ)) / (3 * (4 * (X : ℝ) ^ 2)) := by
          have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
          rw [show (3 : ℝ) * (20 * (X : ℝ)) = 60 * (X : ℝ) by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hpi3 hTP_pos.le)
      _ = 5 / (X : ℝ) := by field_simp [hX_pos.ne']; ring
  have hsum_cbox :
      (∑ n ∈ s_box, ‖c_box n‖) ≤
        16 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 - 2 * σ) := by
    have hle_prod :
        (∑ n ∈ s_box, ‖c_box n‖) ≤
          (∑ a ∈ typeIICellI U X j, ArithmeticFunction.vonMangoldt a * (a : ℝ) ^ (-(2 * σ))) *
            (∑ b ∈ typeIICellJ V X k, |jetClearedDualFactor V b| * (b : ℝ) ^ (-(2 * σ))) := by
      calc (∑ n ∈ s_box, ‖c_box n‖)
          ≤ ∑ n ∈ s_box, ∑ q ∈ (typeIICellI U X j ×ˢ typeIICellJ V X k).filter (fun q => q.1 * q.2 = n),
              ArithmeticFunction.vonMangoldt q.1 * |jetClearedDualFactor V q.2| *
                ((q.1 * q.2 : ℕ) : ℝ) ^ (-(2 * σ)) := by
            refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hprod : q.1 * q.2 = n := (Finset.mem_filter.mp hq).2
            subst hprod
            obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
            have ha1 : 1 ≤ q.1 := le_trans hM1 (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
            have hb1 : 1 ≤ q.2 := le_trans hL1 (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
            have hpos : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha1 hb1)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              ← Complex.ofReal_natCast (q.1 * q.2),
              Complex.norm_cpow_eq_rpow_re_of_pos hpos]
            have hre : (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)).re = -(2 * σ) := by simp
            rw [hre]
        _ = ∑ q ∈ typeIICellI U X j ×ˢ typeIICellJ V X k,
              (ArithmeticFunction.vonMangoldt q.1 * (q.1 : ℝ) ^ (-(2 * σ))) *
                (|jetClearedDualFactor V q.2| * (q.2 : ℝ) ^ (-(2 * σ))) := by
            rw [Finset.sum_fiberwise_of_maps_to hmaps_box]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg q.1) (Nat.cast_nonneg q.2)]
            ring
        _ = _ := by rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    have hsum_A :
        (∑ a ∈ typeIICellI U X j, ArithmeticFunction.vonMangoldt a * (a : ℝ) ^ (-(2 * σ))) ≤
          (M : ℝ) ^ (1 - 2 * σ) * Real.log (4 * (X : ℝ)) := by
      calc (∑ a ∈ typeIICellI U X j, ArithmeticFunction.vonMangoldt a * (a : ℝ) ^ (-(2 * σ)))
          ≤ ∑ a ∈ Finset.Ico M (2 * M), Real.log (4 * (X : ℝ)) * (M : ℝ) ^ (-(2 * σ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp ha
            have ha1 : 1 ≤ a := le_trans hM1 ha_lo
            have ha_le4X : (a : ℝ) ≤ 4 * (X : ℝ) := by
              have : a ≤ 4 * X := by omega
              exact_mod_cast this
            exact mul_le_mul
              (ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (Nat.cast_pos.mpr ha1) ha_le4X))
              (Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr ha_lo) (by linarith))
              (Real.rpow_nonneg (Nat.cast_nonneg a) _) (by positivity)
        _ = (M : ℝ) ^ (1 - 2 * σ) * Real.log (4 * (X : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 * M - M = M by omega, nsmul_eq_mul]
            have : (M : ℝ) * (M : ℝ) ^ (-(2 * σ)) = (M : ℝ) ^ (1 - 2 * σ) := by
              rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hM_pos, Real.rpow_one]
            calc (M : ℝ) * (Real.log (4 * (X : ℝ)) * (M : ℝ) ^ (-(2 * σ)))
                = ((M : ℝ) * (M : ℝ) ^ (-(2 * σ))) * Real.log (4 * (X : ℝ)) := by ring
              _ = (M : ℝ) ^ (1 - 2 * σ) * Real.log (4 * (X : ℝ)) := by rw [this]
    have hsum_B :
        (∑ b ∈ typeIICellJ V X k, |jetClearedDualFactor V b| * (b : ℝ) ^ (-(2 * σ))) ≤
          8 * (C_BV + 1) * (L : ℝ) ^ (1 - 2 * σ) * (Real.log (4 * (X : ℝ))) ^ 2 := by
      have hsub_J : typeIICellJ V X k ⊆ Finset.Icc 1 (2 * L) := fun b hb => by
        obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
        exact Finset.mem_Icc.mpr ⟨le_trans hL1 hb_lo, hb_hi.le⟩
      calc (∑ b ∈ typeIICellJ V X k, |jetClearedDualFactor V b| * (b : ℝ) ^ (-(2 * σ)))
          ≤ ∑ b ∈ typeIICellJ V X k,
              ((C_BV + 1) * ((b.divisors.card : ℕ) : ℝ)) * (L : ℝ) ^ (-(2 * σ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_lo : L ≤ b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
            have hb1 : 1 ≤ b := le_trans hL1 hb_lo
            exact mul_le_mul (hdiv_bd hV1 hb1)
              (Real.rpow_le_rpow_of_nonpos hL_pos (Nat.cast_le.mpr hb_lo) (by linarith))
              (Real.rpow_nonneg (Nat.cast_nonneg b) _) (by positivity)
        _ ≤ ∑ b ∈ Finset.Icc 1 (2 * L),
              ((C_BV + 1) * ((b.divisors.card : ℕ) : ℝ)) * (L : ℝ) ^ (-(2 * σ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun _ _ _ => by positivity
        _ = (C_BV + 1) * (L : ℝ) ^ (-(2 * σ)) *
              (∑ b ∈ Finset.Icc 1 (2 * L), ((b.divisors.card : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (C_BV + 1) * (L : ℝ) ^ (-(2 * σ)) *
              (4 * ((2 * L : ℕ) : ℝ) * (Real.log ((4 * X : ℕ) : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (sum_card_divisors_Icc_le (by omega) (by omega)
                (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlog4X_ge1))
              (by positivity)
        _ = 8 * (C_BV + 1) * (L : ℝ) ^ (1 - 2 * σ) * (Real.log (4 * (X : ℝ))) ^ 2 := by
            have : (L : ℝ) * (L : ℝ) ^ (-(2 * σ)) = (L : ℝ) ^ (1 - 2 * σ) := by
              rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hL_pos, Real.rpow_one]
            push_cast
            calc (C_BV + 1) * (L : ℝ) ^ (-(2 * σ)) * (4 * (2 * (L : ℝ)) * (Real.log (4 * (X : ℝ))) ^ 2)
                = 8 * (C_BV + 1) * ((L : ℝ) * (L : ℝ) ^ (-(2 * σ))) * (Real.log (4 * (X : ℝ))) ^ 2 := by ring
              _ = 8 * (C_BV + 1) * (L : ℝ) ^ (1 - 2 * σ) * (Real.log (4 * (X : ℝ))) ^ 2 := by rw [this]
    have hML_pow : (M : ℝ) ^ (1 - 2 * σ) * (L : ℝ) ^ (1 - 2 * σ) ≤ 2 * (X : ℝ) ^ (1 - 2 * σ) := by
      calc (M : ℝ) ^ (1 - 2 * σ) * (L : ℝ) ^ (1 - 2 * σ)
          = ((M * L : ℕ) : ℝ) ^ (1 - 2 * σ) := by
            rw [Nat.cast_mul, Real.mul_rpow hM_pos.le hL_pos.le]
        _ ≤ (2 * (X : ℝ)) ^ (1 - 2 * σ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hML_lt.le) (by linarith)
        _ = (2 : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (1 - 2 * σ) :=
            Real.mul_rpow zero_le_two hX_pos.le
        _ ≤ 2 * (X : ℝ) ^ (1 - 2 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hX_pos.le _)
    calc (∑ n ∈ s_box, ‖c_box n‖)
        ≤ ((M : ℝ) ^ (1 - 2 * σ) * Real.log (4 * (X : ℝ))) *
            (8 * (C_BV + 1) * (L : ℝ) ^ (1 - 2 * σ) * (Real.log (4 * (X : ℝ))) ^ 2) :=
          hle_prod.trans (mul_le_mul hsum_A hsum_B
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ = 8 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((M : ℝ) ^ (1 - 2 * σ) * (L : ℝ) ^ (1 - 2 * σ)) := by ring
      _ ≤ 8 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (2 * (X : ℝ) ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hML_pow (by positivity)
      _ = 16 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 - 2 * σ) := by ring
  have herr₂ :
      (∑ n ∈ s_box, ‖c_box n‖ *
          ((x₂ / (n : ℝ)) ^ c_X / (Real.pi * T_P * |Real.log (x₂ / (n : ℝ))|))) ≤
        (5 / (X : ℝ)) * ∑ n ∈ s_box, ‖c_box n‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_comm (5 / (X : ℝ)), hx₂_eq]
    exact mul_le_mul_of_nonneg_left (hweight_le (2 * X - 1 : ℤ) (Or.inr rfl) n hn) (norm_nonneg _)
  have herr₁ :
      (∑ n ∈ s_box, ‖c_box n‖ *
          ((x₁ / (n : ℝ)) ^ c_X / (Real.pi * T_P * |Real.log (x₁ / (n : ℝ))|))) ≤
        (5 / (X : ℝ)) * ∑ n ∈ s_box, ‖c_box n‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_comm (5 / (X : ℝ)), hx₁_eq]
    exact mul_le_mul_of_nonneg_left (hweight_le (X - 1 : ℤ) (Or.inl rfl) n hn) (norm_nonneg _)
  have hsub_id :
      typeIICellVal U V X σ (j, k) ω -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P,
            _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
              _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω * K_c η) =
      ((∑ n ∈ s_box.filter (fun n : ℕ => (n : ℝ) < x₂), c_box n) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ η in (-T_P)..T_P, D_fn η * ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
              ((c_X : ℂ) + (η : ℂ) * Complex.I)))) -
        ((∑ n ∈ s_box.filter (fun n : ℕ => (n : ℝ) < x₁), c_box n) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ η in (-T_P)..T_P, D_fn η * ((x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
              ((c_X : ℂ) + (η : ℂ) * Complex.I)))) := by
    rw [← hsum_diff, ← hint_sub]; ring
  have hdiff_norm :
      ‖typeIICellVal U V X σ (j, k) ω -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P,
            _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
              _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω * K_c η)‖ ≤
        160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ)) := by
    rw [hsub_id]
    dsimp only [D_fn]
    have htri := (norm_sub_le _ _).trans (add_le_add (hp₂.trans herr₂) (hp₁.trans herr₁))
    have hcancel : (10 / (X : ℝ)) * (X : ℝ) ^ (1 - 2 * σ) = 10 * (X : ℝ) ^ (-(2 * σ)) := by
      have : (X : ℝ) ^ (1 - 2 * σ) = (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
        rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      rw [this]; field_simp [hX_pos.ne']
    calc _ ≤ (10 / (X : ℝ)) * ∑ n ∈ s_box, ‖c_box n‖ := htri.trans_eq (by ring)
      _ ≤ (10 / (X : ℝ)) *
            (16 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hsum_cbox (by positivity)
      _ = 16 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((10 / (X : ℝ)) * (X : ℝ) ^ (1 - 2 * σ)) := by ring
      _ = 160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ)) := by
          rw [hcancel]; ring
  have hint_norm :
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P,
            _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
              _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω * K_c η)‖ ≤
        (1 / (2 * Real.pi)) *
          (∫ η in (-T_P)..T_P,
            ‖_root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω‖ * ‖K_c η‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T_P ≤ T_P)).trans ?_
    exact le_of_eq (intervalIntegral.integral_congr fun η _ => by rw [norm_mul, norm_mul])
  have htri_main := norm_add_le
    (typeIICellVal U V X σ (j, k) ω -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ η in (-T_P)..T_P,
          _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
            _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω * K_c η))
    (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ η in (-T_P)..T_P,
        _root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω *
          _root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω * K_c η))
  rw [sub_add_cancel] at htri_main
  dsimp only [M, L, K_c] at htri_main hdiff_norm hint_norm
  linarith

private lemma card_fin_two_mul_ge_le (N : ℕ) :
    (Finset.univ.filter (fun idx : Fin (2 * N) => N ≤ (idx : ℕ) + 1 ∧ (idx : ℕ) + 1 < 2 * N)).card ≤ N := by
  let s_hi := Finset.univ.filter (fun idx : Fin (2 * N) => N ≤ (idx : ℕ) + 1 ∧ (idx : ℕ) + 1 < 2 * N)
  have hmaps : Set.MapsTo (fun idx : Fin (2 * N) => (idx : ℕ) + 1 - N)
      (s_hi : Set (Fin (2 * N))) (Finset.range N : Set ℕ) := by
    intro idx hidx
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hidx)).2
    dsimp only
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  have hinj : Set.InjOn (fun idx : Fin (2 * N) => (idx : ℕ) + 1 - N)
      (s_hi : Set (Fin (2 * N))) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : N ≤ (i₁ : ℕ) + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2.1
    have h2 : N ≤ (i₂ : ℕ) + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2.1
    dsimp only at heq
    ext; omega
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range N)

private lemma sum_dirPoly_prod_typeIICell_le
    {σ C_BV T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hC_BV1 : 1 ≤ C_BV) (hT1 : 1 ≤ T)
    (hdiv_bd : ∀ {V m : ℕ}, 1 ≤ V → 1 ≤ m →
      |jetClearedDualFactor V m| ≤ (C_BV + 1) * ((m.divisors.card : ℕ) : ℝ))
    {U V X j k : ℕ} (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hX16 : 16 ≤ X)
    (h4ML_gt : X < 4 * 2 ^ j * 2 ^ k) (hML_lt : 2 ^ j * 2 ^ k < 2 * X)
    (hU_lt2M : U < 2 * 2 ^ j) (hV_lt2L : V < 2 * 2 ^ k)
    (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ 2 * T)
    (η : ℝ) :
    (∑ ω ∈ S,
        ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
          ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖) ≤
      768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) *
        (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) + Real.sqrt (T / (V : ℝ)) + 1) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul hX16
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by linarith
  set M : ℕ := 2 ^ j
  set L : ℕ := 2 ^ k
  have hM1 : 1 ≤ M := Nat.one_le_pow j 2 two_pos
  have hL1 : 1 ≤ L := Nat.one_le_pow k 2 two_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hM_le2X : M ≤ 2 * X := le_trans (Nat.le_mul_of_pos_right M hL1) hML_lt.le
  have hL_le2X : L ≤ 2 * X := le_trans (Nat.le_mul_of_pos_left L hM1) hML_lt.le
  set c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  have hcX_pos : 0 < c_X := by dsimp only [c_X]; positivity
  set B_amp : ℝ :=
    T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) + Real.sqrt (T / (V : ℝ)) + 1
  have hwin_le : ∀ {R : ℕ}, 1 ≤ R → R ≤ 2 * X →
      (2 * T + 1 + 4 * ((2 * R : ℕ) : ℝ) * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
        (1 + 2 * Real.log ((2 * R : ℕ) : ℝ)) ≤
      48 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (R : ℝ)) := by
    intro R hR1 hR2X
    have h2R_le : ((2 * R : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
      have : 2 * R ≤ 4 * X := by omega
      exact_mod_cast this
    have hlog_2R : Real.log ((2 * R : ℕ) : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) h2R_le
    have hlog_nn : 0 ≤ Real.log ((2 * R : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have h1 : 2 * T + 1 + 4 * ((2 * R : ℕ) : ℝ) * (1 + Real.log ((2 * R : ℕ) : ℝ)) ≤
        16 * Real.log (4 * (X : ℝ)) * (T + (R : ℝ)) := by
      have h2R_cast : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
      rw [h2R_cast] at hlog_2R hlog_nn ⊢
      have hR_nn : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith only [hT1, hlog4X_ge2, hlog_2R, hlog_nn, hR_nn]
    have h2 : 1 + 2 * Real.log ((2 * R : ℕ) : ℝ) ≤ 3 * Real.log (4 * (X : ℝ)) := by linarith
    calc (2 * T + 1 + 4 * ((2 * R : ℕ) : ℝ) * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
          (1 + 2 * Real.log ((2 * R : ℕ) : ℝ))
        ≤ (16 * Real.log (4 * (X : ℝ)) * (T + (R : ℝ))) * (3 * Real.log (4 * (X : ℝ))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 48 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (R : ℝ)) := by ring
  have henergy_A :
      (∑ idx : Fin (2 * M), ‖typeIICellAlphaVec U X j σ η idx‖ ^ 2) ≤
        (Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (1 - 4 * σ) := by
    calc (∑ idx : Fin (2 * M), ‖typeIICellAlphaVec U X j σ η idx‖ ^ 2)
        ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * M) => M ≤ (idx : ℕ) + 1 ∧ (idx : ℕ) + 1 < 2 * M),
            (Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (-(4 * σ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun idx _ => ?_
          unfold typeIICellAlphaVec
          by_cases hmem : (idx : ℕ) + 1 ∈ typeIICellI U X j
          · obtain ⟨hico, _⟩ := Finset.mem_filter.mp hmem
            obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp hico
            rw [if_pos hmem, if_pos ⟨ha_lo, ha_hi⟩, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
            have ha1 : 1 ≤ (idx : ℕ) + 1 := Nat.succ_pos _
            have ha_le4X : (((idx : ℕ) + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
              have : (idx : ℕ) + 1 ≤ 4 * X := by have := idx.isLt; omega
              exact_mod_cast this
            have hvm : ArithmeticFunction.vonMangoldt ((idx : ℕ) + 1) ^ 2 ≤
                (Real.log (4 * (X : ℝ))) ^ 2 :=
              pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
                (ArithmeticFunction.vonMangoldt_le_log.trans
                  (Real.log_le_log (Nat.cast_pos.mpr ha1) ha_le4X)) 2
            have hrp : ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2 ≤
                (M : ℝ) ^ (-(4 * σ)) := by
              have h1 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) ≤
                  (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) :=
                Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ha1) (by linarith)
              have h2 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) ≤ (M : ℝ) ^ (-(2 * σ)) :=
                Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr ha_lo) (by linarith)
              have hsq := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
              rwa [← Real.rpow_natCast ((M : ℝ) ^ (-(2 * σ))) 2,
                ← Real.rpow_mul hM_pos.le,
                show -(2 * σ) * ((2 : ℕ) : ℝ) = -(4 * σ) by push_cast; ring] at hsq
            exact mul_le_mul hvm hrp (sq_nonneg _) (by positivity)
          · rw [if_neg hmem, norm_zero, zero_pow two_ne_zero]
            split_ifs <;> positivity
      _ ≤ (M : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (-(4 * σ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_fin_two_mul_ge_le M)) (by positivity)
      _ = (Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (1 - 4 * σ) := by
          have : (M : ℝ) * (M : ℝ) ^ (-(4 * σ)) = (M : ℝ) ^ (1 - 4 * σ) := by
            rw [show (1 : ℝ) - 4 * σ = 1 + -(4 * σ) by ring, Real.rpow_add hM_pos, Real.rpow_one]
          calc (M : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (-(4 * σ)))
              = (Real.log (4 * (X : ℝ))) ^ 2 * ((M : ℝ) * (M : ℝ) ^ (-(4 * σ))) := by ring
            _ = (Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (1 - 4 * σ) := by rw [this]
  have henergy_B :
      (∑ idx : Fin (2 * L), ‖typeIICellBetaVec V X k σ η idx‖ ^ 2) ≤
        16 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3 * (L : ℝ) ^ (1 - 4 * σ) := by
    calc (∑ idx : Fin (2 * L), ‖typeIICellBetaVec V X k σ η idx‖ ^ 2)
        ≤ ∑ idx : Fin (2 * L),
            (C_BV + 1) ^ 2 * (L : ℝ) ^ (-(4 * σ)) *
              ((((idx : ℕ) + 1).divisors.card : ℕ) : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          unfold typeIICellBetaVec
          by_cases hmem : (idx : ℕ) + 1 ∈ typeIICellJ V X k
          · obtain ⟨hico, _⟩ := Finset.mem_filter.mp hmem
            obtain ⟨hb_lo, _⟩ := Finset.mem_Ico.mp hico
            have hb1 : 1 ≤ (idx : ℕ) + 1 := Nat.succ_pos _
            rw [if_pos hmem, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow,
              sq_abs (((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))))]
            have hτ_sq : |jetClearedDualFactor V ((idx : ℕ) + 1)| ^ 2 ≤
                (C_BV + 1) ^ 2 * ((((idx : ℕ) + 1).divisors.card : ℕ) : ℝ) ^ 2 := by
              have h := pow_le_pow_left₀ (abs_nonneg _) (hdiv_bd hV1 hb1) 2
              rwa [mul_pow] at h
            have hrp : ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2 ≤
                (L : ℝ) ^ (-(4 * σ)) := by
              have h1 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) ≤
                  (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) :=
                Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hb1) (by linarith)
              have h2 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) ≤ (L : ℝ) ^ (-(2 * σ)) :=
                Real.rpow_le_rpow_of_nonpos hL_pos (Nat.cast_le.mpr hb_lo) (by linarith)
              have hsq := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
              rwa [← Real.rpow_natCast ((L : ℝ) ^ (-(2 * σ))) 2,
                ← Real.rpow_mul hL_pos.le,
                show -(2 * σ) * ((2 : ℕ) : ℝ) = -(4 * σ) by push_cast; ring] at hsq
            calc |jetClearedDualFactor V ((idx : ℕ) + 1)| ^ 2 *
                  ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2
                ≤ ((C_BV + 1) ^ 2 * ((((idx : ℕ) + 1).divisors.card : ℕ) : ℝ) ^ 2) *
                    (L : ℝ) ^ (-(4 * σ)) :=
                  mul_le_mul hτ_sq hrp (sq_nonneg _) (by positivity)
              _ = _ := by ring
          · rw [if_neg hmem, norm_zero, zero_pow two_ne_zero]; positivity
      _ = (C_BV + 1) ^ 2 * (L : ℝ) ^ (-(4 * σ)) *
            ∑ b ∈ Finset.Icc 1 (2 * L), ((b.divisors.card : ℕ) : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_nbij' (fun idx : Fin (2 * L) => (idx : ℕ) + 1)
            (fun b => if h : b - 1 < 2 * L then ⟨b - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro idx _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, idx.isLt⟩
          · intro _ _; exact Finset.mem_univ _
          · intro idx _
            have hlt : (idx : ℕ) + 1 - 1 < 2 * L := by have := idx.isLt; omega
            simp only [dif_pos hlt]; ext; dsimp only; omega
          · intro b hb
            obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
            have hlt : b - 1 < 2 * L := by omega
            simp only [dif_pos hlt]; exact Nat.sub_add_cancel hb1
          · intro _ _; rfl
      _ ≤ (C_BV + 1) ^ 2 * (L : ℝ) ^ (-(4 * σ)) *
            (((2 * L : ℕ) : ℝ) * (2 * Real.log (4 * (X : ℝ))) ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (_root_.RHTower.Sieve.sum_card_divisors_sq_le (2 * L)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hinv : _root_.RHTower.Sieve.invSum (2 * L) ≤ 2 * Real.log (4 * (X : ℝ)) := by
            have h1 := _root_.RHTower.Sieve.invSum_le_one_add_log (by omega : 0 < 2 * L)
            have h2L_4X : ((2 * L : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
              have : 2 * L ≤ 4 * X := by omega
              exact_mod_cast this
            have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h2L_4X
            linarith
          exact pow_le_pow_left₀ (_root_.RHTower.Sieve.invSum_nonneg _) hinv 3
      _ = 16 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3 * (L : ℝ) ^ (1 - 4 * σ) := by
          have : (L : ℝ) * (L : ℝ) ^ (-(4 * σ)) = (L : ℝ) ^ (1 - 4 * σ) := by
            rw [show (1 : ℝ) - 4 * σ = 1 + -(4 * σ) by ring, Real.rpow_add hL_pos, Real.rpow_one]
          push_cast
          calc (C_BV + 1) ^ 2 * (L : ℝ) ^ (-(4 * σ)) *
                ((2 * (L : ℝ)) * (2 * Real.log (4 * (X : ℝ))) ^ 3)
              = 16 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                  ((L : ℝ) * (L : ℝ) ^ (-(4 * σ))) := by ring
            _ = _ := by rw [this]
  have hmv_A :
      (∑ ω ∈ S, ‖_root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω‖ ^ 2) ≤
        48 * (Real.log (4 * (X : ℝ))) ^ 4 * (T + (M : ℝ)) * (M : ℝ) ^ (1 - 4 * σ) := by
    refine (_root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le (2 * M) (by omega)
      (typeIICellAlphaVec U X j σ η) (by positivity : 0 ≤ 2 * T) hsep hdiam).trans ?_
    calc _ ≤ (48 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (M : ℝ))) *
              ((Real.log (4 * (X : ℝ))) ^ 2 * (M : ℝ) ^ (1 - 4 * σ)) :=
          mul_le_mul (hwin_le hM1 hM_le2X) henergy_A
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hmv_B :
      (∑ ω ∈ S, ‖_root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω‖ ^ 2) ≤
        768 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 5 * (T + (L : ℝ)) * (L : ℝ) ^ (1 - 4 * σ) := by
    refine (_root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le (2 * L) (by omega)
      (typeIICellBetaVec V X k σ η) (by positivity : 0 ≤ 2 * T) hsep hdiam).trans ?_
    calc _ ≤ (48 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (L : ℝ))) *
              (16 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3 * (L : ℝ) ^ (1 - 4 * σ)) :=
          mul_le_mul (hwin_le hL1 hL_le2X) henergy_B
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hML_14 : (M : ℝ) ^ (1 - 4 * σ) * (L : ℝ) ^ (1 - 4 * σ) ≤ 4 * (X : ℝ) ^ (1 - 4 * σ) := by
    rw [← Real.mul_rpow hM_pos.le hL_pos.le]
    have hML_lo : (X : ℝ) / 4 ≤ (M : ℝ) * (L : ℝ) := by
      have : X ≤ 4 * M * L := h4ML_gt.le
      have hr : (X : ℝ) ≤ 4 * (M : ℝ) * (L : ℝ) := by exact_mod_cast this
      linarith
    have hML_hi : (M : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) := by
      have : M * L ≤ 2 * X := hML_lt.le
      exact_mod_cast this
    rcases le_or_gt 0 (1 - 4 * σ) with hexp | hexp
    · calc ((M : ℝ) * (L : ℝ)) ^ (1 - 4 * σ)
          ≤ (2 * (X : ℝ)) ^ (1 - 4 * σ) := Real.rpow_le_rpow (by positivity) hML_hi hexp
        _ = (2 : ℝ) ^ (1 - 4 * σ) * (X : ℝ) ^ (1 - 4 * σ) := Real.mul_rpow zero_le_two hX_pos.le
        _ ≤ 4 * (X : ℝ) ^ (1 - 4 * σ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
            have : (2 : ℝ) ^ (1 - 4 * σ) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
            linarith
    · calc ((M : ℝ) * (L : ℝ)) ^ (1 - 4 * σ)
          ≤ ((X : ℝ) / 4) ^ (1 - 4 * σ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hML_lo hexp.le
        _ = (4 : ℝ) ^ (4 * σ - 1) * (X : ℝ) ^ (1 - 4 * σ) := by
            rw [Real.div_rpow hX_pos.le (by norm_num), div_eq_mul_inv, mul_comm,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
            congr 2; ring
        _ ≤ 4 * (X : ℝ) ^ (1 - 4 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 4))
              (Real.rpow_nonneg hX_pos.le _)
  have hTML_le : (T + (M : ℝ)) * (T + (L : ℝ)) ≤ 4 * (X : ℝ) * B_amp ^ 2 := by
    have h2M_gtU : (U : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hU_lt2M.le
    have h2L_gtV : (V : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hV_lt2L.le
    have hML_hi : (M : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hML_lt.le
    have hM_le_V : (M : ℝ) ≤ 4 * (X : ℝ) / (V : ℝ) := by
      rw [le_div_iff₀ hV_pos]; nlinarith
    have hL_le_U : (L : ℝ) ≤ 4 * (X : ℝ) / (U : ℝ) := by
      rw [le_div_iff₀ hU_pos]; nlinarith
    have ha_nn : 0 ≤ T / Real.sqrt (X : ℝ) := by positivity
    have hb_nn : 0 ≤ Real.sqrt (T / (U : ℝ)) := Real.sqrt_nonneg _
    have hc_nn : 0 ≤ Real.sqrt (T / (V : ℝ)) := Real.sqrt_nonneg _
    have hsqX : (T / Real.sqrt (X : ℝ)) ^ 2 * (X : ℝ) = T ^ 2 := by
      rw [div_pow, Real.sq_sqrt hX_pos.le, div_mul_cancel₀ _ hX_pos.ne']
    have hsqU : (Real.sqrt (T / (U : ℝ))) ^ 2 * (X : ℝ) = T * (X : ℝ) / (U : ℝ) := by
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    have hsqV : (Real.sqrt (T / (V : ℝ))) ^ 2 * (X : ℝ) = T * (X : ℝ) / (V : ℝ) := by
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    have hsum_sq :
        (T / Real.sqrt (X : ℝ)) ^ 2 + (Real.sqrt (T / (U : ℝ))) ^ 2 +
          (Real.sqrt (T / (V : ℝ))) ^ 2 + 1 ≤ B_amp ^ 2 := by
      dsimp only [B_amp]
      have h1 := mul_nonneg ha_nn hb_nn
      have h2 := mul_nonneg ha_nn hc_nn
      have h3 := mul_nonneg hb_nn hc_nn
      nlinarith only [ha_nn, hb_nn, hc_nn, h1, h2, h3]
    have hmul4X := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 4 * (X : ℝ))
    have hexp4X :
        4 * (X : ℝ) * ((T / Real.sqrt (X : ℝ)) ^ 2 + (Real.sqrt (T / (U : ℝ))) ^ 2 +
          (Real.sqrt (T / (V : ℝ))) ^ 2 + 1) =
        4 * T ^ 2 + 4 * (T * (X : ℝ) / (U : ℝ)) + 4 * (T * (X : ℝ) / (V : ℝ)) + 4 * (X : ℝ) := by
      linarith only [hsqX, hsqU, hsqV]
    rw [hexp4X] at hmul4X
    have hTM : T * (M : ℝ) ≤ 4 * (T * (X : ℝ) / (V : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hM_le_V (by positivity : 0 ≤ T)
      have hid : T * (4 * (X : ℝ) / (V : ℝ)) = 4 * (T * (X : ℝ) / (V : ℝ)) := by ring
      linarith only [hmul, hid]
    have hTL : T * (L : ℝ) ≤ 4 * (T * (X : ℝ) / (U : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le_U (by positivity : 0 ≤ T)
      have hid : T * (4 * (X : ℝ) / (U : ℝ)) = 4 * (T * (X : ℝ) / (U : ℝ)) := by ring
      linarith only [hmul, hid]
    have hexp_TML :
        (T + (M : ℝ)) * (T + (L : ℝ)) = T ^ 2 + T * (M : ℝ) + T * (L : ℝ) + (M : ℝ) * (L : ℝ) := by
      ring
    have hT2_nn : 0 ≤ T ^ 2 := sq_nonneg T
    linarith only [hexp_TML, hmul4X, hTM, hTL, hML_hi, hX_pos, hT2_nn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun ω => ‖_root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω‖)
    (fun ω => ‖_root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω‖)
  have hlog9_10 : (Real.log (4 * (X : ℝ))) ^ 9 ≤ (Real.log (4 * (X : ℝ))) ^ 10 :=
    pow_le_pow_right₀ hlog4X_ge1 (by norm_num)
  have hX_sq_id : (X : ℝ) ^ (1 - 4 * σ) * (X : ℝ) = ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hX_pos.le,
      show (1 - 2 * σ) * ((2 : ℕ) : ℝ) = (1 - 4 * σ) + 1 by push_cast; ring,
      Real.rpow_add hX_pos, Real.rpow_one]
  have hsq_final :
      (∑ ω ∈ S,
          ‖_root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω‖) ^ 2 ≤
        (768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) ^ 2 := by
    calc (∑ ω ∈ S,
            ‖_root_.RHTower.Sieve.dirPoly (2 * M) (typeIICellAlphaVec U X j σ η) ω‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * L) (typeIICellBetaVec V X k σ η) ω‖) ^ 2
        ≤ (48 * (Real.log (4 * (X : ℝ))) ^ 4 * (T + (M : ℝ)) * (M : ℝ) ^ (1 - 4 * σ)) *
            (768 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 5 * (T + (L : ℝ)) * (L : ℝ) ^ (1 - 4 * σ)) :=
          hcs.trans (mul_le_mul hmv_A hmv_B
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = (36864 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 9) *
            (((T + (M : ℝ)) * (T + (L : ℝ))) * ((M : ℝ) ^ (1 - 4 * σ) * (L : ℝ) ^ (1 - 4 * σ))) := by ring
      _ ≤ (36864 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 10) *
            ((4 * (X : ℝ) * B_amp ^ 2) * (4 * (X : ℝ) ^ (1 - 4 * σ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hlog9_10 (by positivity))
            (mul_le_mul hTML_le hML_14 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 589824 * (C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 10 *
            ((X : ℝ) ^ (1 - 4 * σ) * (X : ℝ)) * B_amp ^ 2 := by ring
      _ = (768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) ^ 2 := by
          rw [hX_sq_id]; ring
  have hB_nn : 0 ≤ B_amp := by dsimp only [B_amp]; positivity
  exact (abs_le_of_sq_le_sq' hsq_final (by positivity)).2

/-- **Bilinear Perron–Montgomery–Cauchy–Schwarz separated `L¹` sum bound on
`jetClearedDyadicTypeIIMode` (`0 < σ < 1 / 2`):**
across all `1 ≤ U`, `1 ≤ V`, `16 ≤ X`, `T ≥ 1`, and every `1`-separated `S : Finset ℝ` contained
in `[-T, T]`,
`∑_{ω ∈ S} ‖jetClearedDyadicTypeIIMode U V (2σ - iω) X‖ ≤ C_bilin (log(4 X))⁸ X^{1 - 2σ} (T / √X + √(T / U) + √(T / V) + 1) + |S| · C_perr (log(4 X))⁵ X^{-2σ}`. -/
theorem sum_norm_jetClearedDyadicTypeIIMode_finset_le_bilinear
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_bilin C_perr : ℝ, 0 < C_bilin ∧ 0 < C_perr ∧
      ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 16 ≤ X →
        ∀ {T : ℝ}, 1 ≤ T →
          ∀ (S : Finset ℝ),
            (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) →
            (∀ x ∈ S, |x| ≤ T) →
            (∑ ω ∈ S,
                ‖jetClearedDyadicTypeIIMode U V
                    (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) ≤
              C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) *
                (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) +
                  Real.sqrt (T / (V : ℝ)) + 1) +
              (S.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) := by
  obtain ⟨C_BV, hC_BV1, hprops⟩ := jetClearedDualFactor_properties
  have hdiv_bd : ∀ {V m : ℕ}, 1 ≤ V → 1 ≤ m →
      |jetClearedDualFactor V m| ≤ (C_BV + 1) * ((m.divisors.card : ℕ) : ℝ) :=
    fun hV hm => (hprops hV).2.2.1 hm
  set C_bilin : ℝ := 70000 * (C_BV + 1)
  set C_perr : ℝ := 1440 * (C_BV + 1)
  refine ⟨C_bilin, C_perr, by dsimp only [C_bilin]; positivity,
    by dsimp only [C_perr]; positivity, ?_⟩
  intro U V X hU1 hV1 hX16 T hT1 S hsep hmemT
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul hX16
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ 2 * T := fun x hx y hy =>
    (abs_sub _ _).trans ((add_le_add (hmemT x hx) (hmemT y hy)).trans_eq (by ring))
  set B_amp : ℝ :=
    T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) + Real.sqrt (T / (V : ℝ)) + 1
  have hB_nn : 0 ≤ B_amp := by dsimp only [B_amp]; positivity
  set c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  set T_P : ℝ := 4 * (X : ℝ) ^ 2
  set x₁ : ℝ := (X : ℝ) - 1 / 2
  set x₂ : ℝ := 2 * (X : ℝ) - 1 / 2
  have hcX_pos : 0 < c_X := by dsimp only [c_X]; positivity
  have hTP_pos : 0 < T_P := by dsimp only [T_P]; positivity
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; linarith
  let K_c : ℝ → ℂ := fun η =>
    ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
        (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)) /
      ((c_X : ℂ) + (η : ℂ) * Complex.I)
  have hK_cont_c : Continuous K_c := by
    have hden : ∀ η : ℝ, (c_X : ℂ) + (η : ℂ) * Complex.I ≠ 0 := fun η h => by
      have hre : ((c_X : ℂ) + (η : ℂ) * Complex.I).re = c_X := by simp
      rw [h, Complex.zero_re] at hre; linarith
    refine Continuous.div ?_ (by fun_prop) hden
    exact (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx₂_pos.ne'))).sub
      (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx₁_pos.ne')))
  have hcell_bound : ∀ jk ∈ activeTypeIICells U V X,
      (∑ ω ∈ S, ‖typeIICellVal U V X σ jk ω‖) ≤
        (7680 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) +
          (S.card : ℝ) * (160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ))) := by
    rintro ⟨j, k⟩ hjk
    obtain ⟨_, h4ML_gt, hML_lt, hU_lt2M, hV_lt2L⟩ := Finset.mem_filter.mp hjk
    dsimp only at h4ML_gt hML_lt hU_lt2M hV_lt2L
    have hcont_η : ∀ ω : ℝ, Continuous (fun η : ℝ =>
        ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
          ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖ * ‖K_c η‖) := by
      intro ω
      have hcA : Continuous (fun η : ℝ =>
          _root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω) := by
        unfold _root_.RHTower.Sieve.dirPoly
        refine continuous_finsetSum _ fun idx _ => ?_
        unfold typeIICellAlphaVec
        by_cases h : (idx : ℕ) + 1 ∈ typeIICellI U X j
        · simp only [if_pos h]; fun_prop
        · simp only [if_neg h]; exact continuous_const
      have hcB : Continuous (fun η : ℝ =>
          _root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω) := by
        unfold _root_.RHTower.Sieve.dirPoly
        refine continuous_finsetSum _ fun idx _ => ?_
        unfold typeIICellBetaVec
        by_cases h : (idx : ℕ) + 1 ∈ typeIICellJ V X k
        · simp only [if_pos h]; fun_prop
        · simp only [if_neg h]; exact continuous_const
      exact (hcA.norm.mul hcB.norm).mul hK_cont_c.norm
    have hsum_int :
        (∑ ω ∈ S,
            (1 / (2 * Real.pi)) *
              (∫ η in (-T_P)..T_P,
                ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
                  ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖ * ‖K_c η‖)) ≤
          7680 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 2 * σ) * B_amp := by
      rw [← Finset.mul_sum,
        ← intervalIntegral.integral_finsetSum (fun ω _ => (hcont_η ω).intervalIntegrable _ _)]
      have hpt_η : ∀ η ∈ Set.Icc (-T_P) T_P,
          (∑ ω ∈ S,
              ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
                ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖ * ‖K_c η‖) ≤
            (768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) *
              ‖K_c η‖ := by
        intro η _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (sum_dirPoly_prod_typeIICell_le hσ0 hσ1 hC_BV1 hT1 hdiv_bd
            hU1 hV1 hX16 h4ML_gt hML_lt hU_lt2M hV_lt2L S hsep hdiam η)
          (norm_nonneg _)
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_P ≤ T_P)
        ((continuous_finsetSum S fun ω _ => hcont_η ω).intervalIntegrable _ _)
        ((hK_cont_c.norm.const_mul _).intervalIntegrable _ _) hpt_η
      rw [intervalIntegral.integral_const_mul] at hm
      have hK_int := integral_perronDiffKernel_le hX16
      have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
      have hdiv_pi : (1 / (2 * Real.pi)) * (36 * Real.log (4 * (X : ℝ))) ≤
          6 * Real.log (4 * (X : ℝ)) := by
        calc (1 / (2 * Real.pi)) * (36 * Real.log (4 * (X : ℝ)))
            = (36 * Real.log (4 * (X : ℝ))) / (2 * Real.pi) := one_div_mul_eq_div _ _
          _ ≤ (36 * Real.log (4 * (X : ℝ))) / (2 * 3) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ = 6 * Real.log (4 * (X : ℝ)) := by ring
      calc (1 / (2 * Real.pi)) *
              (∫ η in (-T_P)..T_P, ∑ ω ∈ S,
                ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
                  ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖ * ‖K_c η‖)
          ≤ (1 / (2 * Real.pi)) *
              ((768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) *
                (36 * Real.log (4 * (X : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (hm.trans (mul_le_mul_of_nonneg_left hK_int (by positivity)))
              (by positivity)
        _ = (768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) *
              ((1 / (2 * Real.pi)) * (36 * Real.log (4 * (X : ℝ)))) := by ring
        _ ≤ (768 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) *
              (10 * Real.log (4 * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdiv_pi.trans (by linarith)) (by positivity)
        _ = 7680 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 2 * σ) * B_amp := by ring
    calc (∑ ω ∈ S, ‖typeIICellVal U V X σ (j, k) ω‖)
        ≤ (∑ ω ∈ S,
            (1 / (2 * Real.pi)) *
              (∫ η in (-T_P)..T_P,
                ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ j) (typeIICellAlphaVec U X j σ η) ω‖ *
                  ‖_root_.RHTower.Sieve.dirPoly (2 * 2 ^ k) (typeIICellBetaVec V X k σ η) ω‖ * ‖K_c η‖)) +
          (S.card : ℝ) * (160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ))) := by
          have h := Finset.sum_le_sum fun ω (_ : ω ∈ S) =>
            norm_typeIICellVal_le_perron (U := U) hσ0 hσ1 hC_BV1 hdiv_bd hV1 hX16 hML_lt ω
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
          exact h
      _ ≤ _ := add_le_add hsum_int le_rfl
  have hcells_card := card_activeTypeIICells_le U V hX16
  calc (∑ ω ∈ S,
          ‖jetClearedDyadicTypeIIMode U V (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖)
      ≤ ∑ ω ∈ S, ∑ jk ∈ activeTypeIICells U V X, ‖typeIICellVal U V X σ jk ω‖ :=
        Finset.sum_le_sum fun ω _ => by
          rw [jetClearedDyadicTypeIIMode_eq_sum_activeTypeIICells U hV1 hX1 σ ω]
          exact norm_sum_le _ _
    _ = ∑ jk ∈ activeTypeIICells U V X, ∑ ω ∈ S, ‖typeIICellVal U V X σ jk ω‖ := Finset.sum_comm
    _ ≤ ((activeTypeIICells U V X).card : ℝ) *
          ((7680 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) +
            (S.card : ℝ) * (160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ)))) := by
        refine (Finset.sum_le_sum hcell_bound).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (Real.log (4 * (X : ℝ))) ^ 2) *
          ((7680 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) +
            (S.card : ℝ) * (160 * (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(2 * σ)))) :=
        mul_le_mul_of_nonneg_right hcells_card (by positivity)
    _ ≤ C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) * B_amp +
          (S.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) := by
        dsimp only [C_bilin, C_perr]
        have hfac : 0 ≤ (C_BV + 1) * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) * B_amp := by
          positivity
        nlinarith

/-- **Bilinear large-values cardinality bound on `jetClearedDyadicTypeIIMode` (`0 < σ < 1 / 2`):**
for any `1`-separated `S : Finset ℝ` in `[-T, T]` (`T ≥ 1`) where
`‖jetClearedDyadicTypeIIMode U V (2σ - iω) X‖ ≥ K X^{1 - 2σ - α}`, once the Perron truncation
floor satisfies `C_perr (log(4 X))⁵ X^{-2σ} ≤ (K / 2) X^{1 - 2σ - α}`,
`|S| ≤ (2 C_bilin / K) (log(4 X))⁸ (T X^{α - 1/2} + √(T / U) X^α + √(T / V) X^α + X^α)`. -/
theorem card_largeValues_jetClearedDyadicTypeIIMode_le_bilinear
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_bilin C_perr : ℝ, 0 < C_bilin ∧ 0 < C_perr ∧
      ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 16 ≤ X →
        ∀ {T K α : ℝ}, 1 ≤ T → 0 < K → 0 ≤ α → α < 1 →
          C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) ≤
            (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) →
          ∀ (S : Finset ℝ),
            (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) →
            (∀ x ∈ S, |x| ≤ T) →
            (∀ ω ∈ S,
              K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
                ‖jetClearedDyadicTypeIIMode U V
                    (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) →
            (S.card : ℝ) ≤
              (2 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
                (T * (X : ℝ) ^ (α - 1 / 2) +
                  Real.sqrt (T / (U : ℝ)) * (X : ℝ) ^ α +
                  Real.sqrt (T / (V : ℝ)) * (X : ℝ) ^ α +
                  (X : ℝ) ^ α) := by
  obtain ⟨C_bilin, C_perr, hCb, hCp, hsum_bd⟩ :=
    sum_norm_jetClearedDyadicTypeIIMode_finset_le_bilinear hσ0 hσ1
  refine ⟨C_bilin, C_perr, hCb, hCp, ?_⟩
  intro U V X hU1 hV1 hX16 T K α hT1 hK _ _ hperr_le S hsep hmemT hlarge
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : (S.card : ℝ) * (K * (X : ℝ) ^ (1 - 2 * σ - α)) ≤
      ∑ ω ∈ S, ‖jetClearedDyadicTypeIIMode U V (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ := by
    calc (S.card : ℝ) * (K * (X : ℝ) ^ (1 - 2 * σ - α))
        = ∑ _ω ∈ S, K * (X : ℝ) ^ (1 - 2 * σ - α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlarge
  have hhi := hsum_bd hU1 hV1 hX16 hT1 S hsep hmemT
  have hperr_S :
      (S.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) ≤
        (S.card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) := by
    rw [show (S.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) =
        (S.card : ℝ) * (C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ))) by ring]
    exact mul_le_mul_of_nonneg_left hperr_le (Nat.cast_nonneg _)
  have hhalf_le :
      (S.card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ≤
        C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) *
          (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) +
            Real.sqrt (T / (V : ℝ)) + 1) := by
    linarith
  have hdenom_pos : 0 < (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by positivity
  rw [← le_div_iff₀ hdenom_pos] at hhalf_le
  refine hhalf_le.trans (le_of_eq ?_)
  have hrpow_div : (X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (1 - 2 * σ - α) = (X : ℝ) ^ α := by
    rw [← Real.rpow_sub hX_pos]; congr 1; ring
  have hsqrt_div : (X : ℝ) ^ α / Real.sqrt (X : ℝ) = (X : ℝ) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hX_pos]
  calc (C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) *
          (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) + Real.sqrt (T / (V : ℝ)) + 1)) /
        ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α))
      = (2 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
          (((X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (1 - 2 * σ - α)) *
            (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) + Real.sqrt (T / (V : ℝ)) + 1)) := by
          field_simp [hK.ne', (Real.rpow_pos_of_pos hX_pos _).ne']
    _ = (2 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
          (T * ((X : ℝ) ^ α / Real.sqrt (X : ℝ)) +
            Real.sqrt (T / (U : ℝ)) * (X : ℝ) ^ α +
            Real.sqrt (T / (V : ℝ)) * (X : ℝ) ^ α +
            (X : ℝ) ^ α) := by rw [hrpow_div]; ring
    _ = _ := by rw [hsqrt_div]

/-! ### Part 3: Sub-`X^{2α}` Sparse-Resonance Phase Diagram for Pure Type-II and Full `D_Λ - S_dyad` -/

private lemma tendsto_log_pow_div_rpow_zero (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ m / (X : ℝ) ^ δ) atTop (𝓝 0) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero]
    exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have h4_top : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have hbase := ((isLittleO_log_rpow_atTop (div_pos hδ hm_pos)).tendsto_div_nhds_zero.comp h4_top).pow m
    rw [zero_pow hm0] at hbase
    have hmul := hbase.const_mul ((4 : ℝ) ^ δ)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / (m : ℝ))) m,
      ← Real.rpow_mul (by positivity : 0 ≤ 4 * (X : ℝ)), div_mul_cancel₀ δ hm_pos.ne',
      Real.mul_rpow (by norm_num) hX_pos.le]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) δ).ne',
      (Real.rpow_pos_of_pos hX_pos δ).ne']

/-- **Pure Type-II sub-`X^{2α}` and all-`α` sublinear-bandwidth sparse resonance:**
for any fixed `u > 0, v > 0` (`U_X = max 1 ⌊X^u⌋₊`, `V_X = max 1 ⌊X^v⌋₊`), `0 < σ < 1 / 2`,
`K > 0`, `0 < α < 1 / 2`, `0 ≤ θ ≤ 1`, and any family of `1`-separated sets `S X ⊆ [-X^θ, X^θ]`
on which `‖jetClearedDyadicTypeIIMode U_X V_X (2σ - iω) X‖ ≥ K X^{1 - 2σ - α}`:
1. whenever `max α (2α - min u v) < θ`, `(S X).card / X^θ → 0` as `X → ∞`;
2. whenever `θ < min (1 / 2 + α) (min u v + 2α)`, `(S X).card / X^{2α} → 0` as `X → ∞`. -/
theorem tendsto_zero_largeValues_typeII_bilinear
    {σ u v K α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (hK : 0 < K)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (S : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ X : ℕ, ∀ x ∈ S X, |x| ≤ (X : ℝ) ^ θ)
    (hlarge : ∀ X : ℕ, 16 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      ∀ ω ∈ S X,
        K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖jetClearedDyadicTypeIIMode U_X V_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    (max α (2 * α - min u v) < θ →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0)) ∧
    (θ < min (1 / 2 + α) (min u v + 2 * α) →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (2 * α)) atTop (𝓝 0)) := by
  obtain ⟨C_bilin, C_perr, hCb, hCp, hcard_bd⟩ :=
    card_largeValues_jetClearedDyadicTypeIIMode_le_bilinear hσ0 hσ1
  -- Establish eventual upper bound `(S X).card ≤ (4 C_bilin / K) (log(4 X))⁸ (X^{θ - 1/2 + α} + X^{(θ - u)/2 + α} + X^{(θ - v)/2 + α} + X^α)`.
  have hev_card : ∀ᶠ X : ℕ in atTop,
      ((S X).card : ℝ) ≤
        (4 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
          ((X : ℝ) ^ (θ - 1 / 2 + α) + (X : ℝ) ^ ((θ - u) / 2 + α) +
            (X : ℝ) ^ ((θ - v) / 2 + α) + (X : ℝ) ^ α) := by
    have hperr_lim := (tendsto_log_pow_div_rpow_zero 5 (by linarith : 0 < 1 - α)).const_mul C_perr
    rw [mul_zero] at hperr_lim
    have hu_top : Tendsto (fun X : ℕ => (X : ℝ) ^ u) atTop atTop :=
      (tendsto_rpow_atTop hu0).comp tendsto_natCast_atTop_atTop
    have hv_top : Tendsto (fun X : ℕ => (X : ℝ) ^ v) atTop atTop :=
      (tendsto_rpow_atTop hv0).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 16,
      hu_top.eventually_ge_atTop 2,
      hv_top.eventually_ge_atTop 2,
      hperr_lim.eventually (Iic_mem_nhds (by positivity : 0 < K / 2))]
      with X hX16 hXu2 hXv2 hperr_small
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hperr_cond :
        C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) ≤
          (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      have hsplit : (X : ℝ) ^ (-(2 * σ)) =
          (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α) := by
        rw [← Real.rpow_sub hX_pos]; congr 1; ring
      rw [hsplit, show C_perr * (Real.log (4 * (X : ℝ))) ^ 5 *
          ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α)) =
        (C_perr * ((Real.log (4 * (X : ℝ))) ^ 5 / (X : ℝ) ^ (1 - α))) *
          (X : ℝ) ^ (1 - 2 * σ - α) by ring]
      exact mul_le_mul_of_nonneg_right hperr_small (Real.rpow_nonneg hX_pos.le _)
    have hbd := hcard_bd (le_max_left 1 _) (le_max_left 1 _) hX16
      (Real.one_le_rpow hX_ge1 hθ0) hK hα0.le (by linarith) hperr_cond
      (S X) (hsep X) (hmem X) (hlarge X hX16)
    have hU_ge : (X : ℝ) ^ u / 2 ≤ (U_X : ℝ) := by
      have h1 : (X : ℝ) ^ u - 1 < (⌊(X : ℝ) ^ u⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (U_X : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
      linarith
    have hV_ge : (X : ℝ) ^ v / 2 ≤ (V_X : ℝ) := by
      have h1 : (X : ℝ) ^ v - 1 < (⌊(X : ℝ) ^ v⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (⌊(X : ℝ) ^ v⌋₊ : ℝ) ≤ (V_X : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
      linarith
    have hsqrt_U : Real.sqrt ((X : ℝ) ^ θ / (U_X : ℝ)) ≤ 2 * (X : ℝ) ^ ((θ - u) / 2) := by
      have hdiv_le : (X : ℝ) ^ θ / (U_X : ℝ) ≤ 2 * (X : ℝ) ^ (θ - u) := by
        calc (X : ℝ) ^ θ / (U_X : ℝ)
            ≤ (X : ℝ) ^ θ / ((X : ℝ) ^ u / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hU_ge
          _ = 2 * ((X : ℝ) ^ θ / (X : ℝ) ^ u) := by ring
          _ = 2 * (X : ℝ) ^ (θ - u) := by rw [← Real.rpow_sub hX_pos]
      calc Real.sqrt ((X : ℝ) ^ θ / (U_X : ℝ))
          ≤ Real.sqrt (4 * (X : ℝ) ^ (θ - u)) :=
            Real.sqrt_le_sqrt (hdiv_le.trans (by
              have : 0 ≤ (X : ℝ) ^ (θ - u) := Real.rpow_nonneg hX_pos.le _
              linarith))
        _ = 2 * (X : ℝ) ^ ((θ - u) / 2) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
              Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
            congr 2; ring
    have hsqrt_V : Real.sqrt ((X : ℝ) ^ θ / (V_X : ℝ)) ≤ 2 * (X : ℝ) ^ ((θ - v) / 2) := by
      have hdiv_le : (X : ℝ) ^ θ / (V_X : ℝ) ≤ 2 * (X : ℝ) ^ (θ - v) := by
        calc (X : ℝ) ^ θ / (V_X : ℝ)
            ≤ (X : ℝ) ^ θ / ((X : ℝ) ^ v / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hV_ge
          _ = 2 * ((X : ℝ) ^ θ / (X : ℝ) ^ v) := by ring
          _ = 2 * (X : ℝ) ^ (θ - v) := by rw [← Real.rpow_sub hX_pos]
      calc Real.sqrt ((X : ℝ) ^ θ / (V_X : ℝ))
          ≤ Real.sqrt (4 * (X : ℝ) ^ (θ - v)) :=
            Real.sqrt_le_sqrt (hdiv_le.trans (by
              have : 0 ≤ (X : ℝ) ^ (θ - v) := Real.rpow_nonneg hX_pos.le _
              linarith))
        _ = 2 * (X : ℝ) ^ ((θ - v) / 2) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
              Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
            congr 2; ring
    refine hbd.trans ?_
    have h1 : (X : ℝ) ^ θ * (X : ℝ) ^ (α - 1 / 2) = (X : ℝ) ^ (θ - 1 / 2 + α) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have h2 : (X : ℝ) ^ ((θ - u) / 2) * (X : ℝ) ^ α = (X : ℝ) ^ ((θ - u) / 2 + α) := by
      rw [← Real.rpow_add hX_pos]
    have h3 : (X : ℝ) ^ ((θ - v) / 2) * (X : ℝ) ^ α = (X : ℝ) ^ ((θ - v) / 2 + α) := by
      rw [← Real.rpow_add hX_pos]
    have hC_nn : 0 ≤ (2 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 := by
      have : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by linarith)
      positivity
    have hU_mul := mul_le_mul_of_nonneg_right hsqrt_U (Real.rpow_nonneg hX_pos.le α)
    have hV_mul := mul_le_mul_of_nonneg_right hsqrt_V (Real.rpow_nonneg hX_pos.le α)
    rw [mul_assoc, h2] at hU_mul
    rw [mul_assoc, h3] at hV_mul
    rw [h1]
    have hinner :
        (X : ℝ) ^ (θ - 1 / 2 + α) + Real.sqrt ((X : ℝ) ^ θ / (U_X : ℝ)) * (X : ℝ) ^ α +
            Real.sqrt ((X : ℝ) ^ θ / (V_X : ℝ)) * (X : ℝ) ^ α + (X : ℝ) ^ α ≤
          2 * ((X : ℝ) ^ (θ - 1 / 2 + α) + (X : ℝ) ^ ((θ - u) / 2 + α) +
            (X : ℝ) ^ ((θ - v) / 2 + α) + (X : ℝ) ^ α) := by
      have : 0 ≤ (X : ℝ) ^ (θ - 1 / 2 + α) := Real.rpow_nonneg hX_pos.le _
      have : 0 ≤ (X : ℝ) ^ α := Real.rpow_nonneg hX_pos.le _
      linarith
    calc (2 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
            ((X : ℝ) ^ (θ - 1 / 2 + α) + Real.sqrt ((X : ℝ) ^ θ / (U_X : ℝ)) * (X : ℝ) ^ α +
              Real.sqrt ((X : ℝ) ^ θ / (V_X : ℝ)) * (X : ℝ) ^ α + (X : ℝ) ^ α)
        ≤ (2 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
            (2 * ((X : ℝ) ^ (θ - 1 / 2 + α) + (X : ℝ) ^ ((θ - u) / 2 + α) +
              (X : ℝ) ^ ((θ - v) / 2 + α) + (X : ℝ) ^ α)) :=
          mul_le_mul_of_nonneg_left hinner hC_nn
      _ = _ := by ring
  -- Deduce both asymptotic limits by squeezing against `tendsto_log_pow_div_rpow_zero 8`.
  have hsqueeze_exp : ∀ {γ : ℝ},
      0 < γ - (θ - 1 / 2 + α) →
      0 < γ - ((θ - u) / 2 + α) →
      0 < γ - ((θ - v) / 2 + α) →
      0 < γ - α →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ γ) atTop (𝓝 0) := by
    intro γ h1 h2 h3 h4
    have hl1 := tendsto_log_pow_div_rpow_zero 8 h1
    have hl2 := tendsto_log_pow_div_rpow_zero 8 h2
    have hl3 := tendsto_log_pow_div_rpow_zero 8 h3
    have hl4 := tendsto_log_pow_div_rpow_zero 8 h4
    have hmaj := (((hl1.add hl2).add hl3).add hl4).const_mul (4 * C_bilin / K)
    simp only [add_zero, mul_zero] at hmaj
    refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hmaj
    filter_upwards [eventually_ge_atTop 1, hev_card] with X hX1 hcard
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    refine (div_le_div_of_nonneg_right hcard (Real.rpow_nonneg hX_pos.le γ)).trans (le_of_eq ?_)
    have hrw : ∀ a : ℝ, (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ a / (X : ℝ) ^ γ =
        (Real.log (4 * (X : ℝ))) ^ 8 / (X : ℝ) ^ (γ - a) := fun a => by
      rw [mul_div_assoc, ← Real.rpow_sub hX_pos,
        show a - γ = -(γ - a) by ring, Real.rpow_neg hX_pos.le, div_eq_mul_inv]
    calc ((4 * C_bilin / K) * (Real.log (4 * (X : ℝ))) ^ 8 *
            ((X : ℝ) ^ (θ - 1 / 2 + α) + (X : ℝ) ^ ((θ - u) / 2 + α) +
              (X : ℝ) ^ ((θ - v) / 2 + α) + (X : ℝ) ^ α)) / (X : ℝ) ^ γ
        = (4 * C_bilin / K) *
            ((Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (θ - 1 / 2 + α) / (X : ℝ) ^ γ +
              (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ ((θ - u) / 2 + α) / (X : ℝ) ^ γ +
              (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ ((θ - v) / 2 + α) / (X : ℝ) ^ γ +
              (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ α / (X : ℝ) ^ γ) := by ring
      _ = _ := by rw [hrw, hrw, hrw, hrw]
  refine ⟨fun hθ_gt => ?_, fun hθ_lt => ?_⟩
  · obtain ⟨hα_θ, h2α_θ⟩ := max_lt_iff.mp hθ_gt
    have hu_min : min u v ≤ u := min_le_left u v
    have hv_min : min u v ≤ v := min_le_right u v
    exact hsqueeze_exp (by linarith) (by linarith) (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := lt_min_iff.mp hθ_lt
    have hu_min : min u v ≤ u := min_le_left u v
    have hv_min : min u v ≤ v := min_le_right u v
    exact hsqueeze_exp (by linarith) (by linarith) (by linarith) (by linarith)

private lemma card_oneSeparated_le_diam {S : Finset ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ x ∈ S, |x| ≤ R) :
    (S.card : ℝ) ≤ 2 * R + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := ⟨S.card - 1, by have := Finset.card_pos.mpr hne; omega⟩
    have hgap := _root_.RHTower.Sieve.sepEnum_gap hm hsep
    have hmono : ∀ r : ℕ,
        _root_.RHTower.Sieve.sepEnum S hm 1 0 + (r : ℝ) ≤
          _root_.RHTower.Sieve.sepEnum S hm 1 r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hgap r
        push_cast; linarith
    have hlo_mem := _root_.RHTower.Sieve.sepEnum_mem hm 1 (Nat.zero_le m)
    have hhi_mem := _root_.RHTower.Sieve.sepEnum_mem hm 1 (le_rfl : m ≤ m)
    have hdiff :
        _root_.RHTower.Sieve.sepEnum S hm 1 m - _root_.RHTower.Sieve.sepEnum S hm 1 0 ≤ 2 * R := by
      have h1 := (abs_le.mp (hmem _ hhi_mem)).2
      have h2 := (abs_le.mp (hmem _ hlo_mem)).1
      linarith
    have hm_le : (m : ℝ) ≤ 2 * R := by linarith [hmono m]
    rw [hm]; push_cast; linarith

/-- **Full-mode (`D_Λ - S_dyad`) `ζ`-free sub-`2α` sparse resonance across `max α (4α - 1) < θ ≤ 1`:**
proved unconditionally without `riemannZeta`, `zeroReSup`, or PNT, for **every** `0 < σ < 1 / 2`,
`K > 0`, `0 < α < 1 / 2`, and **every** `max α (4α - 1) < θ ≤ 1` (strictly below `2α` for all
`0 < α < 1 / 2`, halving `2α` to `α` across `0 < α ≤ 1 / 3`), any family of `1`-separated sets
`S X ⊆ [-X^θ, X^θ]` on which `‖D_Λ(2σ - iω, X) - S_dyad(2σ - iω, X)‖ ≥ K X^{1 - 2σ - α}`
satisfies `(S X).card / X^θ → 0` as `X → ∞`. -/
theorem tendsto_zero_largeValues_fullMode_sub_two_alpha
    {σ K α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hK : 0 < K)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ_lo : max α (4 * α - 1) < θ) (hθ1 : θ ≤ 1)
    (S : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ X : ℕ, ∀ x ∈ S X, |x| ≤ (X : ℝ) ^ θ)
    (hlarge : ∀ X : ℕ, 16 ≤ X →
      ∀ ω ∈ S X,
        K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le hα0 ((le_max_left _ _).trans hθ_lo.le)
  by_cases hsuper : 2 * α < θ
  · -- Super-critical regime `2α < θ ≤ 1`: direct `ζ`-free 1D discrete Montgomery–Vaughan on `D_Λ`.
    have hα_lt_θ : α < θ := by linarith
    let S_low (X : ℕ) : Finset ℝ := (S X).filter (fun ω => |ω| ≤ (8 / K) * (X : ℝ) ^ α)
    let S_high (X : ℕ) : Finset ℝ := (S X).filter (fun ω => ¬(|ω| ≤ (8 / K) * (X : ℝ) ^ α))
    have hcard_split : ∀ X : ℕ, ((S X).card : ℝ) = ((S_low X).card : ℝ) + ((S_high X).card : ℝ) := by
      intro X
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S X)
        (fun ω => |ω| ≤ (8 / K) * (X : ℝ) ^ α)).symm
    have hlow_zero : Tendsto (fun X : ℕ => ((S_low X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
      have hm1 : Tendsto (fun X : ℕ => (16 / K) * (X : ℝ) ^ (α - θ) + (X : ℝ) ^ (-θ)) atTop (𝓝 0) := by
        have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < θ - α)).comp
          tendsto_natCast_atTop_atTop).const_mul (16 / K)
        have h2 := (tendsto_rpow_neg_atTop hθ_pos).comp tendsto_natCast_atTop_atTop
        have hsum := h1.add h2
        simp only [mul_zero, add_zero] at hsum
        exact hsum.congr' (by
          filter_upwards [eventually_ge_atTop 1] with X _
          dsimp only [Function.comp_apply]
          rw [show -(θ - α) = α - θ by ring])
      refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hm1
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hc := card_oneSeparated_le_diam (by positivity : 0 ≤ (8 / K) * (X : ℝ) ^ α)
        (fun x hx y hy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        (fun x hx => (Finset.mem_filter.mp hx).2)
      refine (div_le_div_of_nonneg_right hc (Real.rpow_nonneg hX_pos.le θ)).trans (le_of_eq ?_)
      rw [add_div, mul_div_assoc, show (2 : ℝ) * ((8 / K) * (X : ℝ) ^ α / (X : ℝ) ^ θ) =
        (16 / K) * ((X : ℝ) ^ α / (X : ℝ) ^ θ) by ring,
        ← Real.rpow_sub hX_pos, one_div, ← Real.rpow_neg hX_pos.le]
    have hhigh_zero : Tendsto (fun X : ℕ => ((S_high X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
      have hm1 := tendsto_log_pow_div_rpow_zero 4 (by linarith : 0 < 1 - 2 * α)
      have hm2 := tendsto_log_pow_div_rpow_zero 4 (by linarith : 0 < θ - 2 * α)
      have hmaj := (hm1.add hm2).const_mul (192 / K ^ 2)
      simp only [add_zero, mul_zero] at hmaj
      refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hmaj
      filter_upwards [eventually_ge_atTop 16] with X hX16
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul hX16
      -- On `S_high X`, `‖S_dyad‖ ≤ (K / 2) X^{1 - 2σ - α}`, so `‖D_Λ‖ ≥ (K / 2) X^{1 - 2σ - α}`.
      let γ_X (idx : Fin (2 * X)) : ℂ :=
        let n := (idx : ℕ) + 1
        if X ≤ n ∧ n < 2 * X then
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ)
        else 0
      have hD_eq : ∀ ω : ℝ,
          CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X =
            _root_.RHTower.Sieve.dirPoly (2 * X) γ_X ω := by
        intro ω
        unfold CriticalBorn.dyadicVonMangoldtMode _root_.RHTower.Sieve.dirPoly
        dsimp only [γ_X]
        symm
        trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * X) => X ≤ (idx : ℕ) + 1 ∧ (idx : ℕ) + 1 < 2 * X),
          ((ArithmeticFunction.vonMangoldt ((idx : ℕ) + 1) *
              (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) *
            Complex.exp (((ω * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          split_ifs with h <;> [rfl; rw [zero_mul]]
        · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
            (fun n => if h : n - 1 < 2 * X then ⟨n - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro idx hidx; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hidx).2
          · intro n hn
            obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
            have hlt : n - 1 < 2 * X := by omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [dif_pos hlt]; rw [Nat.sub_add_cancel (by omega)]
            exact ⟨hn_lo, hn_hi⟩
          · intro idx _
            have hlt : (idx : ℕ) + 1 - 1 < 2 * X := by have := idx.isLt; omega
            simp only [dif_pos hlt]; ext; dsimp only; omega
          · intro n hn
            obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
            have hlt : n - 1 < 2 * X := by omega
            simp only [dif_pos hlt]; exact Nat.sub_add_cancel (by omega)
          · intro idx _
            set n := (idx : ℕ) + 1
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            have hnc_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
            rw [show (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) =
                (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) *
                  Complex.exp (((ω * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) by
              rw [← Complex.ofReal_natCast n,
                Complex.cpow_def_of_ne_zero hnc_ne, ← Complex.ofReal_log hn_pos.le,
                Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
              congr 1; push_cast; ring]
            dsimp only [n]; push_cast; ring
      have hD_large : ∀ ω ∈ S_high X,
          (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖_root_.RHTower.Sieve.dirPoly (2 * X) γ_X ω‖ := by
        intro ω hω
        obtain ⟨hω_S, hω_gt⟩ := Finset.mem_filter.mp hω
        replace hω_gt : (8 / K) * (X : ℝ) ^ α < |ω| := not_le.mp hω_gt
        have hfull := hlarge X hX16 ω hω_S
        set s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
        have hS_dyad_le : ‖CriticalBorn.dyadicSmoothMode s₀ X‖ ≤ (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          unfold CriticalBorn.dyadicSmoothMode
          rw [norm_div]
          have hre1 : (1 - s₀).re = 1 - 2 * σ := by simp [s₀]
          have him1 : |(1 - s₀).im| = |ω| := by simp [s₀]
          have hden_ge : |ω| ≤ ‖1 - s₀‖ := by rw [← him1]; exact Complex.abs_im_le_norm _
          have hnum_le : ‖((2 : ℂ) ^ (1 - s₀) - 1) * (X : ℂ) ^ (1 - s₀)‖ ≤
              3 * (X : ℝ) ^ (1 - 2 * σ) := by
            rw [norm_mul, ← Complex.ofReal_natCast X,
              Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre1]
            have h2c : ‖(2 : ℂ) ^ (1 - s₀) - 1‖ ≤ 3 := by
              have htri := norm_sub_le ((2 : ℂ) ^ (1 - s₀)) (1 : ℂ)
              have h2_norm : ‖(2 : ℂ) ^ (1 - s₀)‖ = (2 : ℝ) ^ (1 - 2 * σ) := by
                rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
                  Complex.norm_cpow_eq_rpow_re_of_pos two_pos, hre1]
              rw [h2_norm, norm_one] at htri
              have h2_le : (2 : ℝ) ^ (1 - 2 * σ) ≤ 2 :=
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
              linarith
            exact mul_le_mul_of_nonneg_right h2c (Real.rpow_nonneg hX_pos.le _)
          calc ‖((2 : ℂ) ^ (1 - s₀) - 1) * (X : ℂ) ^ (1 - s₀)‖ / ‖1 - s₀‖
              ≤ (3 * (X : ℝ) ^ (1 - 2 * σ)) / ((8 / K) * (X : ℝ) ^ α) :=
                div_le_div₀ (by positivity) hnum_le (by positivity) (hω_gt.le.trans hden_ge)
            _ = (3 / 8) * K * ((X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ α) := by
                rw [div_mul_eq_div_div, div_div_eq_mul_div]; ring
            _ = (3 / 8) * K * (X : ℝ) ^ (1 - 2 * σ - α) := by rw [← Real.rpow_sub hX_pos]
            _ ≤ (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
                have : 0 ≤ K * (X : ℝ) ^ (1 - 2 * σ - α) := by positivity
                linarith
        rw [← hD_eq ω]
        have htri := norm_sub_le (CriticalBorn.dyadicVonMangoldtMode s₀ X)
          (CriticalBorn.dyadicSmoothMode s₀ X)
        -- Wait: `norm_sub_le` is `‖a - b‖ ≤ ‖a‖ + ‖b‖`!
        linarith
      -- Apply `sum_normSq_dirPoly_finset_le` to `γ_X` on `S_high X`.
      have hmv := _root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le (2 * X) (by omega) γ_X
        (W := 2 * (X : ℝ) ^ θ) (by positivity)
        (fun (x : ℝ) (hx : x ∈ S_high X) (y : ℝ) (hy : y ∈ S_high X) =>
          hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        (fun (x : ℝ) (hx : x ∈ S_high X) (y : ℝ) (hy : y ∈ S_high X) => by
          have h1 := hmem X x (Finset.mem_filter.mp hx).1
          have h2 := hmem X y (Finset.mem_filter.mp hy).1
          calc |x - y| ≤ |x| + |y| := abs_sub _ _
            _ ≤ (X : ℝ) ^ θ + (X : ℝ) ^ θ := add_le_add h1 h2
            _ = 2 * (X : ℝ) ^ θ := by ring)
      have henergy_γ :
          (∑ idx : Fin (2 * X), ‖γ_X idx‖ ^ 2) ≤
            (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 - 4 * σ) := by
        calc (∑ idx : Fin (2 * X), ‖γ_X idx‖ ^ 2)
            ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * X) =>
                X ≤ (idx : ℕ) + 1 ∧ (idx : ℕ) + 1 < 2 * X),
                (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun idx _ => ?_
              dsimp only [γ_X]
              by_cases h : X ≤ (idx : ℕ) + 1 ∧ (idx : ℕ) + 1 < 2 * X
              · rw [if_pos h, if_pos h, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
                have hn_le4X : (((idx : ℕ) + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
                  have : (idx : ℕ) + 1 ≤ 4 * X := by omega
                  exact_mod_cast this
                have hvm := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
                  (ArithmeticFunction.vonMangoldt_le_log.trans
                    (Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) hn_le4X)) 2
                have hrp : ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ))) ^ 2 ≤ (X : ℝ) ^ (-(4 * σ)) := by
                  have h1 := Real.rpow_le_rpow_of_nonpos (z := -(2 * σ)) hX_pos (Nat.cast_le.mpr h.1) (by linarith)
                  have h2 := pow_le_pow_left₀ (by positivity) h1 2
                  rwa [← Real.rpow_natCast ((X : ℝ) ^ (-(2 * σ))) 2,
                    ← Real.rpow_mul hX_pos.le,
                    show -(2 * σ) * ((2 : ℕ) : ℝ) = -(4 * σ) by push_cast; ring] at h2
                exact mul_le_mul hvm hrp (sq_nonneg _) (by positivity)
              · rw [if_neg h, if_neg h, norm_zero, zero_pow two_ne_zero]
          _ ≤ (X : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_fin_two_mul_ge_le X))
                (by positivity)
          _ = (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 - 4 * σ) := by
              have : (X : ℝ) * (X : ℝ) ^ (-(4 * σ)) = (X : ℝ) ^ (1 - 4 * σ) := by
                rw [show (1 : ℝ) - 4 * σ = 1 + -(4 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
              calc (X : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ)))
                  = (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) * (X : ℝ) ^ (-(4 * σ))) := by ring
                _ = _ := by rw [this]
      have hwin_X :
          (2 * (X : ℝ) ^ θ + 1 + 4 * ((2 * X : ℕ) : ℝ) * (1 + Real.log ((2 * X : ℕ) : ℝ))) *
            (1 + 2 * Real.log ((2 * X : ℕ) : ℝ)) ≤
          48 * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (X : ℝ)) := by
        have hT_ge1 : 1 ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_ge1 hθ_pos.le
        have hlog2X : Real.log ((2 * X : ℕ) : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith)
        have hlog_nn : 0 ≤ Real.log ((2 * X : ℕ) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
        have h1 : 2 * (X : ℝ) ^ θ + 1 + 4 * ((2 * X : ℕ) : ℝ) * (1 + Real.log ((2 * X : ℕ) : ℝ)) ≤
            16 * Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ θ + (X : ℝ)) := by
          push_cast at hlog2X hlog_nn ⊢
          have h1a : 4 * (2 * (X : ℝ)) * (1 + Real.log (2 * (X : ℝ))) ≤
              (8 * (X : ℝ)) * (2 * Real.log (4 * (X : ℝ))) := by
            rw [show (4 : ℝ) * (2 * (X : ℝ)) = 8 * (X : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith only [hlog2X, hlog4X_ge2]) (by positivity)
          have h1b : 2 * (X : ℝ) ^ θ + 1 ≤ 16 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ θ := by
            nlinarith only [hT_ge1, hlog4X_ge2]
          linarith only [h1a, h1b]
        have h2 : 1 + 2 * Real.log ((2 * X : ℕ) : ℝ) ≤ 3 * Real.log (4 * (X : ℝ)) := by linarith
        calc _ ≤ (16 * Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ θ + (X : ℝ))) *
                  (3 * Real.log (4 * (X : ℝ))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := by ring
      have hlo_sq :
          ((S_high X).card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 ≤
            ∑ ω ∈ S_high X, ‖_root_.RHTower.Sieve.dirPoly (2 * X) γ_X ω‖ ^ 2 := by
        calc ((S_high X).card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2
            = ∑ _ω ∈ S_high X, ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun ω hω => pow_le_pow_left₀ (by positivity) (hD_large ω hω) 2
      have htot_sq := hlo_sq.trans (hmv.trans (mul_le_mul hwin_X henergy_γ
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
      have hden_pos : 0 < ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 * (X : ℝ) ^ θ := by positivity
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos θ)]
      have hmul_θ := mul_le_mul_of_nonneg_right htot_sq (le_of_lt (inv_pos.mpr hden_pos))
      have hlhs_simp :
          (((S_high X).card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2) *
            (((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 * (X : ℝ) ^ θ)⁻¹ =
          ((S_high X).card : ℝ) / (X : ℝ) ^ θ := by
        have hne1 : ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 ≠ 0 := by positivity
        have hne2 : (X : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hX_pos θ).ne'
        field_simp [hne1, hne2]
      have hrhs_simp :
          ((48 * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (X : ℝ))) *
            ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 - 4 * σ))) *
            (((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 * (X : ℝ) ^ θ)⁻¹ =
          (192 / K ^ 2) * ((Real.log (4 * (X : ℝ))) ^ 4 / (X : ℝ) ^ (1 - 2 * α) +
            (Real.log (4 * (X : ℝ))) ^ 4 / (X : ℝ) ^ (θ - 2 * α)) := by
        have hpow_sq : ((X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 = (X : ℝ) ^ (2 - 4 * σ - 2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
        have hp1 : (X : ℝ) ^ θ * (X : ℝ) ^ (1 - 4 * σ) /
            ((X : ℝ) ^ (2 - 4 * σ - 2 * α) * (X : ℝ) ^ θ) = 1 / (X : ℝ) ^ (1 - 2 * α) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos,
            one_div, ← Real.rpow_neg hX_pos.le]
          congr 1; ring
        have hp2 : (X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) /
            ((X : ℝ) ^ (2 - 4 * σ - 2 * α) * (X : ℝ) ^ θ) = 1 / (X : ℝ) ^ (θ - 2 * α) := by
          have hnum : (X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) = (X : ℝ) ^ (2 - 4 * σ) := by
            rw [show (2 : ℝ) - 4 * σ = 1 + (1 - 4 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
          rw [hnum, ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos,
            one_div, ← Real.rpow_neg hX_pos.le]
          congr 1; ring
        rw [mul_pow, hpow_sq]
        have hk_ne : K ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
        calc ((48 * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (X : ℝ))) *
              ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 - 4 * σ))) *
              ((K / 2) ^ 2 * (X : ℝ) ^ (2 - 4 * σ - 2 * α) * (X : ℝ) ^ θ)⁻¹
            = (192 / K ^ 2) * (Real.log (4 * (X : ℝ))) ^ 4 *
                (((X : ℝ) ^ θ * (X : ℝ) ^ (1 - 4 * σ)) /
                  ((X : ℝ) ^ (2 - 4 * σ - 2 * α) * (X : ℝ) ^ θ) +
                ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ)) /
                  ((X : ℝ) ^ (2 - 4 * σ - 2 * α) * (X : ℝ) ^ θ)) := by
              field_simp [hk_ne, (Real.rpow_pos_of_pos hX_pos _).ne',
                (Real.rpow_pos_of_pos hX_pos θ).ne']; ring
          _ = _ := by rw [hp1, hp2]; ring
      rw [hlhs_simp, hrhs_simp] at hmul_θ
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos θ)).mp hmul_θ
    have hadd := hlow_zero.add hhigh_zero
    rw [add_zero] at hadd
    exact hadd.congr fun X => by rw [← add_div, ← hcard_split X]
  · -- Sub-`2α` regime `max α (4α - 1) < θ ≤ 2α < 1`: optimize symmetric Vaughan cutoffs `u = v`.
    have hθ_le_2α : θ ≤ 2 * α := not_lt.mp hsuper
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt hθ_le_2α (by linarith)
    obtain ⟨hα_lt_θ, h4α_lt_θ⟩ := max_lt_iff.mp hθ_lo
    have h5α_lt_2θ : 5 * α - 1 < 2 * θ := by linarith
    have hgap_open : max (0 : ℝ) (2 * α - θ) < (1 / 2) * min (1 - α) (1 - θ) := by
      rw [max_lt_iff, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    set u : ℝ := (1 / 2) * (max (0 : ℝ) (2 * α - θ) + (1 / 2) * min (1 - α) (1 - θ))
    have hu0 : 0 < u := by
      have : 0 ≤ max (0 : ℝ) (2 * α - θ) := le_max_left _ _
      dsimp only [u]; linarith
    have h2u_lt_1α : 2 * u < 1 - α := by
      have hm : min (1 - α) (1 - θ) ≤ 1 - α := min_le_left _ _
      dsimp only [u]; linarith
    have h2u_lt_1θ : 2 * u < 1 - θ := by
      have hm : min (1 - α) (1 - θ) ≤ 1 - θ := min_le_right _ _
      dsimp only [u]; linarith
    have h2α_sub_u : 2 * α - u < θ := by
      have hm : 2 * α - θ ≤ max (0 : ℝ) (2 * α - θ) := le_max_right _ _
      dsimp only [u]; linarith
    obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
      norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
    -- Show eventually that `256 U_X² ≤ X`, `X^θ ≤ (π / 24) X / U_X²`, `U_X < X`, and Type-I error `≤ (K / 2) X^{1 - 2σ - α}`.
    have hev_typeII : ∀ᶠ X : ℕ in atTop,
        16 ≤ X ∧
        ∀ ω ∈ S X,
          (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
            ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ u⌋₊)
                (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ := by
      have hu_top : Tendsto (fun X : ℕ => (X : ℝ) ^ u) atTop atTop :=
        (tendsto_rpow_atTop hu0).comp tendsto_natCast_atTop_atTop
      have hkl_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - θ - 2 * u)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      have h256_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - 2 * u)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      have hI_lim := (tendsto_log_pow_div_rpow_zero 3 (by linarith : 0 < 1 - α - 2 * u)).const_mul C_opt
      rw [mul_zero] at hI_lim
      filter_upwards [eventually_ge_atTop 16,
        hu_top.eventually_ge_atTop 1,
        h256_top.eventually_ge_atTop 256,
        hkl_top.eventually_ge_atTop (24 / Real.pi),
        hI_lim.eventually (Iic_mem_nhds (by positivity : 0 < K / 2))]
        with X hX16 hXu1 hX256 hXkl hI_small
      refine ⟨hX16, fun ω hω => ?_⟩
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
        dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le hXu1 (Nat.floor_le (by positivity))
      have hU2_le : ((U_X * U_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 * u) := by
        rw [Nat.cast_mul, show (2 : ℝ) * u = u + u by ring, Real.rpow_add hX_pos]
        exact mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
      have h256_nat : 256 * U_X * U_X ≤ X := by
        have hr : (((256 * U_X * U_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
          calc (((256 * U_X * U_X : ℕ) : ℝ))
              = 256 * ((U_X * U_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (1 - 2 * u) * (X : ℝ) ^ (2 * u) :=
                mul_le_mul hX256 hU2_le (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
            _ = (X : ℝ) := Real.rpow_one _
        exact Nat.cast_le.mp hr
      have hUX_lt : U_X < X := by
        have : 1 ≤ U_X := le_max_left 1 _
        nlinarith
      have hω_kl : |-ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * U_X : ℕ) : ℝ)) := by
        rw [abs_neg]
        refine (hmem X ω hω).trans ?_
        have hU2_pos : (0 : ℝ) < ((U_X * U_X : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
        calc (X : ℝ) ^ θ
            ≤ (X : ℝ) ^ θ * ((Real.pi / 24) * (X : ℝ) ^ (1 - θ - 2 * u)) := by
              have h1 : (1 : ℝ) ≤ (Real.pi / 24) * (X : ℝ) ^ (1 - θ - 2 * u) := by
                have hpi := Real.pi_pos
                have hm := mul_le_mul_of_nonneg_left hXkl (by positivity : 0 ≤ Real.pi / 24)
                have hid : (Real.pi / 24) * (24 / Real.pi) = 1 := by field_simp [hpi.ne']
                rwa [hid] at hm
              exact le_mul_of_one_le_right (Real.rpow_nonneg hX_pos.le _) h1
          _ = (Real.pi / 24) * ((X : ℝ) / (X : ℝ) ^ (2 * u)) := by
              have hid_pow : (X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ - 2 * u) = (X : ℝ) / (X : ℝ) ^ (2 * u) := by
                rw [← Real.rpow_add hX_pos,
                  show θ + (1 - θ - 2 * u) = (1 : ℝ) - 2 * u by ring,
                  Real.rpow_sub hX_pos, Real.rpow_one]
              calc (X : ℝ) ^ θ * ((Real.pi / 24) * (X : ℝ) ^ (1 - θ - 2 * u))
                  = (Real.pi / 24) * ((X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ - 2 * u)) := by ring
                _ = (Real.pi / 24) * ((X : ℝ) / (X : ℝ) ^ (2 * u)) := by rw [hid_pow]
          _ ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * U_X : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hX_pos.le hU2_pos hU2_le) (by positivity)
      have htypeI_le :
          ‖jetClearedDyadicTypeIMode U_X U_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
              CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ ≤
            (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        have hrew_s : ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I =
            ((2 * σ : ℝ) : ℂ) + ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew_s]
        refine (hCopt (-ω) (le_max_left 1 _) (le_max_left 1 _) h256_nat hω_kl).trans ?_
        have hlog_nn : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
          have : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
          have : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by linarith)
          positivity
        calc C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * ((U_X * U_X : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
            ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (2 * u) * (X : ℝ) ^ (-(2 * σ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU2_le (by positivity))
                (Real.rpow_nonneg hX_pos.le _)
          _ = (C_opt * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ (1 - α - 2 * u))) *
                (X : ℝ) ^ (1 - 2 * σ - α) := by
              have : (X : ℝ) ^ (2 * u) * (X : ℝ) ^ (-(2 * σ)) =
                  (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α - 2 * u) := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
              rw [mul_assoc (C_opt * _), this]; ring
          _ ≤ (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hI_small (Real.rpow_nonneg hX_pos.le _)
      have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X
        (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)
      have hfull := hlarge X hX16 ω hω
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode U_X U_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X)
        (jetClearedDyadicTypeIIMode U_X U_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X)
      have heq_sum :
          (jetClearedDyadicTypeIMode U_X U_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
              CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X) +
            jetClearedDyadicTypeIIMode U_X U_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X =
          CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X := by
        rw [hdecomp]; ring
      rw [heq_sum] at htri
      linarith
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev_typeII
    let S' (X : ℕ) : Finset ℝ := if X₀ ≤ X then S X else ∅
    have hlim_S' := (tendsto_zero_largeValues_typeII_bilinear hσ0 hσ1 hu0 hu0
      (by positivity : 0 < K / 2) hα0 hα_half hθ_pos.le hθ1 S'
      (fun X x hx y hy => by
        dsimp only [S'] at hx hy
        split_ifs at hx hy with hge
        · exact hsep X x hx y hy
        · simp at hx)
      (fun X x hx => by
        dsimp only [S'] at hx
        split_ifs at hx with hge
        · exact hmem X x hx
        · simp at hx)
      (fun X _ ω hω => by
        dsimp only [S'] at hω
        split_ifs at hω with hge
        · exact (hX₀ X hge).2 ω hω
        · simp at hω)).1
      (by rw [min_self]; exact max_lt hα_lt_θ h2α_sub_u)
    refine hlim_S'.congr' ?_
    filter_upwards [eventually_ge_atTop X₀] with X hXge
    dsimp only [S']
    rw [if_pos hXge]

#print axioms smoothPart_mul_roughPart_and_unique
#print axioms jetClearedDualFactor_eq_neg_zeta_mul_smoothPart
#print axioms jetClearedDyadicTypeIIMode_eq_rough_sub_smoothHeadedSheets
#print axioms sum_norm_jetClearedDyadicTypeIIMode_finset_le_bilinear
#print axioms card_largeValues_jetClearedDyadicTypeIIMode_le_bilinear
#print axioms tendsto_zero_largeValues_typeII_bilinear
#print axioms tendsto_zero_largeValues_fullMode_sub_two_alpha

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
