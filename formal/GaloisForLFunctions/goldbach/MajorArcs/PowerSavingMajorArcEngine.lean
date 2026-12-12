import GaloisForLFunctions.RHTower.VonKochChebyshevBound
import GaloisForLFunctions.PrimeExponentialSums.DyadicPrimeSums

/-!
# Analytic engine for power-saving Prime Number Theorem and signed polynomial major arcs

Given a uniform zero-free half-plane `Re s ≤ 139987 / 160000` (`< 7 / 8`) for `ξ` and primitive
nonprincipal Dirichlet `L`-functions, short-window explicit formulas yield:

* `abs_chebyshevPsi_sub_le_of_stage2` and `abs_chebyshevTheta_sub_le_of_stage2`:
  `|ψ(x) - x| ≤ 800 (A + 2) x^(139987/160000) (log x)^2` and
  `|θ(x) - x| ≤ 802 (A + 2) x^(139987/160000) (log x)^2` for `x ≥ 2^32`.
* `exists_norm_sum_twistedVM_le_of_stage2`: modulus-independent threshold `N₀` giving
  `‖∑_{N < n ≤ t} χ(n) Λ(n)‖ ≤ (7 + log M) N^(49/50)` for all `M ≥ 1`, primitive `χ ≠ 1`,
  and `N ≤ t ≤ 2N`.
* `norm_sum_addPhase_sub_moebius_le` and `exists_norm_sum_primeLog_majorArc_sub_le_of_stage2`:
  retaining the exact signed Ramanujan coefficient `μ(q) / φ(q)` and reducing the prime oscillation
  to the geometric sum `∑_{N < n ≤ Q} e(nθ)` up to `q (8 + log q) N^(49/50) (1 + 2π |θ| N)`.
-/

namespace GaloisForLFunctions.Goldbach.MajorArcs

open Complex Finset Filter ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.EntireZeroDivisor
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.ShortIntervalPrimesInProgressions
open scoped BigOperators Topology

noncomputable section
set_option autoImplicit false

/-- The zero-free abscissa `139987 / 160000 < 7 / 8`. -/
def stage2Exponent : ℝ := 139987 / 160000

/-! ## Unconditional cosine-weight comparison and Von Koch engine at `139987 / 160000` -/

/-- Upper comparison `(‖ρ‖ ‖1 - ρ‖)⁻¹ ≤ 2 w_q` on `XiZeroCopy` (uses only `|γ_q| > 4`). -/
theorem inv_norm_mul_one_sub_le_two_cosWeight (q : RHTower.XiZeroCopy) :
    1 / (‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖) ≤ 2 * RHTower.cosWeight q := by
  have hγ4 : 4 < |RHTower.zeroOrdinate q| := RHTower.four_lt_abs_zeroOrdinate q
  have h1 : |RHTower.zeroOrdinate q| ≤ ‖(q.1 : ℂ)‖ := RHTower.abs_zeroOrdinate_le_norm q
  have h2 : |RHTower.zeroOrdinate q| ≤ ‖1 - (q.1 : ℂ)‖ := by
    have := Complex.abs_im_le_norm (1 - (q.1 : ℂ))
    simpa only [RHTower.zeroOrdinate, Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using this
  have hsq : RHTower.zeroOrdinate q ^ (2 : ℕ) ≤ ‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ := by
    rw [← sq_abs (RHTower.zeroOrdinate q), sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have h16 : (16 : ℝ) < RHTower.zeroOrdinate q ^ (2 : ℕ) := by
    rw [← sq_abs (RHTower.zeroOrdinate q)]
    nlinarith only [hγ4]
  have hpos : 0 < ‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ := by linarith only [h16, hsq]
  rw [RHTower.cosWeight, mul_one_div, div_le_div_iff₀ hpos (by positivity)]
  linarith only [h16, hsq]

/-- Unconditional summability of `cosWeight` via comparison with `‖1 / (ρ(1 - ρ))‖`. -/
theorem summable_cosWeight_unconditional : Summable RHTower.cosWeight := by
  refine Summable.of_nonneg_of_le (fun q => (RHTower.cosWeight_pos q).le) (fun q => ?_)
    (RHTower.summable_norm_inv_mul_one_sub.mul_left 2)
  rw [RHTower.norm_inv_mul_one_sub_eq, RHTower.cosWeight, mul_one_div]
  have hγ4 : 4 < |RHTower.zeroOrdinate q| := RHTower.four_lt_abs_zeroOrdinate q
  have hre0 := RHTower.xiZeroCopy_re_pos q
  have hre1 := RHTower.xiZeroCopy_re_lt_one q
  have hn1 : ‖(q.1 : ℂ)‖ ≤ 1 + |RHTower.zeroOrdinate q| := by
    refine (Complex.norm_le_abs_re_add_abs_im (q.1 : ℂ)).trans ?_
    rw [abs_of_pos hre0]
    simp only [RHTower.zeroOrdinate]
    linarith only [hre1]
  have hn2 : ‖1 - (q.1 : ℂ)‖ ≤ 1 + |RHTower.zeroOrdinate q| := by
    refine (Complex.norm_le_abs_re_add_abs_im (1 - (q.1 : ℂ))).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
    rw [abs_of_pos (by linarith only [hre1])]
    simp only [RHTower.zeroOrdinate]
    linarith only [hre0]
  have hprod : ‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ ≤ (1 + |RHTower.zeroOrdinate q|) ^ 2 := by
    rw [sq]
    exact mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
  have hpos : 0 < ‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ :=
    mul_pos (norm_pos_iff.mpr (RHTower.xiZeroCopy_ne_zero q))
      (norm_pos_iff.mpr (RHTower.xiZeroCopy_one_sub_ne_zero q))
  rw [div_le_div_iff₀ (by positivity) hpos]
  have hquad : (1 + |RHTower.zeroOrdinate q|) ^ 2 ≤
      2 * (1 / 4 + RHTower.zeroOrdinate q ^ (2 : ℕ)) := by
    rw [← sq_abs (RHTower.zeroOrdinate q)]
    nlinarith only [hγ4]
  linarith only [hprod, hquad]

private lemma rpow_sub_one_le_two_mul_stage2 {x a β : ℝ} (hx : 2 ≤ x) (hxa : x / 2 ≤ a)
    (hβ0 : 0 < β) (hβσ : β ≤ stage2Exponent) :
    a ^ (β - 1) ≤ 2 * x ^ (stage2Exponent - 1) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hβ1 : β < 1 := lt_of_le_of_lt hβσ (by unfold stage2Exponent; norm_num)
  have h1a : a ^ (β - 1) ≤ (x / 2) ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith only [hx]) hxa (by linarith only [hβ1])
  have h2a : (x / 2) ^ (β - 1) = ((1 : ℝ) / 2) ^ (β - 1) * x ^ (β - 1) := by
    rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (by linarith only [hx]), one_div]
  have hhalf : ((1 : ℝ) / 2) ^ (β - 1) ≤ 2 := by
    rw [show ((1 : ℝ) / 2) ^ (β - 1) = (2 : ℝ) ^ (1 - β) by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf]
    calc
      (2 : ℝ) ^ (1 - β) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hβ0])
      _ = 2 := Real.rpow_one 2
  have hxσ : x ^ (β - 1) ≤ x ^ (stage2Exponent - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hβσ])
  rw [h2a] at h1a
  exact h1a.trans (mul_le_mul hhalf hxσ (Real.rpow_nonneg (by linarith only [hx]) _) (by norm_num))

/-- Head bound on `lagWindowZeroTerm` for `x / 2 ≤ a ≤ x` under `Re ρ ≤ σ₀`. -/
theorem norm_lagWindowZeroTerm_le_head_of_re_le {x a h : ℝ} (hx : 2 ≤ x) (hxa : x / 2 ≤ a)
    (hax : a ≤ x) (hh : 0 < h) (q : RHTower.XiZeroCopy)
    (hβσ : ((q.1 : ℂ)).re ≤ stage2Exponent) :
    ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + h)‖ ≤
      x ^ stage2Exponent / |RHTower.zeroOrdinate q| + 2 * h * x ^ (stage2Exponent - 1) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have ha0 : 0 < a := by linarith only [hx, hxa]
  have hβ0 := RHTower.xiZeroCopy_re_pos q
  have hβ1 := RHTower.xiZeroCopy_re_lt_one q
  have h1 := RHTower.norm_mul_lagWindowZeroTerm_add_cpow_le ha0 le_rfl
    (by linarith only [hh] : a < a + h) hβ0 hβ1
  rw [add_sub_cancel_left] at h1
  have hcpow : ‖(a : ℂ) ^ (q.1 : ℂ)‖ ≤ x ^ stage2Exponent := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha0]
    exact (Real.rpow_le_rpow ha0.le hax hβ0.le).trans (Real.rpow_le_rpow_of_exponent_le hx1 hβσ)
  have hapow := rpow_sub_one_le_two_mul_stage2 hx hxa hβ0 hβσ
  have hγ4 : 4 < |RHTower.zeroOrdinate q| := RHTower.four_lt_abs_zeroOrdinate q
  have hρn : |RHTower.zeroOrdinate q| ≤ ‖(q.1 : ℂ)‖ := RHTower.abs_zeroOrdinate_le_norm q
  have hρ0 : 0 < ‖(q.1 : ℂ)‖ := by linarith only [hγ4, hρn]
  have h2 : ‖(q.1 : ℂ)‖ * ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + h)‖ ≤
      ‖(q.1 : ℂ)‖ * (2 * h * x ^ (stage2Exponent - 1)) + x ^ stage2Exponent := by
    rw [← norm_mul]
    have htri := norm_sub_le
      ((q.1 : ℂ) * RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + h) + (a : ℂ) ^ (q.1 : ℂ))
      ((a : ℂ) ^ (q.1 : ℂ))
    rw [add_sub_cancel_right] at htri
    have hmul : ‖(q.1 : ℂ)‖ * h * a ^ (((q.1 : ℂ)).re - 1) ≤
        ‖(q.1 : ℂ)‖ * (2 * h * x ^ (stage2Exponent - 1)) := by
      have hpos : 0 ≤ ‖(q.1 : ℂ)‖ * h := mul_nonneg hρ0.le hh.le
      calc
        ‖(q.1 : ℂ)‖ * h * a ^ (((q.1 : ℂ)).re - 1)
          ≤ (‖(q.1 : ℂ)‖ * h) * (2 * x ^ (stage2Exponent - 1)) :=
            mul_le_mul_of_nonneg_left hapow hpos
        _ = ‖(q.1 : ℂ)‖ * (2 * h * x ^ (stage2Exponent - 1)) := by ring
    linarith only [htri, h1, hcpow, hmul]
  have h3 : ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + h)‖ ≤
      x ^ stage2Exponent / ‖(q.1 : ℂ)‖ + 2 * h * x ^ (stage2Exponent - 1) := by
    rw [← mul_le_mul_iff_of_pos_left hρ0]
    have hρne : ‖(q.1 : ℂ)‖ ≠ 0 := hρ0.ne'
    have e : ‖(q.1 : ℂ)‖ * (x ^ stage2Exponent / ‖(q.1 : ℂ)‖ + 2 * h * x ^ (stage2Exponent - 1)) =
        ‖(q.1 : ℂ)‖ * (2 * h * x ^ (stage2Exponent - 1)) + x ^ stage2Exponent := by
      rw [mul_add, mul_div_cancel₀ _ hρne, add_comm]
    rw [e]
    exact h2
  have h4 : x ^ stage2Exponent / ‖(q.1 : ℂ)‖ ≤ x ^ stage2Exponent / |RHTower.zeroOrdinate q| :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith only [hx]) _)
      (by linarith only [hγ4]) hρn
  linarith only [h3, h4]

/-- Tail bound on `lagWindowZeroTerm` for `x / 2 ≤ a ≤ x` and `h ≤ a` under `Re ρ ≤ σ₀`. -/
theorem norm_lagWindowZeroTerm_le_tail_of_re_le {x a h : ℝ} (hx : 2 ≤ x) (hxa : x / 2 ≤ a)
    (hax : a ≤ x) (hh : 0 < h) (hha : h ≤ a) (q : RHTower.XiZeroCopy)
    (hβσ : ((q.1 : ℂ)).re ≤ stage2Exponent) :
    ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + h)‖ ≤
      16 * x ^ (stage2Exponent + 1) / h * RHTower.cosWeight q := by
  have ha0 : 0 < a := by linarith only [hx, hxa]
  have hβ0 := RHTower.xiZeroCopy_re_pos q
  have hβ1 := RHTower.xiZeroCopy_re_lt_one q
  have hapow := rpow_sub_one_le_two_mul_stage2 hx hxa hβ0 hβσ
  have hbpow : (a + h) ^ (((q.1 : ℂ)).re - 1) ≤ a ^ (((q.1 : ℂ)).re - 1) :=
    Real.rpow_le_rpow_of_nonpos ha0 (by linarith only [hh]) (by linarith only [hβ1])
  have h1 := RHTower.norm_lagWindowZeroTerm_le ha0 (by linarith only [hh] : a < a + h) (q.1 : ℂ)
  have hw : 1 / a - 1 / (a + h) = h / (a * (a + h)) := by
    have ha_ne : a ≠ 0 := ha0.ne'
    have hb_ne : a + h ≠ 0 := (by linarith only [ha0, hh] : 0 < a + h).ne'
    field_simp
    ring
  have hinv := inv_norm_mul_one_sub_le_two_cosWeight q
  have hprod_le : a * (a + h) ≤ 2 * x ^ 2 := by nlinarith only [ha0, hax, hha]
  have hxpow_eq : x ^ (stage2Exponent - 1) * x ^ 2 = x ^ (stage2Exponent + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_add (by linarith only [hx] : 0 < x)]
    exact congrArg (fun u : ℝ => x ^ u) (by ring)
  have hN0 : 0 < ‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ :=
    mul_pos (norm_pos_iff.mpr (RHTower.xiZeroCopy_ne_zero q))
      (norm_pos_iff.mpr (RHTower.xiZeroCopy_one_sub_ne_zero q))
  have hrw : (a ^ (((q.1 : ℂ)).re - 1) + (a + h) ^ (((q.1 : ℂ)).re - 1)) /
        (‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ * (1 / a - 1 / (a + h))) =
      (a ^ (((q.1 : ℂ)).re - 1) + (a + h) ^ (((q.1 : ℂ)).re - 1)) *
        (1 / (‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖)) * ((a * (a + h)) / h) := by
    rw [hw]
    have ha_ne : a ≠ 0 := ha0.ne'
    have hb_ne : a + h ≠ 0 := (by linarith only [ha0, hh] : 0 < a + h).ne'
    have hh_ne : h ≠ 0 := hh.ne'
    have hN_ne : ‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖ ≠ 0 := hN0.ne'
    field_simp
  calc
    ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + h)‖
      ≤ (a ^ (((q.1 : ℂ)).re - 1) + (a + h) ^ (((q.1 : ℂ)).re - 1)) *
          (1 / (‖(q.1 : ℂ)‖ * ‖1 - (q.1 : ℂ)‖)) * ((a * (a + h)) / h) := by
        rw [← hrw]; exact h1
    _ ≤ (4 * x ^ (stage2Exponent - 1)) * (2 * RHTower.cosWeight q) * ((2 * x ^ 2) / h) := by
        have hnum : a ^ (((q.1 : ℂ)).re - 1) + (a + h) ^ (((q.1 : ℂ)).re - 1) ≤
            4 * x ^ (stage2Exponent - 1) := by linarith only [hapow, hbpow]
        have hquot : (a * (a + h)) / h ≤ (2 * x ^ 2) / h :=
          div_le_div_of_nonneg_right hprod_le hh.le
        have hcw0 : 0 ≤ 2 * RHTower.cosWeight q := mul_nonneg (by norm_num) (RHTower.cosWeight_pos q).le
        exact mul_le_mul (mul_le_mul hnum hinv (by positivity) (by positivity)) hquot
          (by positivity) (by positivity)
    _ = 16 * (x ^ (stage2Exponent - 1) * x ^ 2) / h * RHTower.cosWeight q := by ring
    _ = 16 * x ^ (stage2Exponent + 1) / h * RHTower.cosWeight q := by rw [hxpow_eq]

private lemma stage2_scale_bounds {x : ℝ} (hx : (4294967296 : ℝ) ≤ x) :
    16 ≤ x ^ (1 - stage2Exponent) ∧
      16 ≤ x ^ stage2Exponent ∧
      x ^ stage2Exponent * x ^ (1 - stage2Exponent) = x ∧
      x ^ stage2Exponent ≤ x / 16 ∧
      x ^ (1 - stage2Exponent) ≤ x / 16 := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have h16_pow : (16 : ℝ) = (4294967296 : ℝ) ^ (1 / 8 : ℝ) := by
    have h32 : (4294967296 : ℝ) = (2 : ℝ) ^ (32 : ℕ) := by norm_num
    rw [h32, ← Real.rpow_natCast 2 32, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hS16 : 16 ≤ x ^ (1 - stage2Exponent) := by
    rw [h16_pow]
    exact (Real.rpow_le_rpow (by norm_num) hx (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold stage2Exponent; norm_num))
  have hh16 : 16 ≤ x ^ stage2Exponent :=
    hS16.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold stage2Exponent; norm_num))
  have hhS : x ^ stage2Exponent * x ^ (1 - stage2Exponent) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hh_le : x ^ stage2Exponent ≤ x / 16 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 0 ≤ x ^ stage2Exponent := Real.rpow_nonneg hx0.le _
    nlinarith only [hS16, hhS, this]
  have hS_le : x ^ (1 - stage2Exponent) ≤ x / 16 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 0 ≤ x ^ (1 - stage2Exponent) := Real.rpow_nonneg hx0.le _
    nlinarith only [hh16, hhS, this]
  exact ⟨hS16, hh16, hhS, hh_le, hS_le⟩

/-- Total zero sum over one window `[a, a + x^σ₀]` under `∀ q, Re q ≤ σ₀`. -/
theorem tsum_norm_lagWindowZeroTerm_le_of_re_le
    (hre_all : ∀ q : RHTower.XiZeroCopy, ((q.1 : ℂ)).re ≤ stage2Exponent)
    {x a : ℝ} (hx : (4294967296 : ℝ) ≤ x) (hxa : x / 2 ≤ a) (hax : a ≤ x) :
    ∑' q : RHTower.XiZeroCopy, ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ ≤
      x ^ stage2Exponent *
        (20 * (RHTower.xiLineTwoLogDerivConstant + Real.log x) * (1 + Real.log x) +
          80 * (RHTower.xiLineTwoLogDerivConstant + Real.log x) +
          640 * (RHTower.xiLineTwoLogDerivConstant + 1 + Real.log x)) := by
  classical
  obtain ⟨hS16, hh16, hhS, hh_le, hS_le⟩ := stage2_scale_bounds hx
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have ha1 : 1 ≤ a := by linarith only [hx, hxa]
  have hh0 : 0 < x ^ stage2Exponent := by linarith only [hh16]
  have hS4 : 4 ≤ x ^ (1 - stage2Exponent) := by linarith only [hS16]
  have hha : x ^ stage2Exponent ≤ a := by linarith only [hh_le, hxa, hx]
  have hfs : Summable (fun q : RHTower.XiZeroCopy =>
      ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖) :=
    RHTower.summable_norm_lagWindowZeroTerm ha1 (by linarith only [hh0])
  have hs1 : Summable (fun q : RHTower.XiZeroCopy =>
      if |RHTower.zeroOrdinate q| ≤ x ^ (1 - stage2Exponent)
      then ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> simp [norm_nonneg _])
      (fun q => by split_ifs <;> simp [norm_nonneg _]) hfs
  have hs2 : Summable (fun q : RHTower.XiZeroCopy =>
      if x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q|
      then ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> simp [norm_nonneg _])
      (fun q => by split_ifs <;> simp [norm_nonneg _]) hfs
  have htsum : (∑' q : RHTower.XiZeroCopy,
      ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖) =
      (∑' q : RHTower.XiZeroCopy,
        if |RHTower.zeroOrdinate q| ≤ x ^ (1 - stage2Exponent)
        then ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ else 0) +
      (∑' q : RHTower.XiZeroCopy,
        if x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q|
        then ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ else 0) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun q => ?_
    by_cases hq : |RHTower.zeroOrdinate q| ≤ x ^ (1 - stage2Exponent)
    · rw [if_pos hq, if_neg (not_lt.mpr hq), add_zero]
    · rw [if_neg hq, if_pos (not_le.mp hq), zero_add]
  have hhead : (∑' q : RHTower.XiZeroCopy,
      if |RHTower.zeroOrdinate q| ≤ x ^ (1 - stage2Exponent)
      then ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ else 0) =
      ∑ q ∈ RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent)),
        ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ := by
    rw [tsum_eq_sum (s := RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent))) (fun q hq => by
      rw [if_neg]; intro hmem; exact hq (RHTower.mem_xiCopiesBelow.mpr hmem))]
    exact Finset.sum_congr rfl fun q hq => if_pos (RHTower.mem_xiCopiesBelow.mp hq)
  have hhead_le : ∑ q ∈ RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent)),
      ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ ≤
      x ^ stage2Exponent *
        ∑ q ∈ RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent)), 1 / |RHTower.zeroOrdinate q| +
      ((RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent))).card : ℝ) *
        (2 * x ^ stage2Exponent * x ^ (stage2Exponent - 1)) := by
    calc
      ∑ q ∈ RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent)),
          ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖
        ≤ ∑ q ∈ RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent)),
            (x ^ stage2Exponent / |RHTower.zeroOrdinate q| +
              2 * x ^ stage2Exponent * x ^ (stage2Exponent - 1)) :=
          Finset.sum_le_sum fun q _ =>
            norm_lagWindowZeroTerm_le_head_of_re_le hx2 hxa hax hh0 q (hre_all q)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun q _ => by rw [mul_one_div]
  have hwt : Summable (fun q : RHTower.XiZeroCopy =>
      if x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q| then RHTower.cosWeight q else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> simp [(RHTower.cosWeight_pos q).le])
      (fun q => by split_ifs <;> simp [(RHTower.cosWeight_pos q).le])
      summable_cosWeight_unconditional
  have htail_le : (∑' q : RHTower.XiZeroCopy,
      if x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q|
      then ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) a (a + x ^ stage2Exponent)‖ else 0) ≤
      (16 * x ^ (stage2Exponent + 1) / x ^ stage2Exponent) *
        (40 * (RHTower.xiLineTwoLogDerivConstant + 1 +
          Real.log (x ^ (1 - stage2Exponent) + 4)) / x ^ (1 - stage2Exponent)) := by
    calc
      _ ≤ ∑' q : RHTower.XiZeroCopy, (16 * x ^ (stage2Exponent + 1) / x ^ stage2Exponent) *
            (if x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q|
             then RHTower.cosWeight q else 0) := by
          refine hs2.tsum_le_tsum (fun q => ?_) (hwt.mul_left _)
          by_cases hq : x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q|
          · rw [if_pos hq, if_pos hq]
            exact norm_lagWindowZeroTerm_le_tail_of_re_le hx2 hxa hax hh0 hha q (hre_all q)
          · rw [if_neg hq, if_neg hq, mul_zero]
      _ = (16 * x ^ (stage2Exponent + 1) / x ^ stage2Exponent) *
            ∑' q : RHTower.XiZeroCopy,
              if x ^ (1 - stage2Exponent) < |RHTower.zeroOrdinate q|
              then RHTower.cosWeight q else 0 := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (RHTower.tsum_cosWeight_tail_le hS4) (by positivity)
  have hl6 : Real.log (x ^ (1 - stage2Exponent) + 6) ≤ Real.log x :=
    Real.log_le_log (by linarith only [hS16]) (by linarith only [hS_le, hx])
  have hl4 : Real.log (x ^ (1 - stage2Exponent) + 4) ≤ Real.log x :=
    Real.log_le_log (by linarith only [hS16]) (by linarith only [hS_le, hx])
  have hl1 : Real.log (x ^ (1 - stage2Exponent) + 1) ≤ Real.log x :=
    Real.log_le_log (by linarith only [hS16]) (by linarith only [hS_le, hx])
  have hA0 := RHTower.xiLineTwoLogDerivConstant_nonneg
  have hinv := RHTower.sum_xiCopiesBelow_inv_abs_le (by linarith only [hS16] : 0 ≤ x ^ (1 - stage2Exponent))
  have hcard := RHTower.card_xiCopiesBelow_le_log (by linarith only [hS16] : 0 ≤ x ^ (1 - stage2Exponent))
  have hxS_cancel : x ^ (stage2Exponent - 1) * x ^ (1 - stage2Exponent) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hx_plus_one : x ^ (stage2Exponent + 1) = x ^ stage2Exponent * x := by
    rw [Real.rpow_add hx0, Real.rpow_one]
  have h1 : x ^ stage2Exponent *
      ∑ q ∈ RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent)), 1 / |RHTower.zeroOrdinate q| ≤
      x ^ stage2Exponent *
        (20 * (RHTower.xiLineTwoLogDerivConstant + Real.log x) * (1 + Real.log x)) := by
    refine mul_le_mul_of_nonneg_left (hinv.trans ?_) hh0.le
    have hlog1 : 0 ≤ 1 + Real.log (x ^ (1 - stage2Exponent) + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ x ^ (1 - stage2Exponent) + 1 by linarith only [hS16])
      linarith only [this]
    have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
    exact mul_le_mul (by linarith only [hl6]) (by linarith only [hl1]) hlog1
      (by linarith only [hA0, hlx0])
  have h2 : ((RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent))).card : ℝ) *
      (2 * x ^ stage2Exponent * x ^ (stage2Exponent - 1)) ≤
      x ^ stage2Exponent * (80 * (RHTower.xiLineTwoLogDerivConstant + Real.log x)) := by
    have hc' : ((RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent))).card : ℝ) ≤
        40 * x ^ (1 - stage2Exponent) * (RHTower.xiLineTwoLogDerivConstant + Real.log x) := by
      have h0 : 0 ≤ RHTower.xiLineTwoLogDerivConstant + Real.log (x ^ (1 - stage2Exponent) + 6) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ x ^ (1 - stage2Exponent) + 6 by linarith only [hS16])
        linarith only [hA0, this]
      have h2S0 : 0 ≤ 20 * (2 * x ^ (1 - stage2Exponent)) := by linarith only [hS16]
      calc
        _ ≤ 20 * (x ^ (1 - stage2Exponent) + 1) *
              (RHTower.xiLineTwoLogDerivConstant + Real.log (x ^ (1 - stage2Exponent) + 6)) := hcard
        _ ≤ 20 * (2 * x ^ (1 - stage2Exponent)) *
              (RHTower.xiLineTwoLogDerivConstant + Real.log x) :=
            mul_le_mul (by linarith only [hS16]) (by linarith only [hl6]) h0 h2S0
        _ = 40 * x ^ (1 - stage2Exponent) * (RHTower.xiLineTwoLogDerivConstant + Real.log x) := by ring
    calc
      ((RHTower.xiCopiesBelow (x ^ (1 - stage2Exponent))).card : ℝ) *
          (2 * x ^ stage2Exponent * x ^ (stage2Exponent - 1))
        ≤ (40 * x ^ (1 - stage2Exponent) * (RHTower.xiLineTwoLogDerivConstant + Real.log x)) *
            (2 * x ^ stage2Exponent * x ^ (stage2Exponent - 1)) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = x ^ stage2Exponent * (80 * (RHTower.xiLineTwoLogDerivConstant + Real.log x)) *
            (x ^ (stage2Exponent - 1) * x ^ (1 - stage2Exponent)) := by ring
      _ = x ^ stage2Exponent * (80 * (RHTower.xiLineTwoLogDerivConstant + Real.log x)) := by
          rw [hxS_cancel, mul_one]
  have h3 : (16 * x ^ (stage2Exponent + 1) / x ^ stage2Exponent) *
      (40 * (RHTower.xiLineTwoLogDerivConstant + 1 +
        Real.log (x ^ (1 - stage2Exponent) + 4)) / x ^ (1 - stage2Exponent)) ≤
      x ^ stage2Exponent * (640 * (RHTower.xiLineTwoLogDerivConstant + 1 + Real.log x)) := by
    have hh_ne : x ^ stage2Exponent ≠ 0 := hh0.ne'
    have hS_ne : x ^ (1 - stage2Exponent) ≠ 0 := (by linarith only [hS16] : 0 < x ^ (1 - stage2Exponent)).ne'
    have hq1 : 16 * x ^ (stage2Exponent + 1) / x ^ stage2Exponent = 16 * x := by
      rw [hx_plus_one, ← mul_assoc, mul_comm 16, mul_assoc, mul_div_cancel_left₀ _ hh_ne]
    have hq2 : (16 * x) *
        (40 * (RHTower.xiLineTwoLogDerivConstant + 1 +
          Real.log (x ^ (1 - stage2Exponent) + 4)) / x ^ (1 - stage2Exponent)) =
        x ^ stage2Exponent *
          (640 * (RHTower.xiLineTwoLogDerivConstant + 1 +
            Real.log (x ^ (1 - stage2Exponent) + 4))) := by
      calc
        (16 * x) * (40 * (RHTower.xiLineTwoLogDerivConstant + 1 +
            Real.log (x ^ (1 - stage2Exponent) + 4)) / x ^ (1 - stage2Exponent))
          = (16 * (x ^ stage2Exponent * x ^ (1 - stage2Exponent))) *
              (40 * (RHTower.xiLineTwoLogDerivConstant + 1 +
                Real.log (x ^ (1 - stage2Exponent) + 4)) / x ^ (1 - stage2Exponent)) :=
            congrArg (fun u => (16 * u) * _) hhS.symm
        _ = x ^ stage2Exponent *
              (640 * (RHTower.xiLineTwoLogDerivConstant + 1 +
                Real.log (x ^ (1 - stage2Exponent) + 4))) *
              (x ^ (1 - stage2Exponent) / x ^ (1 - stage2Exponent)) := by ring
        _ = x ^ stage2Exponent *
              (640 * (RHTower.xiLineTwoLogDerivConstant + 1 +
                Real.log (x ^ (1 - stage2Exponent) + 4))) := by rw [div_self hS_ne, mul_one]
    rw [hq1, hq2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl4]) hh0.le
  rw [htsum, hhead]
  linarith only [hhead_le, htail_le, h1, h2, h3]

theorem vonKoch_stage2_arith {u L A : ℝ} (hu : 4 ≤ u) (hL : 2 ≤ L) (hA : 0 ≤ A) :
    u + 2 + u * (20 * (A + L) * (1 + L) + 80 * (A + L) + 640 * (A + 1 + L)) ≤
      800 * (A + 2) * u * L ^ 2 := by
  have hu0 : 0 < u := by linarith only [hu]
  have key : 1 + 2 / u + (20 * (A + L) * (1 + L) + 80 * (A + L) + 640 * (A + 1 + L)) ≤
      800 * (A + 2) * L ^ 2 := by
    have h2u : 2 / u ≤ 1 / 2 := by rw [div_le_iff₀ hu0]; linarith only [hu]
    have hAL2 : 0 ≤ A * (L - 2) := mul_nonneg hA (by linarith only [hL])
    have hLL : 0 ≤ (L - 2) * L := mul_nonneg (by linarith only [hL]) (by linarith only [hL])
    have hAL_L : 0 ≤ A * (L - 2) * L := mul_nonneg hAL2 (by linarith only [hL])
    nlinarith only [hL, hA, h2u, hAL2, hLL, hAL_L]
  have hu_ne : u ≠ 0 := hu0.ne'
  have e : u + 2 + u * (20 * (A + L) * (1 + L) + 80 * (A + L) + 640 * (A + 1 + L)) =
      u * (1 + 2 / u + (20 * (A + L) * (1 + L) + 80 * (A + L) + 640 * (A + 1 + L))) := by
    field_simp
  rw [e, show 800 * (A + 2) * u * L ^ 2 = u * (800 * (A + 2) * L ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left key hu0.le

/-- Von Koch upper and lower bound for `ψ(x) - x` under `∀ q : XiZeroCopy, Re q ≤ 139987 / 160000`. -/
theorem abs_chebyshevPsi_sub_le_of_re_le
    (hre_all : ∀ q : RHTower.XiZeroCopy, ((q.1 : ℂ)).re ≤ stage2Exponent)
    {x : ℝ} (hx : (4294967296 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤
      800 * (RHTower.xiLineTwoLogDerivConstant + 2) * x ^ stage2Exponent * Real.log x ^ 2 := by
  obtain ⟨_, hh16, _, hh_le, _⟩ := stage2_scale_bounds hx
  have hx16 : 16 ≤ x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hh4 : 4 ≤ x ^ stage2Exponent := by linarith only [hh16]
  have hA0 := RHTower.xiLineTwoLogDerivConstant_nonneg
  have hL2 := RHTower.two_le_log_of_sixteen_le hx16
  have harith := vonKoch_stage2_arith hh4 hL2 hA0 (L := Real.log x)
  have hlog2pi := RHTower.log_two_mul_pi_lt_two
  have hlog2pi0 : 0 < Real.log (2 * Real.pi) := Real.log_pos (by nlinarith [Real.pi_gt_three])
  refine abs_le.mpr ⟨?_, ?_⟩
  · -- lower half: `x - ψ(x) ≤ ...`
    have hxa : x / 2 ≤ x - x ^ stage2Exponent := by linarith only [hh_le, hx]
    have hax : x - x ^ stage2Exponent ≤ x := by linarith only [hh16]
    have ha1 : 1 < x - x ^ stage2Exponent := by linarith only [hxa, hx16]
    have ha0 : 0 < x - x ^ stage2Exponent := by linarith only [ha1]
    have hab : x - x ^ stage2Exponent < (x - x ^ stage2Exponent) + x ^ stage2Exponent := by
      linarith only [hh16]
    have hb : (x - x ^ stage2Exponent) + x ^ stage2Exponent = x := sub_add_cancel x _
    have hw : 0 < 1 / (x - x ^ stage2Exponent) - 1 / ((x - x ^ stage2Exponent) + x ^ stage2Exponent) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt ha0 hab)
    have hψ : RHTower.chebyshevLagWindow (x - x ^ stage2Exponent)
          ((x - x ^ stage2Exponent) + x ^ stage2Exponent) /
        (1 / (x - x ^ stage2Exponent) - 1 / ((x - x ^ stage2Exponent) + x ^ stage2Exponent)) ≤
        Chebyshev.psi ((x - x ^ stage2Exponent) + x ^ stage2Exponent) :=
      (div_le_iff₀ hw).mpr (RHTower.chebyshevLagWindow_bounds ha0 hab.le).2
    rw [RHTower.chebyshevLagWindow_div_eq ha1 hab] at hψ
    have hLm : x - x ^ stage2Exponent ≤
        Real.log (((x - x ^ stage2Exponent) + x ^ stage2Exponent) / (x - x ^ stage2Exponent)) /
          (1 / (x - x ^ stage2Exponent) - 1 / ((x - x ^ stage2Exponent) + x ^ stage2Exponent)) :=
      (le_div_iff₀ hw).mpr (RHTower.log_div_le_mul_inv_sub ha0 hab.le).1
    have hSum := RHTower.summable_norm_lagWindowZeroTerm
      (a := x - x ^ stage2Exponent) (b := (x - x ^ stage2Exponent) + x ^ stage2Exponent) ha1.le hab
    have hre : -(∑' q : RHTower.XiZeroCopy,
          ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) (x - x ^ stage2Exponent)
            ((x - x ^ stage2Exponent) + x ^ stage2Exponent)‖) ≤
        (∑' q : RHTower.XiZeroCopy,
          RHTower.lagWindowZeroTerm (q.1 : ℂ) (x - x ^ stage2Exponent)
            ((x - x ^ stage2Exponent) + x ^ stage2Exponent)).re := by
      have h1 := norm_tsum_le_tsum_norm hSum
      have h2 := Complex.abs_re_le_norm (∑' q : RHTower.XiZeroCopy,
        RHTower.lagWindowZeroTerm (q.1 : ℂ) (x - x ^ stage2Exponent)
          ((x - x ^ stage2Exponent) + x ^ stage2Exponent))
      have h3 := neg_abs_le (∑' q : RHTower.XiZeroCopy,
        RHTower.lagWindowZeroTerm (q.1 : ℂ) (x - x ^ stage2Exponent)
          ((x - x ^ stage2Exponent) + x ^ stage2Exponent)).re
      linarith only [h1, h2, h3]
    have hzero := tsum_norm_lagWindowZeroTerm_le_of_re_le hre_all hx hxa hax
    have hE : 0 ≤ (RHTower.trivialZeroSeriesReal (x - x ^ stage2Exponent) / (x - x ^ stage2Exponent) -
          RHTower.trivialZeroSeriesReal ((x - x ^ stage2Exponent) + x ^ stage2Exponent) /
            ((x - x ^ stage2Exponent) + x ^ stage2Exponent)) /
        (1 / (x - x ^ stage2Exponent) - 1 / ((x - x ^ stage2Exponent) + x ^ stage2Exponent)) :=
      div_nonneg (sub_nonneg.mpr (RHTower.trivialZeroSeriesReal_div_anti ha1.le hab.le)) hw.le
    have hψx : Chebyshev.psi ((x - x ^ stage2Exponent) + x ^ stage2Exponent) = Chebyshev.psi x :=
      congrArg Chebyshev.psi hb
    linarith only [hψ, hψx, hLm, hre, hzero, hE, hlog2pi, harith]
  · -- upper half: `ψ(x) - x ≤ ...`
    have hb : x < x + x ^ stage2Exponent := by linarith only [hh16]
    have hw : 0 < 1 / x - 1 / (x + x ^ stage2Exponent) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hx0 hb)
    have hψ : Chebyshev.psi x ≤
        RHTower.chebyshevLagWindow x (x + x ^ stage2Exponent) /
          (1 / x - 1 / (x + x ^ stage2Exponent)) :=
      (le_div_iff₀ hw).mpr (RHTower.chebyshevLagWindow_bounds hx0 hb.le).1
    rw [RHTower.chebyshevLagWindow_div_eq (by linarith only [hx16]) hb] at hψ
    have hLm : Real.log ((x + x ^ stage2Exponent) / x) /
        (1 / x - 1 / (x + x ^ stage2Exponent)) ≤ x + x ^ stage2Exponent :=
      (div_le_iff₀ hw).mpr (RHTower.log_div_le_mul_inv_sub hx0 hb.le).2
    have hSum := RHTower.summable_norm_lagWindowZeroTerm (a := x) (b := x + x ^ stage2Exponent) hx1 hb
    have hre : (∑' q : RHTower.XiZeroCopy,
          RHTower.lagWindowZeroTerm (q.1 : ℂ) x (x + x ^ stage2Exponent)).re ≤
        ∑' q : RHTower.XiZeroCopy,
          ‖RHTower.lagWindowZeroTerm (q.1 : ℂ) x (x + x ^ stage2Exponent)‖ :=
      (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hSum)
    have hzero := tsum_norm_lagWindowZeroTerm_le_of_re_le hre_all hx
      (by linarith only [hx] : x / 2 ≤ x) le_rfl
    have hE : (RHTower.trivialZeroSeriesReal x / x -
          RHTower.trivialZeroSeriesReal (x + x ^ stage2Exponent) / (x + x ^ stage2Exponent)) /
        (1 / x - 1 / (x + x ^ stage2Exponent)) ≤ 1 := by
      have hEb := RHTower.trivialZeroSeriesReal_nonneg
        (show (1 : ℝ) ≤ x + x ^ stage2Exponent by linarith only [hx1, hh16])
      have hEx := RHTower.trivialZeroSeriesReal_le_two_div_sq
        (show (2 : ℝ) ≤ x by linarith only [hx16])
      have hb0 : 0 < x + x ^ stage2Exponent := by linarith only [hx0, hh16]
      rw [div_le_iff₀ hw, one_mul]
      have h1 : RHTower.trivialZeroSeriesReal x / x ≤ 2 / x ^ 2 / x :=
        div_le_div_of_nonneg_right hEx hx0.le
      have h2 : 0 ≤ RHTower.trivialZeroSeriesReal (x + x ^ stage2Exponent) /
          (x + x ^ stage2Exponent) := div_nonneg hEb hb0.le
      have h3 : 2 / x ^ 2 / x ≤ 1 / x - 1 / (x + x ^ stage2Exponent) := by
        have hx_ne : x ≠ 0 := hx0.ne'
        have hb_ne : x + x ^ stage2Exponent ≠ 0 := hb0.ne'
        have e : 1 / x - 1 / (x + x ^ stage2Exponent) =
            x ^ stage2Exponent / (x * (x + x ^ stage2Exponent)) := by
          field_simp
          ring
        rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h4x2 : 4 * x ^ 2 ≤ x ^ stage2Exponent * x ^ 2 :=
          mul_le_mul_of_nonneg_right hh4 (sq_nonneg x)
        have h5 : 2 * (x + x ^ stage2Exponent) ≤ x ^ stage2Exponent * x ^ 2 := by
          nlinarith only [hx16, hh_le, h4x2]
        have h6 := mul_le_mul_of_nonneg_left h5 hx0.le
        linarith only [h6]
      linarith only [h1, h2, h3]
    linarith only [hψ, hLm, hre, hzero, hE, hlog2pi0, harith]

/-- Von Koch bound for `θ(x) - x` under `∀ q : XiZeroCopy, Re q ≤ 139987 / 160000`. -/
theorem abs_chebyshevTheta_sub_le_of_re_le
    (hre_all : ∀ q : RHTower.XiZeroCopy, ((q.1 : ℂ)).re ≤ stage2Exponent)
    {x : ℝ} (hx : (4294967296 : ℝ) ≤ x) :
    |Chebyshev.theta x - x| ≤
      802 * (RHTower.xiLineTwoLogDerivConstant + 2) * x ^ stage2Exponent * Real.log x ^ 2 := by
  have hψ := abs_chebyshevPsi_sub_le_of_re_le hre_all hx
  have hx16 : 16 ≤ x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hL2 := RHTower.two_le_log_of_sixteen_le hx16
  have hA0 := RHTower.xiLineTwoLogDerivConstant_nonneg
  have hdiff_nonneg : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hdiff_le : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
    Chebyshev.psi_sub_theta_le hx1
  have hsqrt_le : Real.sqrt x ≤ x ^ stage2Exponent := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold stage2Exponent; norm_num)
  have hlog_le : Real.log x ≤ Real.log x ^ 2 := by nlinarith only [hL2]
  have hgap : |Chebyshev.theta x - Chebyshev.psi x| ≤
      2 * (RHTower.xiLineTwoLogDerivConstant + 2) * x ^ stage2Exponent * Real.log x ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    have h1 : Real.sqrt x * Real.log x ≤ x ^ stage2Exponent * Real.log x ^ 2 :=
      mul_le_mul hsqrt_le hlog_le (by linarith only [hL2]) (Real.rpow_nonneg (by linarith only [hx]) _)
    have h2 : 0 ≤ x ^ stage2Exponent * Real.log x ^ 2 := by positivity
    nlinarith only [hdiff_le, h1, h2, hA0]
  calc
    |Chebyshev.theta x - x|
      = |(Chebyshev.theta x - Chebyshev.psi x) + (Chebyshev.psi x - x)| := by ring_nf
    _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_add_le _ _
    _ ≤ 802 * (RHTower.xiLineTwoLogDerivConstant + 2) * x ^ stage2Exponent * Real.log x ^ 2 := by
      linarith only [hgap, hψ]

/-! ## Modulus-uniform power-saving twisted Chebyshev engine -/

private lemma norm_psiChi_long_window_le {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive)
    (hre : ∀ q : LZero χ, q.point.re ≤ 139987 / 160000)
    {x h : ℝ} (hx16 : 16 ≤ x)
    (hlog4 : Real.log (4 * x) ≤ (1 / 3200 : ℝ) * x ^ (1 / 200 : ℝ))
    (hbig : (204800 : ℝ) ≤ x ^ (1 / 200 : ℝ))
    (hlong : x ^ (39 / 40 : ℝ) ≤ h) (hhx : h ≤ x) :
    ‖psiChi χ (x + h) - psiChi χ x‖ ≤ (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
  have hx0 : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h7M : (7 : ℝ) ≤ 7 + Real.log M := by
    have := Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)
    linarith only [this]
  have hx_39_49 : x ^ (39 / 40 : ℝ) * x ^ (1 / 200 : ℝ) = x ^ (49 / 50 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h39_big : (204800 : ℝ) ≤ x ^ (39 / 40 : ℝ) :=
    hbig.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have h10_big : (204800 : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
    hbig.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hh'0 : 0 < x ^ (39 / 40 : ℝ) / 2 := by linarith only [h39_big]
  have h2h' : 2 * (x ^ (39 / 40 : ℝ) / 2) ≤ h := by linarith only [hlong]
  have hwin := norm_psiChi_window_le_uniform hχ hprim (x := x) (h := h)
    (h' := x ^ (39 / 40 : ℝ) / 2) (by linarith only [hx16]) hh'0 h2h' hhx
  have hT_ge : x ^ (1 / 10 : ℝ) ≤ (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hT_pos : 0 < ⌈x ^ (1 / 10 : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith only [h10_big])
  have hT_le : (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) ≤ x ^ (1 / 10 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by linarith only [h10_big])).le
  have hT1_le : (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1 ≤ 2 * x ^ (1 / 10 : ℝ) := by
    linarith only [hT_le, h10_big]
  have hT3_le : (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3 ≤ 4 * x := by
    have h10_x : x ^ (1 / 10 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
    linarith only [hT_le, h10_x, hx16]
  have hh_pos : 0 < h := by linarith only [h39_big, hlong]
  have hY0 : 0 ≤ 8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2)) :=
    div_nonneg (by positivity) (mul_pos hh_pos hh'0).le
  have htsum := tsum_zeroShortWeight_le_uniform hχ hprim hx1 hY0
    (E := x ^ (-(1 / 8 : ℝ))) (Real.rpow_nonneg hx0.le _) (Nat.succ_le_of_lt hT_pos)
    (fun q _ => Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hre q]))
  have hloc : localCountConst M ≤ 20 * (7 + Real.log M) := localCountConst_le hM1
  have hh'_le_x : x ^ (39 / 40 : ℝ) / 2 ≤ x := by linarith only [h2h', hhx, hh'0]
  have hedge1 : Chebyshev.psi (x + x ^ (39 / 40 : ℝ) / 2) - Chebyshev.psi x ≤
      x ^ (39 / 40 : ℝ) * Real.log (4 * x) := by
    calc
      Chebyshev.psi (x + x ^ (39 / 40 : ℝ) / 2) - Chebyshev.psi x
        ≤ (x ^ (39 / 40 : ℝ) / 2 + 1) * Real.log (x + x ^ (39 / 40 : ℝ) / 2) := by
          simpa only [add_sub_cancel_left] using
            psi_sub_le_trivial hx1 (by linarith only [hh'0] : x ≤ x + x ^ (39 / 40 : ℝ) / 2)
      _ ≤ x ^ (39 / 40 : ℝ) * Real.log (4 * x) :=
          mul_le_mul (by linarith only [h39_big])
            (Real.log_le_log (by linarith only [hx0, hh'0]) (by linarith only [hh'_le_x, hx16]))
            (Real.log_nonneg (by linarith only [hx1, hh'0])) (by linarith only [h39_big])
  have hedge2 : Chebyshev.psi (x + h) - Chebyshev.psi (x + h - x ^ (39 / 40 : ℝ) / 2) ≤
      x ^ (39 / 40 : ℝ) * Real.log (4 * x) := by
    calc
      Chebyshev.psi (x + h) - Chebyshev.psi (x + h - x ^ (39 / 40 : ℝ) / 2)
        ≤ (x ^ (39 / 40 : ℝ) / 2 + 1) * Real.log (x + h) := by
          simpa only [sub_sub_cancel] using psi_sub_le_trivial
            (by linarith only [hx1, h2h', hh'0] : 1 ≤ x + h - x ^ (39 / 40 : ℝ) / 2)
            (by linarith only [hh'0] : x + h - x ^ (39 / 40 : ℝ) / 2 ≤ x + h)
      _ ≤ x ^ (39 / 40 : ℝ) * Real.log (4 * x) :=
          mul_le_mul (by linarith only [h39_big])
            (Real.log_le_log (by linarith only [hx0, hh_pos]) (by linarith only [hhx, hx16]))
            (Real.log_nonneg (by linarith only [hx1, hh_pos])) (by linarith only [h39_big])
  have hedge_tot : (Chebyshev.psi (x + x ^ (39 / 40 : ℝ) / 2) - Chebyshev.psi x) +
      2 * (Chebyshev.psi (x + h) - Chebyshev.psi (x + h - x ^ (39 / 40 : ℝ) / 2)) +
      18 * (1 + Real.log (2 * x)) + 18 / (x ^ (39 / 40 : ℝ) / 2) ≤
        (1 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
    have hlog2_4 : Real.log (2 * x) ≤ Real.log (4 * x) :=
      Real.log_le_log (by linarith only [hx0]) (by linarith only [hx0])
    have h18_div : 18 / (x ^ (39 / 40 : ℝ) / 2) ≤ 1 := by
      rw [div_le_one hh'0]; linarith only [h39_big]
    have h1_le_log : 1 ≤ Real.log (4 * x) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hrem18 : 18 * (1 + Real.log (2 * x)) + 18 / (x ^ (39 / 40 : ℝ) / 2) ≤
        2 * x ^ (39 / 40 : ℝ) * Real.log (4 * x) := by
      nlinarith only [hlog2_4, h18_div, h1_le_log, h39_big]
    calc
      (Chebyshev.psi (x + x ^ (39 / 40 : ℝ) / 2) - Chebyshev.psi x) +
          2 * (Chebyshev.psi (x + h) - Chebyshev.psi (x + h - x ^ (39 / 40 : ℝ) / 2)) +
          18 * (1 + Real.log (2 * x)) + 18 / (x ^ (39 / 40 : ℝ) / 2)
        ≤ 5 * x ^ (39 / 40 : ℝ) * Real.log (4 * x) := by linarith only [hedge1, hedge2, hrem18]
      _ ≤ 5 * x ^ (39 / 40 : ℝ) * ((1 / 3200 : ℝ) * x ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog4 (by linarith only [h39_big])
      _ = (5 / 3200 : ℝ) * x ^ (49 / 50 : ℝ) := by
          rw [show 5 * x ^ (39 / 40 : ℝ) * ((1 / 3200 : ℝ) * x ^ (1 / 200 : ℝ)) =
            (5 / 3200 : ℝ) * (x ^ (39 / 40 : ℝ) * x ^ (1 / 200 : ℝ)) by ring, hx_39_49]
      _ ≤ (1 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
          have h49 : 0 ≤ x ^ (49 / 50 : ℝ) := Real.rpow_nonneg hx0.le _
          nlinarith only [h7M, h49]
  have hlow : 160 * (7 + Real.log M) * h *
      (((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) *
        x ^ (-(1 / 8 : ℝ))) ≤
        (2 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
    have hlogT : Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) ≤ Real.log (4 * x) :=
      Real.log_le_log (by positivity) hT3_le
    have hx_low_exp : x * x ^ (1 / 10 : ℝ) * x ^ (-(1 / 8 : ℝ)) = x ^ (39 / 40 : ℝ) := by
      calc
        x * x ^ (1 / 10 : ℝ) * x ^ (-(1 / 8 : ℝ))
          = x * (x ^ (1 / 10 : ℝ) * x ^ (-(1 / 8 : ℝ))) := by ring
        _ = x * x ^ (-(1 / 40 : ℝ)) := by rw [← Real.rpow_add hx0]; norm_num
        _ = x ^ (1 : ℝ) * x ^ (-(1 / 40 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ (39 / 40 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h1 : ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) ≤
        (2 * x ^ (1 / 10 : ℝ)) * Real.log (4 * x) :=
      mul_le_mul hT1_le hlogT (Real.log_nonneg (by linarith only [hT_ge, h10_big]))
        (by linarith only [h10_big])
    have h2 : ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) *
        x ^ (-(1 / 8 : ℝ)) ≤
        (2 * x ^ (1 / 10 : ℝ)) * Real.log (4 * x) * x ^ (-(1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)
    calc
      160 * (7 + Real.log M) * h *
          (((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) *
            x ^ (-(1 / 8 : ℝ)))
        ≤ 160 * (7 + Real.log M) * x *
            ((2 * x ^ (1 / 10 : ℝ)) * Real.log (4 * x) * x ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hhx (by linarith only [h7M])) h2
            (mul_nonneg (mul_nonneg (by positivity)
              (Real.log_nonneg (by linarith only [hT_ge, h10_big])))
              (Real.rpow_nonneg hx0.le _))
            (by nlinarith only [h7M, hx16])
      _ = 320 * (7 + Real.log M) * (x * x ^ (1 / 10 : ℝ) * x ^ (-(1 / 8 : ℝ))) *
            Real.log (4 * x) := by ring
      _ = 320 * (7 + Real.log M) * x ^ (39 / 40 : ℝ) * Real.log (4 * x) := by rw [hx_low_exp]
      _ ≤ 320 * (7 + Real.log M) * x ^ (39 / 40 : ℝ) * ((1 / 3200 : ℝ) * x ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog4 (by nlinarith only [h7M, h39_big])
      _ = (1 / 10 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
          rw [show 320 * (7 + Real.log M) * x ^ (39 / 40 : ℝ) *
              ((1 / 3200 : ℝ) * x ^ (1 / 200 : ℝ)) =
            (1 / 10 : ℝ) * (7 + Real.log M) * (x ^ (39 / 40 : ℝ) * x ^ (1 / 200 : ℝ)) by ring,
            hx_39_49]
      _ ≤ (2 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
          have h49 : 0 ≤ (7 + Real.log M) * x ^ (49 / 50 : ℝ) :=
            mul_nonneg (by linarith only [h7M]) (Real.rpow_nonneg hx0.le _)
          linarith only [h49]
  have hhigh : 160 * (7 + Real.log M) * h *
      (8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) / Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ)) ≤
        (2 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
    have hh_ne : h ≠ 0 := (by linarith only [h39_big, hlong] : 0 < h).ne'
    have hsqrtT : x ^ (1 / 20 : ℝ) ≤ Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        x ^ (1 / 20 : ℝ) = (x ^ (1 / 10 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hx0.le]; norm_num
        _ ≤ (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [h10_big]) hT_ge (by norm_num)
    have hcancel : h * (8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) /
        Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ)) =
        64 * x ^ 2 / ((x ^ (39 / 40 : ℝ) / 2) * Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ)) := by
      have hh'_ne : x ^ (39 / 40 : ℝ) / 2 ≠ 0 := hh'0.ne'
      have hsT_ne : Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) ≠ 0 :=
        (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hsqrtT).ne'
      field_simp
      ring
    have hdenom : x ^ (41 / 40 : ℝ) / 2 ≤
        (x ^ (39 / 40 : ℝ) / 2) * Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) := by
      have hexp : x ^ (39 / 40 : ℝ) * x ^ (1 / 20 : ℝ) = x ^ (41 / 40 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      calc
        x ^ (41 / 40 : ℝ) / 2 = (x ^ (39 / 40 : ℝ) / 2) * x ^ (1 / 20 : ℝ) := by
          rw [← hexp]; ring
        _ ≤ (x ^ (39 / 40 : ℝ) / 2) * Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrtT hh'0.le
    have hquot : 64 * x ^ 2 / ((x ^ (39 / 40 : ℝ) / 2) * Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ)) ≤
        128 * x ^ (39 / 40 : ℝ) := by
      have hpos_d : 0 < x ^ (41 / 40 : ℝ) / 2 := div_pos (Real.rpow_pos_of_pos hx0 _) two_pos
      have hd_ne : x ^ (41 / 40 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      calc
        _ ≤ 64 * x ^ 2 / (x ^ (41 / 40 : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) hpos_d hdenom
        _ = 128 * (x ^ (2 : ℝ) / x ^ (41 / 40 : ℝ)) := by
          rw [Real.rpow_two]; field_simp; ring
        _ = 128 * x ^ (39 / 40 : ℝ) := by
          rw [← Real.rpow_sub hx0]; norm_num
    calc
      160 * (7 + Real.log M) * h *
          (8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) / Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ))
        = 160 * (7 + Real.log M) * (64 * x ^ 2 /
            ((x ^ (39 / 40 : ℝ) / 2) * Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ))) := by
          rw [mul_assoc (160 * (7 + Real.log M)), hcancel]
      _ ≤ 160 * (7 + Real.log M) * (128 * x ^ (39 / 40 : ℝ)) :=
          mul_le_mul_of_nonneg_left hquot (by linarith only [h7M])
      _ = (7 + Real.log M) * x ^ (39 / 40 : ℝ) * 20480 := by ring
      _ ≤ (7 + Real.log M) * x ^ (39 / 40 : ℝ) * ((2 / 5 : ℝ) * x ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hbig]) (by nlinarith only [h7M, h39_big])
      _ = (2 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
          rw [show (7 + Real.log M) * x ^ (39 / 40 : ℝ) * ((2 / 5 : ℝ) * x ^ (1 / 200 : ℝ)) =
            (2 / 5 : ℝ) * (7 + Real.log M) * (x ^ (39 / 40 : ℝ) * x ^ (1 / 200 : ℝ)) by ring,
            hx_39_49]
  have hzero_tot : 2 * h * ∑' q : LZero χ,
      RHTower.zeroShortWeight x (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) q.point ≤
        (4 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by
    have hbr0 : 0 ≤ ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) *
        Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) * x ^ (-(1 / 8 : ℝ)) +
        8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) /
          Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) := by
      have hlog0 : 0 ≤ Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) :=
        Real.log_nonneg (by linarith only [hT_ge, h10_big])
      have h1 : 0 ≤ ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) *
          Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) * x ^ (-(1 / 8 : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) hlog0) (Real.rpow_nonneg hx0.le _)
      have h2 : 0 ≤ 8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) /
          Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) hY0) (Real.sqrt_nonneg _)
      linarith only [h1, h2]
    have hh0 : 0 ≤ 2 * h := by linarith only [h39_big, hlong]
    calc
      _ ≤ 2 * h * (4 * localCountConst M *
            (((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) *
              x ^ (-(1 / 8 : ℝ)) +
              8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) /
                Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum hh0
      _ ≤ 2 * h * (4 * (20 * (7 + Real.log M)) *
            (((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) *
              x ^ (-(1 / 8 : ℝ)) +
              8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) /
                Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith only [hloc]) hbr0) hh0
      _ = 160 * (7 + Real.log M) * h *
            (((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 1) * Real.log ((⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ) + 3) *
              x ^ (-(1 / 8 : ℝ))) +
          160 * (7 + Real.log M) * h *
            (8 * (8 * x ^ 2 / (h * (x ^ (39 / 40 : ℝ) / 2))) /
              Real.sqrt (⌈x ^ (1 / 10 : ℝ)⌉₊ : ℝ)) := by ring
      _ ≤ (4 / 5 : ℝ) * (7 + Real.log M) * x ^ (49 / 50 : ℝ) := by linarith only [hlow, hhigh]
  linarith only [hwin, hedge_tot, hzero_tot]

/-- Modulus-uniform power-saving twisted Chebyshev bound under `Re ρ ≤ 139987 / 160000`. -/
theorem exists_norm_sum_twistedVM_le_of_re_le
    (hre_dir : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 → χ.IsPrimitive →
      ∀ q : LZero χ, q.point.re ≤ 139987 / 160000) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      χ.IsPrimitive → ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
        ‖∑ n ∈ Ioc N t, twistedVM χ n‖ ≤ (7 + Real.log M) * (N : ℝ) ^ (49 / 50 : ℝ) := by
  have h_log_little :
      ∀ᶠ x : ℝ in atTop, Real.log (4 * x) ≤ (1 / 3200 : ℝ) * x ^ (1 / 200 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (r := (1 / 200 : ℝ)) (by norm_num)).bound
      (c := (1 / 6400 : ℝ)) (by norm_num)
    filter_upwards [h1, eventually_ge_atTop (4 : ℝ)] with x hx hx4
    have hlx : 0 < Real.log x := Real.log_pos (by linarith only [hx4])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlx.le,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx4]) _)] at hx
    have hl4 : Real.log (4 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by linarith only [hx4])]
      have : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
      linarith only [this]
    linarith only [hx, hl4]
  have h_pow_big : ∀ᶠ x : ℝ in atTop, (204800 : ℝ) ≤ x ^ (1 / 200 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually_ge_atTop 204800
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (h_log_little.and (h_pow_big.and (eventually_ge_atTop (16 : ℝ)))))
  refine ⟨max N₀ 16, fun N hN M _ χ hχ hprim t hNt ht2 => ?_⟩
  obtain ⟨hlog4, hbig, hx16⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hx0 : 0 < (N : ℝ) := by linarith only [hx16]
  have hNt' : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast hNt
  have ht2' : (t : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ht2
  by_cases hlong : (N : ℝ) ^ (39 / 40 : ℝ) ≤ (t : ℝ) - (N : ℝ)
  · rw [sum_Ioc_twistedVM_eq χ hNt]
    have hadd : (N : ℝ) + ((t : ℝ) - (N : ℝ)) = (t : ℝ) := add_sub_cancel _ _
    have hbnd := norm_psiChi_long_window_le hχ hprim (hre_dir M χ hχ hprim) hx16 hlog4 hbig hlong
      (by linarith only [ht2'])
    rwa [hadd] at hbnd
  · rw [not_le] at hlong
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have h7M : (7 : ℝ) ≤ 7 + Real.log M := by
      have := Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)
      linarith only [this]
    have hlog2x_le : Real.log (2 * (N : ℝ)) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by linarith only [hx0]) (by linarith only [hx0])
    have hx_39_49 : (N : ℝ) ^ (39 / 40 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) =
        (N : ℝ) ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    calc
      ‖∑ n ∈ Ioc N t, twistedVM χ n‖
        ≤ ∑ n ∈ Ioc N t, vonMangoldt n :=
          (norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_twistedVM_le n)
      _ ≤ ∑ _n ∈ Ioc N t, Real.log (2 * (N : ℝ)) := by
          refine sum_le_sum fun n hn => vonMangoldt_le_log.trans ?_
          have hn' := mem_Ioc.mp hn
          exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
            (by exact_mod_cast (show n ≤ 2 * N by omega))
      _ = ((t : ℝ) - (N : ℝ)) * Real.log (2 * (N : ℝ)) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hNt]
      _ ≤ (N : ℝ) ^ (39 / 40 : ℝ) * Real.log (4 * (N : ℝ)) :=
          mul_le_mul hlong.le hlog2x_le (Real.log_nonneg (by linarith only [hx16])) (by positivity)
      _ ≤ (N : ℝ) ^ (39 / 40 : ℝ) * ((1 / 3200 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = (1 / 3200 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := by
          rw [show (N : ℝ) ^ (39 / 40 : ℝ) * ((1 / 3200 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ)) =
            (1 / 3200 : ℝ) * ((N : ℝ) ^ (39 / 40 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ)) by ring,
            hx_39_49]
      _ ≤ (7 + Real.log M) * (N : ℝ) ^ (49 / 50 : ℝ) := by
          have h49 : 0 ≤ (N : ℝ) ^ (49 / 50 : ℝ) := Real.rpow_nonneg hx0.le _
          nlinarith only [h7M, h49]

/-! ## Exact signed Ramanujan Fourier expansion and polynomial major arcs -/

/-- At a unit residue `u ∈ (ZMod q)ˣ`, the principal phase coefficient equals `μ(q)`. -/
theorem phaseCoeff_one_eq_moebius {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    phaseCoeff (u : ZMod q) 1 = ((moebius q : ℤ) : ℂ) := by
  rw [phaseCoeff_one_eq]
  exact GaloisForLFunctions.Goldbach.kloostermanSum_unit_zero_eq_moebius
    ⟨q, Nat.pos_of_ne_zero (NeZero.ne q)⟩ u

/-- **Signed major-arc expansion.** Retaining the exact Ramanujan principal term `μ(q) / φ(q)` on
integers prime to `q` leaves only the nonprincipal character twists, bounded by `q D`. -/
theorem norm_sum_addPhase_sub_moebius_le {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, IsUnit (n : ZMod q)) (w : ℕ → ℂ) {D : ℝ} (_hD0 : 0 ≤ D)
    (hD : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ n ∈ S, χ n * w n‖ ≤ D) :
    ‖∑ n ∈ S, addPhase (u : ZMod q) n * w n -
        (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ∑ n ∈ S, w n‖ ≤ (q : ℝ) * D := by
  classical
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hterm : ∀ n ∈ S, addPhase (u : ZMod q) n * w n =
      ∑ χ : DirichletCharacter ℂ q,
        (q.totient : ℂ)⁻¹ * (phaseCoeff (u : ZMod q) χ * (χ n * w n)) := by
    intro n hn
    rw [addPhase_eq_sum _ (hS n hn), mul_assoc, sum_mul, mul_sum]
    exact sum_congr rfl fun χ _ => by ring
  have hexp : ∑ n ∈ S, addPhase (u : ZMod q) n * w n =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        phaseCoeff (u : ZMod q) χ * ∑ n ∈ S, χ n * w n := by
    rw [sum_congr rfl hterm, sum_comm, mul_sum]
    exact sum_congr rfl fun χ _ => by simp only [mul_sum]
  rw [hexp, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    phaseCoeff_one_eq_moebius u]
  have h1 : ∑ n ∈ S, (1 : DirichletCharacter ℂ q) n * w n = ∑ n ∈ S, w n :=
    sum_congr rfl fun n hn => by rw [MulChar.one_apply (hS n hn), one_mul]
  rw [h1]
  have hsub : (q.totient : ℂ)⁻¹ *
        (((moebius q : ℤ) : ℂ) * ∑ n ∈ S, w n +
          ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
            phaseCoeff (u : ZMod q) χ * ∑ n ∈ S, χ n * w n) -
      (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ∑ n ∈ S, w n =
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
          phaseCoeff (u : ZMod q) χ * ∑ n ∈ S, χ n * w n := by
    rw [mul_add, div_eq_inv_mul, mul_assoc, add_sub_cancel_left]
  rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
  have hrest : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
      phaseCoeff (u : ZMod q) χ * ∑ n ∈ S, χ n * w n‖ ≤ (q.totient : ℝ) * ((q : ℝ) * D) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
          ‖phaseCoeff (u : ZMod q) χ * ∑ n ∈ S, χ n * w n‖
        ≤ ∑ _χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ((q : ℝ) * D) := by
          refine sum_le_sum fun χ hχ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_phaseCoeff_le _ χ) (hD χ (ne_of_mem_erase hχ))
            (norm_nonneg _) (Nat.cast_nonneg q)
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, ((q : ℝ) * D) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
            mul_nonneg (Nat.cast_nonneg q) _hD0
      _ = (q.totient : ℝ) * ((q : ℝ) * D) := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  calc
    (q.totient : ℝ)⁻¹ * ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
        phaseCoeff (u : ZMod q) χ * ∑ n ∈ S, χ n * w n‖
      ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * ((q : ℝ) * D)) :=
        mul_le_mul_of_nonneg_left hrest (inv_nonneg.mpr hφ.le)
    _ = (q : ℝ) * D := inv_mul_cancel_left₀ hφ.ne' _

/-- Total variation of `n ↦ e(nθ)` on `[P, Q]`. -/
theorem ex_variation_le {P Q : ℕ} (hPQ : P ≤ Q) (θ : ℝ) :
    ‖ex ((Q : ℝ) * θ)‖ + ∑ n ∈ Ico P Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤
      1 + 2 * Real.pi * |θ| * ((Q : ℝ) - P) := by
  rw [norm_ex]
  have hstep : ∀ n ∈ Ico P Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤
      2 * Real.pi * |θ| := fun n _ => by
    have := norm_ex_add_sub_le ((n : ℝ) * θ) θ
    rwa [show (n : ℝ) * θ + θ = ((n + 1 : ℕ) : ℝ) * θ by push_cast; ring] at this
  calc
    1 + ∑ n ∈ Ico P Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖
      ≤ 1 + ∑ _n ∈ Ico P Q, (2 * Real.pi * |θ|) := add_le_add le_rfl (sum_le_sum hstep)
    _ = 1 + ((Q - P : ℕ) : ℝ) * (2 * Real.pi * |θ|) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ = 1 + 2 * Real.pi * |θ| * ((Q : ℝ) - P) := by rw [Nat.cast_sub hPQ]; ring

private lemma norm_sum_primeLog_char_le {N Q q : ℕ} [NeZero q]
    (hq1 : 1 ≤ q) (hqN : q < N) (hNQ : N ≤ Q) (hQ2 : Q ≤ 2 * N)
    (htw : ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M), ψ ≠ 1 → ψ.IsPrimitive →
      ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
        ‖∑ n ∈ Ioc N t, twistedVM ψ n‖ ≤ (7 + Real.log M) * (N : ℝ) ^ (49 / 50 : ℝ))
    (hppN : 2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ))
    (θ : ℝ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖∑ p ∈ (Ioc N Q).filter Nat.Prime, χ p * ((Real.log p : ℂ) * ex ((p : ℝ) * θ))‖ ≤
      ((15 / 2 : ℝ) + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N) := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψ1 : χ.primitiveCharacter ≠ 1 := primitiveCharacter_ne_one hχ
  have hψprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hcond_le : χ.conductor ≤ q := Nat.le_of_dvd hq1 χ.conductor_dvd_level
  have hlog_cond : Real.log χ.conductor ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (by exact_mod_cast hcond_le)
  have hsum_eq : ∑ p ∈ (Ioc N Q).filter Nat.Prime, χ p * ((Real.log p : ℂ) * ex ((p : ℝ) * θ)) =
      ∑ n ∈ Ioc N Q,
        (if n.Prime then (Real.log n : ℂ) * χ.primitiveCharacter n else 0) *
          ex ((n : ℝ) * θ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hnp : n.Prime
    · simp only [if_pos hnp]
      have hqn : q < n := lt_trans hqN (mem_Ioc.mp hn).1
      rw [← primitiveCharacter_apply_prime χ hnp hq1 hqn]
      ring
    · simp only [if_neg hnp, zero_mul]
  have hpart : ∀ t, N ≤ t → t ≤ Q →
      ‖∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * χ.primitiveCharacter n else 0)‖ ≤
        ((15 / 2 : ℝ) + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) := by
    intro t hNt htQ
    have ht2 : t ≤ 2 * N := htQ.trans hQ2
    have hdecomp : ∑ n ∈ Ioc N t,
          (if n.Prime then (Real.log n : ℂ) * χ.primitiveCharacter n else 0) =
        ∑ n ∈ Ioc N t, twistedVM χ.primitiveCharacter n -
          ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n := by
      rw [← sum_filter_add_sum_filter_not (Ioc N t) Nat.Prime
        (fun n => twistedVM χ.primitiveCharacter n)]
      have hpr : ∑ n ∈ (Ioc N t).filter Nat.Prime, twistedVM χ.primitiveCharacter n =
          ∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * χ.primitiveCharacter n else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ => ?_
        by_cases hnp : n.Prime
        · simp only [if_pos hnp, twistedVM, vonMangoldt_apply_prime hnp]
          ring
        · simp only [if_neg hnp]
      rw [hpr, add_sub_cancel_right]
    have h7cond : 7 + Real.log χ.conductor ≤ 7 + Real.log q := by linarith only [hlog_cond]
    have h1 := (htw χ.conductor χ.primitiveCharacter hψ1 hψprim t hNt ht2).trans
      (mul_le_mul_of_nonneg_right h7cond (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    have h2 : ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n‖ ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := by
      have h2N1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 2 * N by omega)
      calc
        ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n‖
          ≤ ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime), vonMangoldt n :=
            (norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_twistedVM_le n)
        _ ≤ ∑ n ∈ (Ioc 0 (2 * N)).filter (fun n => ¬ n.Prime), vonMangoldt n :=
            sum_le_sum_of_subset_of_nonneg
              (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le N) ht2))
              (fun _ _ _ => vonMangoldt_nonneg)
        _ = Chebyshev.psi ((2 * N : ℕ) : ℝ) - Chebyshev.theta ((2 * N : ℕ) : ℝ) :=
            sum_vonMangoldt_not_prime_eq (2 * N)
        _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) := by
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using Chebyshev.psi_sub_theta_le h2N1
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := hppN
    rw [hdecomp]
    refine (norm_sub_le _ _).trans ?_
    linarith only [h1, h2]
  have hvar : ‖ex ((Q : ℝ) * θ)‖ +
      ∑ n ∈ Ico N Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤
      1 + 2 * Real.pi * |θ| * N := by
    refine (ex_variation_le hNQ θ).trans ?_
    have hQN : (Q : ℝ) - N ≤ N := by
      have : (Q : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hQ2
      linarith only [this]
    have hpiθ : 0 ≤ 2 * Real.pi * |θ| := by positivity
    nlinarith only [hQN, hpiθ]
  rw [hsum_eq]
  have hqr1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqr1
  exact (norm_sum_mul_le_of_partial
    (fun n => if n.Prime then (Real.log n : ℂ) * χ.primitiveCharacter n else 0)
    (fun n => ex ((n : ℝ) * θ)) hNQ hpart).trans
    (mul_le_mul_of_nonneg_left hvar (by positivity))

private lemma norm_sum_primeLog_sub_geom_le
    (hre_xi : ∀ q : RHTower.XiZeroCopy, ((q.1 : ℂ)).re ≤ stage2Exponent)
    {N Q : ℕ} (hx32 : (4294967296 : ℝ) ≤ (N : ℝ)) (hNQ : N ≤ Q) (hQ2 : Q ≤ 2 * N)
    (hvkN : 2 * (802 * (RHTower.xiLineTwoLogDerivConstant + 2) *
      (2 * (N : ℝ)) ^ stage2Exponent * Real.log (2 * (N : ℝ)) ^ 2) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ))
    (θ : ℝ) :
    ‖∑ p ∈ (Ioc N Q).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * θ) -
        ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N) := by
  have hprin_rw : ∑ p ∈ (Ioc N Q).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * θ) -
      ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ) =
      ∑ n ∈ Ioc N Q, (((if n.Prime then Real.log n else 0) - 1 : ℝ) : ℂ) * ex ((n : ℝ) * θ) := by
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hnp : n.Prime
    · simp only [if_pos hnp]
      push_cast
      ring
    · simp only [if_neg hnp]
      push_cast
      ring
  have hprin_part : ∀ t, N ≤ t → t ≤ Q →
      ‖∑ n ∈ Ioc N t, (((if n.Prime then Real.log n else 0) - 1 : ℝ) : ℂ)‖ ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := by
    intro t hNt htQ
    have ht2 : t ≤ 2 * N := htQ.trans hQ2
    have htr : (N : ℝ) ≤ t := by exact_mod_cast hNt
    have ht2r : (t : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ht2
    have ht32 : (4294967296 : ℝ) ≤ (t : ℝ) := hx32.trans htr
    have hsum_real : ∑ n ∈ Ioc N t, (((if n.Prime then Real.log n else 0) - 1 : ℝ) : ℂ) =
        (((Chebyshev.theta (t : ℝ) - (t : ℝ)) - (Chebyshev.theta (N : ℝ) - (N : ℝ)) : ℝ) : ℂ) := by
      have h1 : ∑ n ∈ Ioc N t, (((if n.Prime then Real.log n else 0) - 1 : ℝ) : ℂ) =
          (((∑ n ∈ Ioc N t, (if n.Prime then Real.log n else 0)) -
            ∑ _n ∈ Ioc N t, (1 : ℝ) : ℝ) : ℂ) := by
        push_cast
        rw [← sum_sub_distrib]
      rw [h1, sum_Ioc_primeLog_eq hNt, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
        Nat.cast_sub hNt]
      congr 1
      ring
    rw [hsum_real, Complex.norm_real, Real.norm_eq_abs]
    have hvk_t := abs_chebyshevTheta_sub_le_of_re_le hre_xi ht32
    have hvk_N := abs_chebyshevTheta_sub_le_of_re_le hre_xi hx32
    have hA0 := RHTower.xiLineTwoLogDerivConstant_nonneg
    have hmono_t : (t : ℝ) ^ stage2Exponent * Real.log (t : ℝ) ^ 2 ≤
        (2 * (N : ℝ)) ^ stage2Exponent * Real.log (2 * (N : ℝ)) ^ 2 :=
      mul_le_mul
        (Real.rpow_le_rpow (by linarith only [ht32]) ht2r (by unfold stage2Exponent; norm_num))
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith only [ht32]))
          (Real.log_le_log (by linarith only [ht32]) ht2r) 2)
        (sq_nonneg _) (by positivity)
    have hmono_N : (N : ℝ) ^ stage2Exponent * Real.log (N : ℝ) ^ 2 ≤
        (2 * (N : ℝ)) ^ stage2Exponent * Real.log (2 * (N : ℝ)) ^ 2 :=
      mul_le_mul
        (Real.rpow_le_rpow (by linarith only [hx32]) (by linarith only [hx32])
          (by unfold stage2Exponent; norm_num))
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hx32]))
          (Real.log_le_log (by linarith only [hx32]) (by linarith only [hx32])) 2)
        (sq_nonneg _) (by positivity)
    have hc : 0 ≤ 802 * (RHTower.xiLineTwoLogDerivConstant + 2) := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hmono_t hc
    have hm2 := mul_le_mul_of_nonneg_left hmono_N hc
    calc
      |(Chebyshev.theta (t : ℝ) - (t : ℝ)) - (Chebyshev.theta (N : ℝ) - (N : ℝ))|
        ≤ |Chebyshev.theta (t : ℝ) - (t : ℝ)| + |Chebyshev.theta (N : ℝ) - (N : ℝ)| := abs_sub _ _
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := by
        linarith only [hvk_t, hvk_N, hm1, hm2, hvkN]
  have hvar : ‖ex ((Q : ℝ) * θ)‖ +
      ∑ n ∈ Ico N Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤
      1 + 2 * Real.pi * |θ| * N := by
    refine (ex_variation_le hNQ θ).trans ?_
    have hQN : (Q : ℝ) - N ≤ N := by
      have : (Q : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hQ2
      linarith only [this]
    have hpiθ : 0 ≤ 2 * Real.pi * |θ| := by positivity
    nlinarith only [hQN, hpiθ]
  rw [hprin_rw]
  exact (norm_sum_mul_le_of_partial
    (fun n => (((if n.Prime then Real.log n else 0) - 1 : ℝ) : ℂ))
    (fun n => ex ((n : ℝ) * θ)) hNQ hprin_part).trans
    (mul_le_mul_of_nonneg_left hvar (by positivity))

/-- Phase-preserving polynomial-modulus major-arc theorem under `Re ρ ≤ 139987 / 160000`. -/
theorem exists_norm_sum_primeLog_majorArc_sub_le_of_re_le
    (hre_xi : ∀ q : RHTower.XiZeroCopy, ((q.1 : ℂ)).re ≤ stage2Exponent)
    (hre_dir : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 → χ.IsPrimitive →
      ∀ q : LZero χ, q.point.re ≤ 139987 / 160000) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ, ∀ Q : ℕ, N ≤ Q → Q ≤ 2 * N →
        ‖∑ p ∈ (Ioc N Q).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
          (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N) := by
  obtain ⟨N₁, htw⟩ := exists_norm_sum_twistedVM_le_of_re_le hre_dir
  have h_pp : ∀ᶠ x : ℝ in atTop,
      2 * Real.sqrt (2 * x) * Real.log (2 * x) ≤ (1 / 2 : ℝ) * x ^ (49 / 50 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (r := (24 / 50 : ℝ)) (by norm_num)).bound
      (c := (1 / 16 : ℝ)) (by norm_num)
    filter_upwards [h1, eventually_ge_atTop (4 : ℝ)] with x hx hx4
    have hlx : 0 < Real.log x := Real.log_pos (by linarith only [hx4])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlx.le,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx4]) _)] at hx
    have hl2 : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by linarith only [hx4])]
      have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith only [hx4])
      linarith only [this]
    have hs2 : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith only [hx4])]
      linarith only [hx4]
    have hexp : x ^ (1 / 2 : ℝ) * x ^ (24 / 50 : ℝ) = x ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add (by linarith only [hx4] : (0 : ℝ) < x)]; norm_num
    calc
      2 * Real.sqrt (2 * x) * Real.log (2 * x)
        ≤ 2 * (2 * x ^ (1 / 2 : ℝ)) * (2 * Real.log x) := by
          have h2hs : 2 * Real.sqrt (2 * x) ≤ 2 * (2 * x ^ (1 / 2 : ℝ)) := by linarith only [hs2]
          exact mul_le_mul h2hs hl2 (Real.log_nonneg (by linarith only [hx4])) (by positivity)
      _ = 8 * x ^ (1 / 2 : ℝ) * Real.log x := by ring
      _ ≤ 8 * x ^ (1 / 2 : ℝ) * ((1 / 16 : ℝ) * x ^ (24 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (1 / 2 : ℝ) * x ^ (49 / 50 : ℝ) := by
          rw [show 8 * x ^ (1 / 2 : ℝ) * ((1 / 16 : ℝ) * x ^ (24 / 50 : ℝ)) =
            (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) * x ^ (24 / 50 : ℝ)) by ring, hexp]
  have hC₀ : 0 < 1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent := by
    have := RHTower.xiLineTwoLogDerivConstant_nonneg
    positivity
  have h_vk : ∀ᶠ x : ℝ in atTop,
      2 * (802 * (RHTower.xiLineTwoLogDerivConstant + 2) *
        (2 * x) ^ stage2Exponent * Real.log (2 * x) ^ 2) ≤
        (1 / 2 : ℝ) * x ^ (49 / 50 : ℝ) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (by norm_num : (0 : ℝ) < 16813 / 160000)).bound
      (c := 1 / (8 * (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent)))
      (by positivity)
    filter_upwards [h1, eventually_ge_atTop (4 : ℝ)] with x hx hx4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log x)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx4]) _)] at hx
    have hl2 : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by linarith only [hx4])]
      have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith only [hx4])
      linarith only [this]
    have hl2_sq : Real.log (2 * x) ^ 2 ≤ 4 * Real.log x ^ 2 := by
      have h0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hx4])
      nlinarith only [hl2, h0]
    have h2x_pow : (2 * x) ^ stage2Exponent = (2 : ℝ) ^ stage2Exponent * x ^ stage2Exponent :=
      Real.mul_rpow (by norm_num) (by linarith only [hx4])
    have hexp : x ^ stage2Exponent * x ^ (16813 / 160000 : ℝ) = x ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add (by linarith only [hx4] : (0 : ℝ) < x)]
      unfold stage2Exponent
      norm_num
    have hCne : 1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent ≠ 0 :=
      hC₀.ne'
    calc
      2 * (802 * (RHTower.xiLineTwoLogDerivConstant + 2) *
          (2 * x) ^ stage2Exponent * Real.log (2 * x) ^ 2)
        = (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent) *
            x ^ stage2Exponent * Real.log (2 * x) ^ 2 := by
          rw [h2x_pow]; ring
      _ ≤ (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent) *
            x ^ stage2Exponent * (4 * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_left hl2_sq (mul_nonneg hC₀.le (Real.rpow_nonneg (by linarith only [hx4]) _))
      _ ≤ (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent) *
            x ^ stage2Exponent *
            (4 * (1 / (8 * (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) *
              (2 : ℝ) ^ stage2Exponent)) * x ^ (16813 / 160000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by norm_num))
            (mul_nonneg hC₀.le (Real.rpow_nonneg (by linarith only [hx4]) _))
      _ = (1 / 2 : ℝ) * (x ^ stage2Exponent * x ^ (16813 / 160000 : ℝ)) := by
          generalize 1604 * (RHTower.xiLineTwoLogDerivConstant + 2) * (2 : ℝ) ^ stage2Exponent = C
            at hCne ⊢
          field_simp
          ring
      _ = (1 / 2 : ℝ) * x ^ (49 / 50 : ℝ) := by rw [hexp]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually
      (h_pp.and (h_vk.and (eventually_ge_atTop (4294967296 : ℝ)))))
  refine ⟨max N₁ N₂, fun N hN a q hcop hq1 hqN θ Q hNQ hQ2 => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hppN, hvkN, hx32⟩ := hN₂ N ((le_max_right _ _).trans hN)
  haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
  have hqr1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hS_unit : ∀ p ∈ (Ioc N Q).filter Nat.Prime, IsUnit (p : ZMod q) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hqp : q < p := lt_trans hqN (mem_Ioc.mp hpI).1
    exact (ZMod.isUnit_iff_coprime p q).mpr ((Nat.Prime.coprime_iff_not_dvd hpp).mpr
      fun hd => not_le_of_gt hqp (Nat.le_of_dvd hq1 hd))
  have hphase_rw : ∑ p ∈ (Ioc N Q).filter Nat.Prime,
        (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) =
      ∑ p ∈ (Ioc N Q).filter Nat.Prime,
        addPhase ((ZMod.unitOfCoprime a hcop : (ZMod q)ˣ) : ZMod q) p *
          ((Real.log p : ℂ) * ex ((p : ℝ) * θ)) := by
    refine sum_congr rfl fun p _ => ?_
    rw [ZMod.coe_unitOfCoprime a hcop, addPhase_natCast, ← mul_assoc,
      mul_comm (ex _) (Real.log p : ℂ), mul_assoc, ← ex_add]
    congr 2
    have hq_ne : (q : ℝ) ≠ 0 := by linarith only [hqr1]
    field_simp
  have hD0 : 0 ≤ ((15 / 2 : ℝ) + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
      (1 + 2 * Real.pi * |θ| * N) := by
    have : 0 ≤ Real.log q := Real.log_nonneg hqr1
    positivity
  have hmaj := norm_sum_addPhase_sub_moebius_le (ZMod.unitOfCoprime a hcop)
    ((Ioc N Q).filter Nat.Prime) hS_unit
    (fun n => (Real.log n : ℂ) * ex ((n : ℝ) * θ)) hD0
    (fun χ hχ => norm_sum_primeLog_char_le hq1 hqN hNQ hQ2 (htw N hN1) hppN θ χ hχ)
  rw [← hphase_rw] at hmaj
  have hprin_le := norm_sum_primeLog_sub_geom_le hre_xi hx32 hNQ hQ2 hvkN θ
  have hcoeff_le : ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ))‖ ≤ (q : ℝ) := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    have hμ : |(moebius q : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := q)
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    exact (div_le_div₀ zero_le_one hμ zero_lt_one hφ1).trans ((div_one 1).trans_le hqr1)
  have hsplit_tot : ∑ p ∈ (Ioc N Q).filter Nat.Prime,
        (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
      (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ) =
      (∑ p ∈ (Ioc N Q).filter Nat.Prime,
          (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
        (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
          ∑ p ∈ (Ioc N Q).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * θ)) +
      (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
        (∑ p ∈ (Ioc N Q).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * θ) -
          ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)) := by
    ring
  rw [hsplit_tot]
  refine (norm_add_le _ _).trans ?_
  have h2_term : ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
      (∑ p ∈ (Ioc N Q).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * θ) -
        ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ))‖ ≤
      (q : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N)) := by
    rw [norm_mul]
    exact mul_le_mul hcoeff_le hprin_le (norm_nonneg _) (by positivity)
  calc
    _ ≤ (q : ℝ) * (((15 / 2 : ℝ) + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
          (1 + 2 * Real.pi * |θ| * N)) +
        (q : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N)) :=
      add_le_add hmaj h2_term
    _ = (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
          (1 + 2 * Real.pi * |θ| * N) := by ring

end

end GaloisForLFunctions.Goldbach.MajorArcs
