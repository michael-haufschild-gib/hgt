import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction

/-!
# Zero-Minor-Arc Band-Limited Majorant Quadratic Minorant, Even-Target Factor-of-`2` Identity, and `1 / η_M` `L²`-Inflation Barrier

On any discrete circle `ℤ/Rℤ` (`R ≥ 1`) with cyclic convolution
`(f *_R g)(M) = ∑_{a < R} f(a) g((M + R - a) % R)`:

1. **Exact cyclic-convolution square completion and zero-minor-arc major-arc quadratic minorant
   (`cyclicConv_eq_quadratic_minorant_add_excess_sq`, `quadratic_minorant_le_cyclicConv_of_le`,
   `bandlimited_quadratic_minorant_eq_majorArc_fourier_re`,
   `bandlimited_majorant_quadratic_minorant_le_dyadicGoldbachWeight`):**
   For every `M < R` and real sequences `w, W : ℕ → ℝ`,
   `(w *_R w)(M) = 2 (w *_R W)(M) - (W *_R W)(M) + ((W - w) *_R (W - w))(M)`.
   Whenever `w(n) ≤ W(n)` across `range R`, `2 (w *_R W)(M) - (W *_R W)(M) ≤ (w *_R w)(M)`.
   When `Ŵ(r) = 0` for all minor-arc indices `r ∈ (range R).filter (¬ P_maj ·)`, all minor-arc
   terms in `2 (w *_R W)(M) - (W *_R W)(M)` vanish identically, reducing the minorant purely to
   `Re((1 / R) ∑_{r ∈ filter P_maj} (2 ŵ(r) Ŵ(r) - Ŵ(r)²) e(-M r / R))`.

2. **Full-circle and even-target Selberg factor-of-`2` quadratic sum identities
   (`sum_quadratic_minorant_range_eq`, `sum_even_quadratic_minorant_eq`):**
   Summing `2 (w *_R W)(M) - (W *_R W)(M)` over `M ∈ range R` equals
   `(∑_{n < R} W(n)) (2 ∑_{n < R} w(n) - ∑_{n < R} W(n))`.
   Even after projecting exclusively onto even targets `2 K` on `R = 2 R'` (`R' ≥ 1`) for any
   odd-supported weight `w` (`∀ k < R', w (2 k) = 0`),
   `∑_{K < R'} (2 (w *_{2 R'} W)(2 K) - (W *_{2 R'} W)(2 K)) = W_odd (2 w_odd - W_odd) - W_even²`,
   which is strictly negative whenever `W_odd > 2 w_odd`.

3. **Universal `1 / η_M` `L²`-energy inflation and sub-logarithmic bandwidth negativity
   (`bandlimited_majorant_l2_inflation`, `bandlimited_nonneg_pointwise_le_card_div_mul_sum`,
   `sublog_bandlimited_majorant_quadratic_sum_neg`):**
   Every `P_maj`-bandlimited majorant `W ≥ w ≥ 0` satisfies
   `(∑_{n < R} w(n)²)² ≤ ((1 / R) ∑_{r ∈ filter P_maj} ‖ŵ(r)‖²) (∑_{n < R} W(n)²)`
   and `W(n) ≤ (|filter P_maj| / R) ∑_{m < R} W(m)`, forcing `∑_{m < R} W(m) > 2 ∑_{p ∈ P_N} log p`
   and negative total quadratic minorant across every sub-logarithmic major-arc set.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact Cyclic-Convolution Square Completion and Zero-Minor-Arc Quadratic Minorant -/

/-- Discrete cyclic convolution on `range R`: `(f *_R g)(M) = ∑_{a < R} f(a) g((M + R - a) % R)`. -/
def cyclicConv (R : ℕ) (f g : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ a ∈ range R, f a * g ((M + R - a) % R)

private lemma cyclicPartner_mem {R M a : ℕ} (hR : 0 < R) : (M + R - a) % R ∈ range R :=
  mem_range.mpr (Nat.mod_lt _ hR)

private lemma cyclicPartner_invol {R M a : ℕ} (hM : M < R) (ha : a < R) :
    (M + R - (M + R - a) % R) % R = a := by
  by_cases haM : a ≤ M
  · have h1 : (M + R - a) % R = M - a := by
      rw [show M + R - a = (M - a) + R by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show M + R - (M - a) = a + R by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]
  · have h1 : (M + R - a) % R = M + R - a := Nat.mod_eq_of_lt (by omega)
    rw [h1, show M + R - (M + R - a) = a by omega, Nat.mod_eq_of_lt ha]

/-- Commutativity of `cyclicConv R f g M` for `M < R`. -/
theorem cyclicConv_comm {R M : ℕ} (hM : M < R) (f g : ℕ → ℝ) :
    cyclicConv R f g M = cyclicConv R g f M := by
  have hR : 0 < R := by omega
  unfold cyclicConv
  refine sum_bij' (fun a _ => (M + R - a) % R) (fun b _ => (M + R - b) % R)
    (fun a _ => cyclicPartner_mem hR) (fun b _ => cyclicPartner_mem hR)
    (fun a ha => cyclicPartner_invol hM (mem_range.mp ha))
    (fun b hb => cyclicPartner_invol hM (mem_range.mp hb))
    (fun a ha => ?_)
  rw [cyclicPartner_invol hM (mem_range.mp ha), mul_comm]

/-- **Exact cyclic-convolution square-completion identity (`M < R`):**
`(w *_R w)(M) = 2 (w *_R W)(M) - (W *_R W)(M) + ((W - w) *_R (W - w))(M)`. -/
theorem cyclicConv_eq_quadratic_minorant_add_excess_sq {R M : ℕ} (hM : M < R)
    (w W : ℕ → ℝ) :
    cyclicConv R w w M =
      2 * cyclicConv R w W M - cyclicConv R W W M +
        cyclicConv R (fun n => W n - w n) (fun n => W n - w n) M := by
  have hcomm : cyclicConv R W w M = cyclicConv R w W M := cyclicConv_comm hM W w
  have hexpand :
      cyclicConv R (fun n => W n - w n) (fun n => W n - w n) M =
        cyclicConv R W W M - cyclicConv R w W M - cyclicConv R W w M + cyclicConv R w w M := by
    unfold cyclicConv
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  linarith

/-- **Pointwise majorant quadratic minorant inequality (`M < R`):**
whenever `w(n) ≤ W(n)` for all `n ∈ range R`,
`2 (w *_R W)(M) - (W *_R W)(M) ≤ (w *_R w)(M)`. -/
theorem quadratic_minorant_le_cyclicConv_of_le {R M : ℕ} (hM : M < R)
    {w W : ℕ → ℝ} (hle : ∀ n ∈ range R, w n ≤ W n) :
    2 * cyclicConv R w W M - cyclicConv R W W M ≤ cyclicConv R w w M := by
  have hR : 0 < R := by omega
  rw [cyclicConv_eq_quadratic_minorant_add_excess_sq hM w W]
  have hnn : 0 ≤ cyclicConv R (fun n => W n - w n) (fun n => W n - w n) M := by
    unfold cyclicConv
    refine sum_nonneg fun a ha => mul_nonneg ?_ ?_
    · linarith [hle a ha]
    · linarith [hle ((M + R - a) % R) (cyclicPartner_mem hR)]
  linarith

/-- Discrete Fourier transform of a real sequence on `range R`. -/
def realGridFourier (R : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℂ :=
  ∑ n ∈ range R, (f n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (R : ℝ))

/-- Exact discrete Fourier representation of `cyclicConv R f g M` (`M < R`). -/
theorem cyclicConv_eq_realGridFourier {R M : ℕ} (hM : M < R) (f g : ℕ → ℝ) :
    (cyclicConv R f g M : ℂ) =
      (1 / (R : ℂ)) * ∑ r ∈ range R,
        realGridFourier R f r * realGridFourier R g r * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) := by
  have hR0 : 0 < R := by omega
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hexp : ∀ r ∈ range R,
      realGridFourier R f r * realGridFourier R g r * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) =
        ∑ a ∈ range R, ∑ b ∈ range R,
          ((f a * g b : ℝ) : ℂ) *
            ex ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) := by
    intro r _
    unfold realGridFourier
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    have hph :
        ex ((a : ℝ) * (r : ℝ) / (R : ℝ)) * ex ((b : ℝ) * (r : ℝ) / (R : ℝ)) *
            ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) =
          ex ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul]
    calc
      (f a : ℂ) * ex ((a : ℝ) * (r : ℝ) / (R : ℝ)) *
          ((g b : ℂ) * ex ((b : ℝ) * (r : ℝ) / (R : ℝ))) *
          ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))
        = (f a : ℂ) * (g b : ℂ) *
            (ex ((a : ℝ) * (r : ℝ) / (R : ℝ)) * ex ((b : ℝ) * (r : ℝ) / (R : ℝ)) *
              ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))) := by ring
      _ = (f a : ℂ) * (g b : ℂ) *
            ex ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) := by rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ a ∈ range R,
      ∑ r ∈ range R, ∑ b ∈ range R,
          ((f a * g b : ℝ) : ℂ) *
            ex ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) =
        (R : ℂ) * ((f a * g ((M + R - a) % R) : ℝ) : ℂ) := by
    intro a ha
    have ha_lt : a < R := mem_range.mp ha
    rw [sum_comm]
    have hrow : ∀ b ∈ range R,
        ∑ r ∈ range R,
            ((f a * g b : ℝ) : ℂ) *
              ex ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) =
          if b = (M + R - a) % R then (R : ℂ) * ((f a * g b : ℝ) : ℂ) else 0 := by
      intro b hb
      have hb_lt : b < R := mem_range.mp hb
      rw [← mul_sum]
      by_cases hab : a + b < R + M
      · have hd : |(((a + b : ℕ) : ℤ) - (M : ℤ))| < (R : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [sum_ex_mul_div hR0 hd]
        by_cases hbeq : b = (M + R - a) % R
        · have habM : a + b = M := by
            by_cases haM : a ≤ M
            · have hp : (M + R - a) % R = M - a := by
                rw [show M + R - a = (M - a) + R by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              omega
            · have hp : (M + R - a) % R = M + R - a := Nat.mod_eq_of_lt (by omega)
              omega
          have hzeq : (((a + b : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
          rw [if_pos hzeq, if_pos hbeq, mul_comm]
        · have habM : a + b ≠ M := by
            intro hsum
            apply hbeq
            have haM : a ≤ M := by omega
            rw [show M + R - a = (M - a) + R by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hzne : (((a + b : ℕ) : ℤ) - (M : ℤ)) ≠ 0 := by omega
          rw [if_neg hzne, if_neg hbeq, mul_zero]
      · have hshift : ∀ r ∈ range R,
            ex ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) =
              ex ((((a + b : ℕ) : ℤ) - ((R + M : ℕ) : ℤ) : ℤ) * (r : ℝ) / (R : ℝ)) := by
          intro r _
          have harg :
              ((((a + b : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R : ℝ) =
                ((((a + b : ℕ) : ℤ) - ((R + M : ℕ) : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R : ℝ) +
                  ((r : ℤ) : ℝ) := by
            push_cast
            field_simp [hRr]
            ring
          rw [harg, ex_add_int]
        rw [sum_congr rfl hshift]
        have hd : |(((a + b : ℕ) : ℤ) - ((R + M : ℕ) : ℤ))| < (R : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [sum_ex_mul_div hR0 hd]
        by_cases hbeq : b = (M + R - a) % R
        · have habRM : a + b = R + M := by
            by_cases haM : a ≤ M
            · have hp : (M + R - a) % R = M - a := by
                rw [show M + R - a = (M - a) + R by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              omega
            · have hp : (M + R - a) % R = M + R - a := Nat.mod_eq_of_lt (by omega)
              omega
          have hzeq : (((a + b : ℕ) : ℤ) - ((R + M : ℕ) : ℤ)) = 0 := by omega
          rw [if_pos hzeq, if_pos hbeq, mul_comm]
        · have habRM : a + b ≠ R + M := by
            intro hsum
            apply hbeq
            have haM : M < a := by omega
            rw [Nat.mod_eq_of_lt (by omega : M + R - a < R)]
            omega
          have hzne : (((a + b : ℕ) : ℤ) - ((R + M : ℕ) : ℤ)) ≠ 0 := by omega
          rw [if_neg hzne, if_neg hbeq, mul_zero]
    rw [sum_congr rfl hrow, sum_ite_eq' (range R) ((M + R - a) % R),
      if_pos (cyclicPartner_mem hR0)]
  rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hRc]
  unfold cyclicConv
  push_cast
  rfl

/-- **Zero-minor-arc Fourier reduction of `2 (w *_R W)(M) - (W *_R W)(M)` (`M < R`):**
whenever `Ŵ(r) = 0` for all `r ∈ (range R).filter (¬ P_maj ·)`, the quadratic minorant equals its
pure major-arc Fourier integral identically. -/
theorem bandlimited_quadratic_minorant_eq_majorArc_fourier_re {R M : ℕ} (hM : M < R)
    (P_maj : ℕ → Prop) (w W : ℕ → ℝ)
    (hsupp : ∀ r ∈ (range R).filter (fun r => ¬ P_maj r), realGridFourier R W r = 0) :
    2 * cyclicConv R w W M - cyclicConv R W W M =
      ((1 / (R : ℂ)) * ∑ r ∈ (range R).filter P_maj,
        (2 * realGridFourier R w r * realGridFourier R W r - realGridFourier R W r ^ 2) *
          ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))).re := by
  have h1 := congrArg Complex.re (cyclicConv_eq_realGridFourier hM w W)
  have h2 := congrArg Complex.re (cyclicConv_eq_realGridFourier hM W W)
  rw [Complex.ofReal_re] at h1 h2
  have hcomb :
      ((2 * cyclicConv R w W M - cyclicConv R W W M : ℝ) : ℂ).re =
        ((1 / (R : ℂ)) * ∑ r ∈ range R,
          (2 * realGridFourier R w r * realGridFourier R W r - realGridFourier R W r ^ 2) *
            ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))).re := by
    rw [Complex.ofReal_re, h1, h2]
    have hlin :
        (2 : ℂ) * ((1 / (R : ℂ)) * ∑ r ∈ range R,
            realGridFourier R w r * realGridFourier R W r *
              ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))) -
          ((1 / (R : ℂ)) * ∑ r ∈ range R,
            realGridFourier R W r * realGridFourier R W r *
              ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))) =
        (1 / (R : ℂ)) * ∑ r ∈ range R,
          (2 * realGridFourier R w r * realGridFourier R W r - realGridFourier R W r ^ 2) *
            ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) := by
      rw [← mul_assoc, mul_comm (2 : ℂ) (1 / (R : ℂ)), mul_assoc, ← mul_sub, mul_sum,
        ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun r _ => by ring
    have hre_two :
        ∀ z : ℂ, 2 * z.re = ((2 : ℂ) * z).re := fun z => by
      simp [Complex.mul_re]
    rw [hre_two, ← Complex.sub_re, hlin]
  rw [Complex.ofReal_re] at hcomb
  rw [hcomb]
  have hsplit := (sum_filter_add_sum_filter_not (range R) P_maj
    (fun r =>
      (2 * realGridFourier R w r * realGridFourier R W r - realGridFourier R W r ^ 2) *
        ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))))).symm
  have hminor_zero :
      ∑ r ∈ (range R).filter (fun r => ¬ P_maj r),
        (2 * realGridFourier R w r * realGridFourier R W r - realGridFourier R W r ^ 2) *
          ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    rw [hsupp r hr]
    ring
  rw [hsplit, hminor_zero, add_zero]

/-- Dyadic prime log sequence `w_N(n) = log n` on primes in `(N, 2 N]`, and `0` otherwise. -/
def dyadicPrimeLogSeq (N n : ℕ) : ℝ :=
  if N < n ∧ n ≤ 2 * N ∧ n.Prime then Real.log (n : ℝ) else 0

theorem realGridFourier_dyadicPrimeLogSeq {R N : ℕ} (hRN : 2 * N < R) (r : ℕ) :
    realGridFourier R (dyadicPrimeLogSeq N) r = dyadicPrimeGridSum R N r := by
  unfold realGridFourier dyadicPrimeGridSum dyadicPrimeLogSeq
  have hset : (Ioc N (2 * N)).filter Nat.Prime =
      (range R).filter (fun n => N < n ∧ n ≤ 2 * N ∧ n.Prime) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_range]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, h2, hp⟩,
      fun ⟨_, h1, h2, hp⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
  rw [hset, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : N < n ∧ n ≤ 2 * N ∧ n.Prime
  · simp [hn]
  · simp [hn]

/-- **Zero-minor-arc major-arc quadratic minorant for `dyadicGoldbachWeight N M` (`4 N < R`, `M < R`):**
for any `P_maj`-bandlimited majorant `W ≥ dyadicPrimeLogSeq N` on `range R`,
`Re((1 / R) ∑_{r ∈ filter P_maj} (2 S_{R, N}(r) Ŵ(r) - Ŵ(r)²) e(-M r / R)) ≤ dyadicGoldbachWeight N M`. -/
theorem bandlimited_majorant_quadratic_minorant_le_dyadicGoldbachWeight
    {R N M : ℕ} (hRN : 4 * N < R) (hMR : M < R) (P_maj : ℕ → Prop) (W : ℕ → ℝ)
    (hle : ∀ n ∈ range R, dyadicPrimeLogSeq N n ≤ W n)
    (hsupp : ∀ r ∈ (range R).filter (fun r => ¬ P_maj r), realGridFourier R W r = 0) :
    ((1 / (R : ℂ)) * ∑ r ∈ (range R).filter P_maj,
        (2 * dyadicPrimeGridSum R N r * realGridFourier R W r - realGridFourier R W r ^ 2) *
          ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))).re ≤
      dyadicGoldbachWeight N M := by
  have h2N : 2 * N < R := by omega
  have hfour_w :
      ∑ r ∈ (range R).filter P_maj,
          (2 * dyadicPrimeGridSum R N r * realGridFourier R W r - realGridFourier R W r ^ 2) *
            ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) =
        ∑ r ∈ (range R).filter P_maj,
          (2 * realGridFourier R (dyadicPrimeLogSeq N) r * realGridFourier R W r -
              realGridFourier R W r ^ 2) *
            ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) :=
    sum_congr rfl fun r _ => by rw [realGridFourier_dyadicPrimeLogSeq h2N r]
  rw [hfour_w, ← bandlimited_quadratic_minorant_eq_majorArc_fourier_re hMR P_maj
    (dyadicPrimeLogSeq N) W hsupp]
  have hgw_eq : cyclicConv R (dyadicPrimeLogSeq N) (dyadicPrimeLogSeq N) M =
      dyadicGoldbachWeight N M := by
    apply Complex.ofReal_injective
    rw [cyclicConv_eq_realGridFourier hMR, dyadicGoldbach_eq_grid_fourier hRN hMR]
    congr 1
    exact sum_congr rfl fun r _ => by rw [realGridFourier_dyadicPrimeLogSeq h2N r, sq]
  rw [← hgw_eq]
  exact quadratic_minorant_le_cyclicConv_of_le hMR hle

/-! ## §2. Full-Circle and Even-Target Selberg Factor-of-`2` Quadratic Sum Identities -/

private lemma sum_cyclicConv_range_eq {R : ℕ} (hR : 0 < R) (f g : ℕ → ℝ) :
    ∑ M ∈ range R, cyclicConv R f g M = (∑ a ∈ range R, f a) * (∑ b ∈ range R, g b) := by
  unfold cyclicConv
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have ha_lt : a < R := mem_range.mp ha
  rw [← mul_sum]
  congr 1
  refine sum_bij' (fun M _ => (M + R - a) % R) (fun b _ => (b + a) % R)
    (fun _ _ => Nat.mod_lt _ hR |> mem_range.mpr)
    (fun _ _ => Nat.mod_lt _ hR |> mem_range.mpr)
    (fun M hM => ?_) (fun b hb => ?_) (fun _ _ => rfl)
  · have hM_lt : M < R := mem_range.mp hM
    by_cases haM : a ≤ M
    · have h1 : (M + R - a) % R = M - a := by
        rw [show M + R - a = (M - a) + R by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : M - a < R)]
      rw [h1, show M - a + a = M by omega, Nat.mod_eq_of_lt hM_lt]
    · have h1 : (M + R - a) % R = M + R - a := Nat.mod_eq_of_lt (by omega : M + R - a < R)
      rw [h1, show M + R - a + a = M + R by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hM_lt]
  · have hb_lt : b < R := mem_range.mp hb
    by_cases hba : b + a < R
    · have h1 : (b + a) % R = b + a := Nat.mod_eq_of_lt hba
      rw [h1, show b + a + R - a = b + R by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
    · have hsub : (b + a) % R = b + a - R :=
        calc
          (b + a) % R = ((b + a - R) + R) % R := by congr 1; omega
          _ = b + a - R := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b + a - R < R)]
      rw [hsub, show b + a - R + R - a = b by omega, Nat.mod_eq_of_lt hb_lt]

/-- **Full-circle Selberg factor-of-`2` quadratic sum identity (`R ≥ 1`):**
`∑_{M < R} (2 (w *_R W)(M) - (W *_R W)(M)) = (∑_{n < R} W(n)) (2 ∑_{n < R} w(n) - ∑_{n < R} W(n))`. -/
theorem sum_quadratic_minorant_range_eq {R : ℕ} (hR : 0 < R) (w W : ℕ → ℝ) :
    ∑ M ∈ range R, (2 * cyclicConv R w W M - cyclicConv R W W M) =
      (∑ n ∈ range R, W n) * (2 * ∑ n ∈ range R, w n - ∑ n ∈ range R, W n) := by
  rw [sum_sub_distrib, ← mul_sum, sum_cyclicConv_range_eq hR w W,
    sum_cyclicConv_range_eq hR W W]
  ring

private lemma sum_range_two_mul (F : ℕ → ℝ) :
    ∀ m : ℕ, ∑ a ∈ range (2 * m), F a = ∑ j ∈ range m, (F (2 * j) + F (2 * j + 1))
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sum_range_succ, sum_range_succ,
        sum_range_two_mul F m, sum_range_succ]
      ring

private lemma sum_even_partner_even_idx {R' j : ℕ} (hR' : 0 < R') (hj : j < R') (g : ℕ → ℝ) :
    ∑ K ∈ range R', g ((2 * K + 2 * R' - 2 * j) % (2 * R')) =
      ∑ u ∈ range R', g (2 * u) := by
  let fwd : ℕ → ℕ := fun K => if j ≤ K then K - j else K + R' - j
  let bwd : ℕ → ℕ := fun u => if u + j < R' then u + j else u + j - R'
  refine sum_bij' (fun K _ => fwd K) (fun u _ => bwd u)
    (fun K hK => ?_) (fun u hu => ?_) (fun K hK => ?_) (fun u hu => ?_) (fun K hK => ?_)
  · have hK_lt := mem_range.mp hK; rw [mem_range]; dsimp only [fwd]; split_ifs <;> omega
  · have hu_lt := mem_range.mp hu; rw [mem_range]; dsimp only [bwd]; split_ifs <;> omega
  · have hK_lt := mem_range.mp hK; dsimp only [fwd, bwd]; split_ifs <;> omega
  · have hu_lt := mem_range.mp hu; dsimp only [fwd, bwd]; split_ifs <;> omega
  · have hK_lt := mem_range.mp hK
    dsimp only [fwd]
    by_cases hjK : j ≤ K
    · rw [if_pos hjK]
      have hmod : (2 * K + 2 * R' - 2 * j) % (2 * R') = 2 * (K - j) := by
        rw [show 2 * K + 2 * R' - 2 * j = 2 * (K - j) + 2 * R' by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
    · rw [if_neg hjK]
      have hmod : (2 * K + 2 * R' - 2 * j) % (2 * R') = 2 * (K + R' - j) := by
        rw [show 2 * K + 2 * R' - 2 * j = 2 * (K + R' - j) by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod]

private lemma sum_even_partner_odd_idx {R' j : ℕ} (hR' : 0 < R') (hj : j < R') (g : ℕ → ℝ) :
    ∑ K ∈ range R', g ((2 * K + 2 * R' - (2 * j + 1)) % (2 * R')) =
      ∑ u ∈ range R', g (2 * u + 1) := by
  let fwd : ℕ → ℕ := fun K => if j < K then K - 1 - j else K + R' - 1 - j
  let bwd : ℕ → ℕ := fun u => if u + j + 1 < R' then u + j + 1 else u + j + 1 - R'
  refine sum_bij' (fun K _ => fwd K) (fun u _ => bwd u)
    (fun K hK => ?_) (fun u hu => ?_) (fun K hK => ?_) (fun u hu => ?_) (fun K hK => ?_)
  · have hK_lt := mem_range.mp hK; rw [mem_range]; dsimp only [fwd]; split_ifs <;> omega
  · have hu_lt := mem_range.mp hu; rw [mem_range]; dsimp only [bwd]; split_ifs <;> omega
  · have hK_lt := mem_range.mp hK; dsimp only [fwd, bwd]; split_ifs <;> omega
  · have hu_lt := mem_range.mp hu; dsimp only [fwd, bwd]; split_ifs <;> omega
  · have hK_lt := mem_range.mp hK
    dsimp only [fwd]
    by_cases hjK : j < K
    · rw [if_pos hjK]
      have hmod : (2 * K + 2 * R' - (2 * j + 1)) % (2 * R') = 2 * (K - 1 - j) + 1 := by
        rw [show 2 * K + 2 * R' - (2 * j + 1) = (2 * (K - 1 - j) + 1) + 2 * R' by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
    · rw [if_neg hjK]
      have hmod : (2 * K + 2 * R' - (2 * j + 1)) % (2 * R') = 2 * (K + R' - 1 - j) + 1 := by
        rw [show 2 * K + 2 * R' - (2 * j + 1) = 2 * (K + R' - 1 - j) + 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod]

private lemma sum_even_cyclicConv_eq {R' : ℕ} (hR' : 0 < R') (f g : ℕ → ℝ) :
    ∑ K ∈ range R', cyclicConv (2 * R') f g (2 * K) =
      (∑ j ∈ range R', f (2 * j)) * (∑ u ∈ range R', g (2 * u)) +
        (∑ j ∈ range R', f (2 * j + 1)) * (∑ u ∈ range R', g (2 * u + 1)) := by
  unfold cyclicConv
  rw [sum_comm, sum_range_two_mul]
  rw [sum_add_distrib]
  congr 1
  · rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, sum_even_partner_even_idx hR' (mem_range.mp hj) g]
  · rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, sum_even_partner_odd_idx hR' (mem_range.mp hj) g]

/-- **Even-target Selberg factor-of-`2` quadratic sum identity (`R = 2 R'`, `R' ≥ 1`):**
for any odd-supported sequence `w` (`∀ j < R', w (2 j) = 0`), projecting onto even targets `2 K`
satisfies
`∑_{K < R'} (2 (w *_{2 R'} W)(2 K) - (W *_{2 R'} W)(2 K)) = W_odd (2 w_odd - W_odd) - W_even²`,
so putting arbitrary weight on even integers cannot escape the factor-of-`2` odd-mass threshold. -/
theorem sum_even_quadratic_minorant_eq {R' : ℕ} (hR' : 0 < R') {w : ℕ → ℝ} (W : ℕ → ℝ)
    (hw_even : ∀ j ∈ range R', w (2 * j) = 0) :
    ∑ K ∈ range R', (2 * cyclicConv (2 * R') w W (2 * K) - cyclicConv (2 * R') W W (2 * K)) =
      (∑ j ∈ range R', W (2 * j + 1)) *
          (2 * ∑ j ∈ range R', w (2 * j + 1) - ∑ j ∈ range R', W (2 * j + 1)) -
        (∑ j ∈ range R', W (2 * j)) ^ 2 := by
  have hw0 : ∑ j ∈ range R', w (2 * j) = 0 := sum_eq_zero hw_even
  rw [sum_sub_distrib, ← mul_sum, sum_even_cyclicConv_eq hR' w W,
    sum_even_cyclicConv_eq hR' W W, hw0, zero_mul, zero_add]
  ring

/-! ## §3. Universal `1 / η_M` `L²`-Energy Inflation and Sub-Logarithmic Bandwidth Negativity -/

private lemma realGridFourier_inversion {R n : ℕ} (hn : n < R) (W : ℕ → ℝ) :
    (W n : ℂ) =
      (1 / (R : ℂ)) * ∑ r ∈ range R,
        realGridFourier R W r * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ))) := by
  have hR0 : 0 < R := by omega
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hexp : ∀ r ∈ range R,
      realGridFourier R W r * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ))) =
        ∑ m ∈ range R,
          (W m : ℂ) * ex ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R : ℝ)) := by
    intro r _
    unfold realGridFourier
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← ex_add]
    congr 2
    push_cast
    ring
  rw [sum_congr rfl hexp, sum_comm]
  have hrow : ∀ m ∈ range R,
      ∑ r ∈ range R,
          (W m : ℂ) * ex ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R : ℝ)) =
        if m = n then (R : ℂ) * (W m : ℂ) else 0 := by
    intro m hm
    have hm_lt : m < R := mem_range.mp hm
    rw [← mul_sum]
    have hd : |((m : ℤ) - (n : ℤ))| < (R : ℤ) := by rw [abs_lt]; constructor <;> omega
    rw [sum_ex_mul_div hR0 hd]
    by_cases hmn : m = n
    · subst hmn
      rw [if_pos (sub_self _), if_pos rfl, mul_comm]
    · have hzne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      rw [if_neg hzne, if_neg hmn, mul_zero]
  rw [sum_congr rfl hrow, sum_ite_eq' (range R) n, if_pos (mem_range.mpr hn),
    one_div, inv_mul_cancel_left₀ hRc]

private lemma sum_norm_sq_realGridFourier {R : ℕ} (hR : 0 < R) (W : ℕ → ℝ) :
    ∑ r ∈ range R, ‖realGridFourier R W r‖ ^ 2 =
      (R : ℝ) * ∑ n ∈ range R, (W n) ^ 2 := by
  have hpars := sum_normSq_eq hR le_rfl (fun n => (W n : ℂ))
  have hlhs : ∑ r ∈ range R, ‖realGridFourier R W r‖ ^ 2 =
      ∑ r ∈ range R, Complex.normSq
        (∑ n ∈ range R, (W n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (R : ℝ))) :=
    sum_congr rfl fun r _ => by rw [realGridFourier, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ n ∈ range R, Complex.normSq (W n : ℂ) = ∑ n ∈ range R, (W n) ^ 2 :=
    sum_congr rfl fun n _ => by rw [Complex.normSq_ofReal, sq]
  rw [hlhs, hpars, hrhs]

/-- **Universal `1 / η_M` `L²`-energy inflation for band-limited majorants (`R ≥ 1`):**
every `P_maj`-bandlimited real majorant `W` (`0 ≤ w(n) ≤ W(n)` on `range R`, `Ŵ(r) = 0` outside
`(range R).filter P_maj`) satisfies
`(∑_{n < R} w(n)²)² ≤ ((1 / R) ∑_{r ∈ filter P_maj} ‖ŵ(r)‖²) (∑_{n < R} W(n)²)`. -/
theorem bandlimited_majorant_l2_inflation {R : ℕ} (hR : 0 < R) (P_maj : ℕ → Prop)
    (w W : ℕ → ℝ) (hw_nn : ∀ n ∈ range R, 0 ≤ w n)
    (hle : ∀ n ∈ range R, w n ≤ W n)
    (hsupp : ∀ r ∈ (range R).filter (fun r => ¬ P_maj r), realGridFourier R W r = 0) :
    (∑ n ∈ range R, (w n) ^ 2) ^ 2 ≤
      ((1 / (R : ℝ)) * ∑ r ∈ (range R).filter P_maj, ‖realGridFourier R w r‖ ^ 2) *
        (∑ n ∈ range R, (W n) ^ 2) := by
  have hRr_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hw2_le_wW : ∑ n ∈ range R, (w n) ^ 2 ≤ ∑ n ∈ range R, w n * W n := by
    refine sum_le_sum fun n hn => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hle n hn) (hw_nn n hn)
  have hplanch :
      ((∑ n ∈ range R, w n * W n : ℝ) : ℂ) =
        (1 / (R : ℂ)) * ∑ r ∈ (range R).filter P_maj,
          realGridFourier R W r * (starRingEnd ℂ) (realGridFourier R w r) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ n ∈ range R,
        ((w n * W n : ℝ) : ℂ) =
          (1 / (R : ℂ)) * ∑ r ∈ range R,
            realGridFourier R W r * ((w n : ℂ) * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ)))) := by
      intro n hn
      rw [Complex.ofReal_mul, realGridFourier_inversion (mem_range.mp hn) W,
        ← mul_assoc, mul_comm (w n : ℂ) (1 / (R : ℂ)), mul_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun r _ => by ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    congr 1
    have hconj_w : ∀ r ∈ range R,
        ∑ n ∈ range R,
            realGridFourier R W r * ((w n : ℂ) * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ)))) =
          realGridFourier R W r * (starRingEnd ℂ) (realGridFourier R w r) := by
      intro r _
      rw [← mul_sum]
      congr 1
      unfold realGridFourier
      rw [map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_ex]
    rw [sum_congr rfl hconj_w, ← sum_filter_add_sum_filter_not (range R) P_maj]
    have hmin0 :
        ∑ r ∈ (range R).filter (fun r => ¬ P_maj r),
            realGridFourier R W r * (starRingEnd ℂ) (realGridFourier R w r) = 0 :=
      sum_eq_zero fun r hr => by rw [hsupp r hr, zero_mul]
    rw [hmin0, add_zero]
  have hwW_le_cs :
      ∑ n ∈ range R, w n * W n ≤
        (1 / (R : ℝ)) * ∑ r ∈ (range R).filter P_maj,
          ‖realGridFourier R w r‖ * ‖realGridFourier R W r‖ := by
    have hre := congrArg Complex.re hplanch
    rw [Complex.ofReal_re] at hre
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    refine sum_le_sum fun r _ => ?_
    rw [norm_mul, RingHomIsometric.norm_map, mul_comm]
  have hw2_nn : 0 ≤ ∑ n ∈ range R, (w n) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le :
      (∑ n ∈ range R, (w n) ^ 2) ^ 2 ≤
        ((1 / (R : ℝ)) ^ 2) *
          ((∑ r ∈ (range R).filter P_maj, ‖realGridFourier R w r‖ ^ 2) *
            (∑ r ∈ (range R).filter P_maj, ‖realGridFourier R W r‖ ^ 2)) := by
    calc
      (∑ n ∈ range R, (w n) ^ 2) ^ 2
        ≤ ((1 / (R : ℝ)) * ∑ r ∈ (range R).filter P_maj,
            ‖realGridFourier R w r‖ * ‖realGridFourier R W r‖) ^ 2 :=
          pow_le_pow_left₀ hw2_nn (hw2_le_wW.trans hwW_le_cs) 2
      _ = ((1 / (R : ℝ)) ^ 2) *
            (∑ r ∈ (range R).filter P_maj,
              ‖realGridFourier R w r‖ * ‖realGridFourier R W r‖) ^ 2 := by ring
      _ ≤ ((1 / (R : ℝ)) ^ 2) *
            ((∑ r ∈ (range R).filter P_maj, ‖realGridFourier R w r‖ ^ 2) *
              (∑ r ∈ (range R).filter P_maj, ‖realGridFourier R W r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (sum_mul_sq_le_sq_mul_sq ((range R).filter P_maj)
              (fun r => ‖realGridFourier R w r‖) (fun r => ‖realGridFourier R W r‖))
            (sq_nonneg _)
  have hW_pars :
      ∑ r ∈ (range R).filter P_maj, ‖realGridFourier R W r‖ ^ 2 ≤
        (R : ℝ) * ∑ n ∈ range R, (W n) ^ 2 := by
    calc
      ∑ r ∈ (range R).filter P_maj, ‖realGridFourier R W r‖ ^ 2
        ≤ ∑ r ∈ range R, ‖realGridFourier R W r‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = (R : ℝ) * ∑ n ∈ range R, (W n) ^ 2 := sum_norm_sq_realGridFourier hR W
  calc
    (∑ n ∈ range R, (w n) ^ 2) ^ 2
      ≤ ((1 / (R : ℝ)) ^ 2) *
          ((∑ r ∈ (range R).filter P_maj, ‖realGridFourier R w r‖ ^ 2) *
            ((R : ℝ) * ∑ n ∈ range R, (W n) ^ 2)) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hW_pars (sum_nonneg fun _ _ => sq_nonneg _))
          (sq_nonneg _))
    _ = ((1 / (R : ℝ)) * ∑ r ∈ (range R).filter P_maj, ‖realGridFourier R w r‖ ^ 2) *
          (∑ n ∈ range R, (W n) ^ 2) := by
        field_simp [hRr_pos.ne']

/-- **Pointwise-to-`L¹` uncertainty bound for nonnegative band-limited sequences (`n < R`):**
if `W(m) ≥ 0` across `range R` and `Ŵ(r) = 0` outside `(range R).filter P_maj`, then
`W(n) ≤ (|filter P_maj| / R) ∑_{m < R} W(m)`. -/
theorem bandlimited_nonneg_pointwise_le_card_div_mul_sum {R n : ℕ} (hn : n < R)
    (P_maj : ℕ → Prop) (W : ℕ → ℝ) (hW_nn : ∀ m ∈ range R, 0 ≤ W m)
    (hsupp : ∀ r ∈ (range R).filter (fun r => ¬ P_maj r), realGridFourier R W r = 0) :
    W n ≤ ((((range R).filter P_maj).card : ℝ) / (R : ℝ)) * ∑ m ∈ range R, W m := by
  have hinv := congrArg Complex.re (realGridFourier_inversion hn W)
  rw [Complex.ofReal_re] at hinv
  have hsplit := (sum_filter_add_sum_filter_not (range R) P_maj
    (fun r => realGridFourier R W r * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ))))).symm
  have hmin0 :
      ∑ r ∈ (range R).filter (fun r => ¬ P_maj r),
          realGridFourier R W r * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ))) = 0 :=
    sum_eq_zero fun r hr => by rw [hsupp r hr, zero_mul]
  rw [hsplit, hmin0, add_zero] at hinv
  have hfour_le : ∀ r : ℕ, ‖realGridFourier R W r‖ ≤ ∑ m ∈ range R, W m := by
    intro r
    unfold realGridFourier
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg (hW_nn m hm)]
  rw [hinv]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    (1 / (R : ℝ)) *
        ‖∑ r ∈ (range R).filter P_maj,
          realGridFourier R W r * ex (-((n : ℝ) * (r : ℝ) / (R : ℝ)))‖
      ≤ (1 / (R : ℝ)) *
          ∑ r ∈ (range R).filter P_maj, (∑ m ∈ range R, W m) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_))
          (by positivity)
        rw [norm_mul, norm_ex, mul_one]
        exact hfour_le r
    _ = ((((range R).filter P_maj).card : ℝ) / (R : ℝ)) * ∑ m ∈ range R, W m := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- **Sub-logarithmic bandwidth quadratic-minorant collapse:**
whenever `(Ioc N (2 N)).filter Nat.Prime` contains at least one prime `p₀` (`N ≥ 2`, `4 N < R`) and
`2 |filter P_maj| (∑_{N < p ≤ 2 N} log p) ≤ R log N`, every `P_maj`-bandlimited majorant
`W ≥ dyadicPrimeLogSeq N` on `range R` violates the Selberg factor-of-`2` mass threshold
(`2 ∑_{N < p ≤ 2 N} log p < ∑_{m < R} W(m)`) and has strictly negative total quadratic minorant
`∑_{M < R} (2 (dyadicPrimeLogSeq N *_R W)(M) - (W *_R W)(M)) < 0`. -/
theorem sublog_bandlimited_majorant_quadratic_sum_neg {R N p₀ : ℕ}
    (hN2 : 2 ≤ N) (hRN : 4 * N < R)
    (hp₀ : p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime)
    (P_maj : ℕ → Prop)
    (hcard : 2 * (((range R).filter P_maj).card : ℝ) *
        (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (R : ℝ) * Real.log (N : ℝ))
    (W : ℕ → ℝ) (hle : ∀ n ∈ range R, dyadicPrimeLogSeq N n ≤ W n)
    (hsupp : ∀ r ∈ (range R).filter (fun r => ¬ P_maj r), realGridFourier R W r = 0) :
    2 * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)) < ∑ m ∈ range R, W m ∧
      ∑ M ∈ range R, (2 * cyclicConv R (dyadicPrimeLogSeq N) W M - cyclicConv R W W M) < 0 := by
  have hR0 : 0 < R := by omega
  have hRr_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR0
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hw_nn : ∀ m ∈ range R, 0 ≤ dyadicPrimeLogSeq N m := by
    intro m _
    unfold dyadicPrimeLogSeq
    split_ifs with hm
    · exact Real.log_nonneg (by exact_mod_cast hm.2.2.one_lt.le)
    · norm_num
  have hW_nn : ∀ m ∈ range R, 0 ≤ W m := fun m hm => (hw_nn m hm).trans (hle m hm)
  obtain ⟨hp₀_ioc, hp₀_pr⟩ := mem_filter.mp hp₀
  obtain ⟨hp₀_gt, hp₀_le⟩ := mem_Ioc.mp hp₀_ioc
  have hp₀_lt_R : p₀ < R := by omega
  have hlog_lt : Real.log (N : ℝ) < Real.log (p₀ : ℝ) :=
    Real.log_lt_log hN0 (by exact_mod_cast hp₀_gt)
  have hWp₀_ge : Real.log (p₀ : ℝ) ≤ W p₀ := by
    have h1 := hle p₀ (mem_range.mpr hp₀_lt_R)
    unfold dyadicPrimeLogSeq at h1
    rwa [if_pos ⟨hp₀_gt, hp₀_le, hp₀_pr⟩] at h1
  have hpt := bandlimited_nonneg_pointwise_le_card_div_mul_sum hp₀_lt_R P_maj W hW_nn hsupp
  have hsumW_pos : 0 < ∑ m ∈ range R, W m :=
    lt_of_lt_of_le (lt_trans hlogN_pos hlog_lt)
      (hWp₀_ge.trans (single_le_sum hW_nn (mem_range.mpr hp₀_lt_R)))
  have hcard_pos : 0 < (((range R).filter P_maj).card : ℝ) := by
    by_contra hle0
    have hc0 : (((range R).filter P_maj).card : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle0) (Nat.cast_nonneg _)
    rw [hc0, zero_div, zero_mul] at hpt
    linarith
  have hmass_gt :
      2 * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)) < ∑ m ∈ range R, W m := by
    have hmul_R :
        (R : ℝ) * Real.log (N : ℝ) <
          (((range R).filter P_maj).card : ℝ) * ∑ m ∈ range R, W m := by
      have h1 : Real.log (N : ℝ) <
          ((((range R).filter P_maj).card : ℝ) / (R : ℝ)) * ∑ m ∈ range R, W m :=
        lt_of_lt_of_le hlog_lt (hWp₀_ge.trans hpt)
      have h2 := mul_lt_mul_of_pos_left h1 hRr_pos
      have heq :
          (R : ℝ) * (((((range R).filter P_maj).card : ℝ) / (R : ℝ)) * ∑ m ∈ range R, W m) =
            (((range R).filter P_maj).card : ℝ) * ∑ m ∈ range R, W m := by
        field_simp [hRr_pos.ne']
      linarith
    have hcomb := lt_of_le_of_lt hcard hmul_R
    have hmul_lt :
        (((range R).filter P_maj).card : ℝ) *
            (2 * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)) <
          (((range R).filter P_maj).card : ℝ) * ∑ m ∈ range R, W m := by
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt hcard_pos.le
  have hsum_w :
      ∑ n ∈ range R, dyadicPrimeLogSeq N n =
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold dyadicPrimeLogSeq
    have hset : (Ioc N (2 * N)).filter Nat.Prime =
        (range R).filter (fun n => N < n ∧ n ≤ 2 * N ∧ n.Prime) := by
      ext n
      simp only [mem_filter, mem_Ioc, mem_range]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, h2, hp⟩,
        fun ⟨_, h1, h2, hp⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
    rw [hset, sum_filter]
  refine ⟨hmass_gt, ?_⟩
  rw [sum_quadratic_minorant_range_eq hR0 (dyadicPrimeLogSeq N) W, hsum_w]
  exact mul_neg_of_pos_of_neg hsumW_pos (by linarith)

#print axioms cyclicConv_eq_quadratic_minorant_add_excess_sq
#print axioms quadratic_minorant_le_cyclicConv_of_le
#print axioms bandlimited_quadratic_minorant_eq_majorArc_fourier_re
#print axioms bandlimited_majorant_quadratic_minorant_le_dyadicGoldbachWeight
#print axioms sum_quadratic_minorant_range_eq
#print axioms sum_even_quadratic_minorant_eq
#print axioms bandlimited_majorant_l2_inflation
#print axioms bandlimited_nonneg_pointwise_le_card_div_mul_sum
#print axioms sublog_bandlimited_majorant_quadratic_sum_neg

end
end GaloisForLFunctions.Goldbach.CircleMethod
