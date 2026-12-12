import GaloisForLFunctions.PrimeExponentialSums.PrimeSumsByParts

/-!
# Shift-invariant discrete tent kernel, circular Farey arcs, and truncated singular series

Supporting finite Fourier and arithmetic estimates for the discrete circle method on `ℤ/Rℤ`:

* `sum_dyadicIntervalGridSum_sq_eq` and `div_three_le_dyadicTentCount`: for any real shift `α₀ ∈ ℝ`,
  `4N < R`, and `M < R`, the discrete shifted square of `I_N(θ) = ∑_{N < n ≤ 2N} e(nθ)` against
  `e(-Mθ)` evaluates identically to the integer pair count `#{(n₁, n₂) ∈ (N, 2N]² : n₁ + n₂ = M}`,
  which is at least `N / 3` throughout `[5N/2, 7N/2]` (`N ≥ 6`).
* `disjoint_innerMajorArc`, `card_innerMajorArc_le`, and `sum_tail_dyadicIntervalGridSum_sq_le`:
  nearest-integer circular offsets `circOffset R q a r ∈ [-1/2, 1/2]` separate reduced Farey
  centers of denominator `≤ Q` once `2 Q² W < N`, contain at most `10 W + 1` grid points per arc on
  `R = 5N`, and have `L²` tail at most `N / W` outside `|θ| ≤ W / N`.
* `le_two_mul_totient_sq_of_squarefree`, `ramanujanSum_eq_ramanujanInt`, and
  `exists_truncated_singular_series_ge_half`: Kluyver's divisor formula for Ramanujan's sum,
  multiplicativity across prime products, a telescoping Wallis lower bound on the finite Euler
  product over primes `≤ Q`, and a `√p`-weighted divisor tail bound yield
  `Re ∑_{1 ≤ q ≤ ⌊N^{1/3000}⌋} (μ(q)² / φ(q)²) c_q(M) ≥ 1 / 2` uniformly for all even
  `2 ≤ M ≤ 4N` once `N` is sufficiently large.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex Filter
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-! ## Shift-invariant discrete tent kernel on `ℤ/Rℤ` -/

/-- Unweighted dyadic exponential sum `I_N(θ) = ∑_{N < n ≤ 2N} e(nθ)`. -/
def dyadicIntervalGridSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Ioc N (2 * N), ex ((n : ℝ) * θ)

/-- Integer shifts of `θ` leave `I_N(θ)` unchanged. -/
theorem dyadicIntervalGridSum_sub_int (N : ℕ) (x : ℝ) (m : ℤ) :
    dyadicIntervalGridSum N (x - m) = dyadicIntervalGridSum N x := by
  unfold dyadicIntervalGridSum
  refine sum_congr rfl fun n _ => ?_
  have hexp : (n : ℝ) * (x - (m : ℝ)) = (n : ℝ) * x + ((-(n * m : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hexp, ex_add_int]

/-- Trivial `L^∞` bound `‖I_N(θ)‖ ≤ N`. -/
theorem norm_dyadicIntervalGridSum_le (N : ℕ) (θ : ℝ) :
    ‖dyadicIntervalGridSum N θ‖ ≤ N := by
  unfold dyadicIntervalGridSum
  calc
    ‖∑ n ∈ Ioc N (2 * N), ex ((n : ℝ) * θ)‖
      ≤ ∑ _n ∈ Ioc N (2 * N), (1 : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum fun n _ => (norm_ex _).le)
    _ = N := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        have hsub : 2 * N - N = N := by omega
        rw [hsub]

/-- Geometric oscillation bound `‖I_N(θ)‖ ≤ 1 / (2 |θ|)` for `0 < |θ| ≤ 1 / 2`. -/
theorem norm_dyadicIntervalGridSum_le_inv_two_abs (N : ℕ) {θ : ℝ}
    (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) :
    ‖dyadicIntervalGridSum N θ‖ ≤ 1 / (2 * |θ|) :=
  norm_sum_Ioc_ex_le hθ0 hθ (Nat.le_mul_of_pos_left N (by norm_num))

/-- Number of representations `M = n₁ + n₂` with `n₁, n₂ ∈ (N, 2N]`. -/
def dyadicTentCount (N M : ℕ) : ℕ :=
  (((Ioc N (2 * N)) ×ˢ (Ioc N (2 * N))).filter (fun pq => pq.1 + pq.2 = M)).card

/-- **Exact shift-invariant discrete tent identity.** For any real shift `α₀ ∈ ℝ`, `4N < R`, and
`M < R`, discrete Fourier inversion on `ℤ/Rℤ` evaluates `(1/R) ∑_{r < R} I_N(r/R - α₀)² e(-M(r/R - α₀))`
identically to `dyadicTentCount N M`: non-aliasing (`|n₁ + n₂ - M| < R`) kills every off-diagonal
pair, while on `n₁ + n₂ = M` the real shift phase `e(-(n₁ + n₂ - M)α₀) = e(0) = 1` cancels. -/
theorem sum_dyadicIntervalGridSum_sq_eq {R N M : ℕ} (hRN : 4 * N < R) (hMR : M < R) (α₀ : ℝ) :
    (1 / (R : ℂ)) * ∑ r ∈ range R,
        dyadicIntervalGridSum N ((r : ℝ) / R - α₀) ^ 2 *
          ex (-((M : ℝ) * ((r : ℝ) / R - α₀))) =
      (dyadicTentCount N M : ℂ) := by
  have hR0 : 0 < R := by omega
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set S := Ioc N (2 * N)
  have hexpand : ∀ r : ℕ,
      dyadicIntervalGridSum N ((r : ℝ) / R - α₀) ^ 2 *
          ex (-((M : ℝ) * ((r : ℝ) / R - α₀))) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) := by
    intro r
    unfold dyadicIntervalGridSum
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [mul_assoc, ← ex_add, ← ex_add, ← ex_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [sum_comm]
  have Dinner : ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      ∑ r ∈ range R,
          ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) =
        if n₁ + n₂ = M then (R : ℂ) else 0 := by
    intro n₁ hn₁ n₂ hn₂
    rw [← mul_sum]
    have h₁ : n₁ ≤ 2 * N := (mem_Ioc.mp hn₁).2
    have h₂ : n₂ ≤ 2 * N := (mem_Ioc.mp hn₂).2
    have habs : |((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ)| < R := by
      rw [abs_lt]
      constructor <;> omega
    rw [sum_ex_mul_div hR0 habs]
    by_cases heq : n₁ + n₂ = M
    · have h0 : ((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) = 0 := by omega
      have hreal0 : (n₁ : ℝ) + n₂ - M = 0 := by
        have hcast : ((n₁ + n₂ : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast heq
        push_cast at hcast
        linarith only [hcast]
      rw [if_pos h0, if_pos heq, hreal0, zero_mul, neg_zero, ex_zero, one_mul]
    · have h0 : ((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) ≠ 0 := by omega
      rw [if_neg h0, if_neg heq, mul_zero]
  have hsum2 :
      ∑ n₁ ∈ S, ∑ r ∈ range R, ∑ n₂ ∈ S,
          ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, if n₁ + n₂ = M then (R : ℂ) else 0 := by
    refine sum_congr rfl fun n₁ hn₁ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun n₂ hn₂ => Dinner n₁ hn₁ n₂ hn₂
  rw [hsum2, mul_sum]
  have hfactor : ∀ n₁ ∈ S,
      (1 / (R : ℂ)) * ∑ n₂ ∈ S, (if n₁ + n₂ = M then (R : ℂ) else 0) =
        ∑ n₂ ∈ S, if n₁ + n₂ = M then (1 : ℂ) else 0 := by
    intro n₁ _
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => ?_
    split_ifs
    · exact one_div_mul_cancel hRne
    · rw [mul_zero]
  rw [sum_congr rfl hfactor, ← sum_product', ← sum_filter]
  unfold dyadicTentCount
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- Every target `M` in the central overlap `[5N/2, 7N/2]` (`N ≥ 6`) has at least `N / 3`
representations `M = n₁ + n₂` with `n₁, n₂ ∈ (N, 2N]`. -/
theorem div_three_le_dyadicTentCount {N M : ℕ} (hN : 6 ≤ N)
    (hM1 : 5 * N ≤ 2 * M) (hM2 : 2 * M ≤ 7 * N) :
    (N : ℝ) / 3 ≤ (dyadicTentCount N M : ℝ) := by
  set L := max N (M - 2 * N)
  set U := min (2 * N) (M - N - 1)
  have himg : (Ioc L U).map
      ⟨fun n₁ => (n₁, M - n₁), fun a b h => (Prod.mk.inj h).1⟩ ⊆
      ((Ioc N (2 * N)) ×ˢ (Ioc N (2 * N))).filter (fun pq => pq.1 + pq.2 = M) := by
    intro pq hpq
    rw [Finset.mem_map] at hpq
    rcases hpq with ⟨n₁, hn₁, rfl⟩
    simp only [Function.Embedding.coeFn_mk, mem_filter, mem_product, mem_Ioc] at hn₁ ⊢
    rcases hn₁ with ⟨hLn, hnU⟩
    have h1 : N < n₁ := lt_of_le_of_lt (le_max_left _ _) hLn
    have h2 : n₁ ≤ 2 * N := hnU.trans (min_le_left _ _)
    have h3 : M - 2 * N < n₁ := lt_of_le_of_lt (le_max_right _ _) hLn
    have h4 : n₁ ≤ M - N - 1 := hnU.trans (min_le_right _ _)
    refine ⟨⟨⟨h1, h2⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> omega
  have hcard_le : (Ioc L U).card ≤ dyadicTentCount N M := by
    rw [← card_map ⟨fun n₁ => (n₁, M - n₁), fun a b h => (Prod.mk.inj h).1⟩]
    exact card_le_card himg
  have hnat : N ≤ 3 * (Ioc L U).card := by
    rw [Nat.card_Ioc]
    dsimp only [L, U]
    omega
  have hnat' : N ≤ 3 * dyadicTentCount N M := hnat.trans (Nat.mul_le_mul_left 3 hcard_le)
  have hreal : (N : ℝ) ≤ 3 * (dyadicTentCount N M : ℝ) := by exact_mod_cast hnat'
  linarith only [hreal]

/-! ## Nearest-integer circular offsets, Farey arc disjointness, and grid tail bound -/

/-- Symmetric nearest-integer fractional part `x - ⌊x + 1/2⌋ ∈ [-1/2, 1/2)`. -/
def fractSym (x : ℝ) : ℝ :=
  x - (⌊x + 1 / 2⌋ : ℝ)

theorem abs_fractSym_le (x : ℝ) : |fractSym x| ≤ 1 / 2 := by
  unfold fractSym
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

theorem eq_int_add_fractSym (x : ℝ) :
    ∃ m : ℤ, x = (m : ℝ) + fractSym x :=
  ⟨⌊x + 1 / 2⌋, by unfold fractSym; ring⟩

theorem fractSym_add_int (x : ℝ) (k : ℤ) :
    fractSym (x + k) = fractSym x := by
  unfold fractSym
  have harg : x + (k : ℝ) + 1 / 2 = (x + 1 / 2) + (k : ℝ) := by ring
  rw [harg, Int.floor_add_intCast]
  push_cast
  ring

theorem fractSym_eq_of_abs_lt_half {x θ : ℝ} (m : ℤ) (hx : x = (m : ℝ) + θ)
    (hθ : |θ| < 1 / 2) :
    fractSym x = θ := by
  have hθbounds := abs_lt.mp hθ
  unfold fractSym
  rw [hx]
  have harg : (m : ℝ) + θ + 1 / 2 = (θ + 1 / 2) + (m : ℝ) := by ring
  rw [harg, Int.floor_add_intCast]
  have hfl : ⌊θ + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [hθbounds.1, hθbounds.2]
  rw [hfl]
  push_cast
  ring

/-- `|fractSym x|` minimizes `|x - m|` over all integers `m : ℤ`. -/
theorem abs_fractSym_le_of_sub_int (x : ℝ) (m : ℤ) :
    |fractSym x| ≤ |x - m| := by
  by_cases hm : m = ⌊x + 1 / 2⌋
  · rw [hm]
    rfl
  · have hk1 : (1 : ℤ) ≤ |m - ⌊x + 1 / 2⌋| :=
      Int.one_le_abs (sub_ne_zero.mpr hm)
    have hkr : (1 : ℝ) ≤ |((m - ⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by exact_mod_cast hk1
    have htri : |((m - ⌊x + 1 / 2⌋ : ℤ) : ℝ)| ≤ |fractSym x| + |x - m| := by
      have hid : ((m - ⌊x + 1 / 2⌋ : ℤ) : ℝ) = fractSym x - (x - m) := by
        unfold fractSym
        push_cast
        ring
      rw [hid]
      exact abs_sub _ _
    have hhalf := abs_fractSym_le x
    linarith only [hkr, htri, hhalf]

/-- Distinct grid points `r₁, r₂ ∈ range R` have shifted symmetric fractional parts separated by
at least `1 / R`. -/
theorem grid_eq_of_abs_fractSym_sub_lt {R r₁ r₂ : ℕ} (hR : 0 < R)
    (hr₁ : r₁ < R) (hr₂ : r₂ < R) (α₀ : ℝ)
    (hlt : |fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀)| < 1 / (R : ℝ)) :
    r₁ = r₂ := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set m₁ := ⌊(r₁ : ℝ) / R - α₀ + 1 / 2⌋
  set m₂ := ⌊(r₂ : ℝ) / R - α₀ + 1 / 2⌋
  have hid : (R : ℝ) * (fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀)) =
      (((r₁ : ℤ) - (r₂ : ℤ) - (m₁ - m₂) * (R : ℤ) : ℤ) : ℝ) := by
    unfold fractSym
    dsimp only [m₁, m₂]
    have hdiv : (R : ℝ) * ((r₁ : ℝ) / R - (r₂ : ℝ) / R) = (r₁ : ℝ) - (r₂ : ℝ) := by
      rw [← sub_div, mul_div_cancel₀ _ hRr.ne']
    push_cast
    linarith only [hdiv]
  have habs_lt : |(((r₁ : ℤ) - (r₂ : ℤ) - (m₁ - m₂) * (R : ℤ) : ℤ) : ℝ)| < 1 := by
    rw [← hid, abs_mul, abs_of_pos hRr]
    calc
      (R : ℝ) * |fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀)|
        < (R : ℝ) * (1 / (R : ℝ)) := mul_lt_mul_of_pos_left hlt hRr
      _ = 1 := mul_one_div_cancel hRr.ne'
  have hint_lt : |(r₁ : ℤ) - (r₂ : ℤ) - (m₁ - m₂) * (R : ℤ)| < 1 := by
    exact_mod_cast habs_lt
  have hbounds := abs_lt.mp hint_lt
  have hzero : (r₁ : ℤ) - (r₂ : ℤ) = (m₁ - m₂) * (R : ℤ) := by omega
  by_cases hm : m₁ - m₂ = 0
  · rw [hm, zero_mul] at hzero
    omega
  · have hge : (R : ℤ) ≤ |(m₁ - m₂) * (R : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ R)]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hm)
    rw [← hzero, le_abs] at hge
    omega

/-- Circular offset `θ_{q, a}(r) ∈ [-1/2, 1/2]` congruent to `r / R - a / q (mod 1)`. -/
def circOffset (R q a r : ℕ) : ℝ :=
  fractSym ((r : ℝ) / R - (a : ℝ) / q)

theorem dyadicIntervalGridSum_circOffset (R q a r N : ℕ) :
    dyadicIntervalGridSum N (circOffset R q a r) =
      dyadicIntervalGridSum N ((r : ℝ) / R - (a : ℝ) / q) :=
  dyadicIntervalGridSum_sub_int N ((r : ℝ) / R - (a : ℝ) / q) ⌊(r : ℝ) / R - (a : ℝ) / q + 1 / 2⌋

/-- Reduced Farey centers `(q, a)` with `1 ≤ q ≤ Q`, `0 ≤ a < q`, and `gcd(a, q) = 1`. -/
def fareyCenters (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (range (Q + 1))).filter (fun qa => qa.2 < qa.1 ∧ qa.2.Coprime qa.1)

/-- Distinct reduced Farey centers `(q₁, a₁) ≠ (q₂, a₂)` of denominator `≤ Q` have disjoint inner
arcs `{r ∈ range R : |circOffset R q a r| ≤ W / N}` whenever `2 Q² W < N`. -/
theorem disjoint_innerMajorArc {R N Q : ℕ} {W : ℝ} (hN : 0 < N)
    (hdisj : 2 * (Q : ℝ) ^ 2 * W < N)
    {qa₁ qa₂ : ℕ × ℕ} (h₁ : qa₁ ∈ fareyCenters Q) (h₂ : qa₂ ∈ fareyCenters Q) (hne : qa₁ ≠ qa₂) :
    Disjoint
      ((range R).filter (fun r => |circOffset R qa₁.1 qa₁.2 r| ≤ W / N))
      ((range R).filter (fun r => |circOffset R qa₂.1 qa₂.2 r| ≤ W / N)) := by
  rw [disjoint_left]
  intro r hr₁ hr₂
  rcases qa₁ with ⟨q₁, a₁⟩
  rcases qa₂ with ⟨q₂, a₂⟩
  simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at h₁ h₂
  rcases h₁ with ⟨⟨⟨hq₁1, hq₁Q⟩, _⟩, ha₁lt, hcop₁⟩
  rcases h₂ with ⟨⟨⟨hq₂1, hq₂Q⟩, _⟩, ha₂lt, hcop₂⟩
  have hθ₁ : |circOffset R q₁ a₁ r| ≤ W / N := (mem_filter.mp hr₁).2
  have hθ₂ : |circOffset R q₂ a₂ r| ≤ W / N := (mem_filter.mp hr₂).2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq₁r : (0 : ℝ) < q₁ := by exact_mod_cast hq₁1
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast hq₂1
  set k : ℤ := ⌊(r : ℝ) / R - (a₁ : ℝ) / q₁ + 1 / 2⌋ - ⌊(r : ℝ) / R - (a₂ : ℝ) / q₂ + 1 / 2⌋
  have hdiff : (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ + (k : ℝ) =
      circOffset R q₂ a₂ r - circOffset R q₁ a₁ r := by
    unfold circOffset fractSym
    dsimp only [k]
    push_cast
    ring
  have habs_diff : |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ + (k : ℝ)| ≤ 2 * (W / N) := by
    rw [hdiff]
    calc
      |circOffset R q₂ a₂ r - circOffset R q₁ a₁ r|
        ≤ |circOffset R q₂ a₂ r| + |circOffset R q₁ a₁ r| := abs_sub _ _
      _ ≤ W / N + W / N := add_le_add hθ₂ hθ₁
      _ = 2 * (W / N) := by ring
  have hnum_eq : ((q₁ * q₂ : ℕ) : ℝ) * ((a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ + (k : ℝ)) =
      (((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ) + k * ((q₁ * q₂ : ℕ) : ℤ) : ℤ) := by
    push_cast
    have h1 : (q₁ : ℝ) * q₂ * ((a₁ : ℝ) / q₁) = (a₁ : ℝ) * q₂ := by
      rw [mul_comm (q₁ : ℝ) (q₂ : ℝ), mul_assoc, mul_div_cancel₀ _ hq₁r.ne', mul_comm]
    have h2 : (q₁ : ℝ) * q₂ * ((a₂ : ℝ) / q₂) = (a₂ : ℝ) * q₁ := by
      rw [mul_assoc, mul_div_cancel₀ _ hq₂r.ne', mul_comm]
    linarith only [h1, h2]
  have hqq_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hnat : q₁ * q₂ ≤ Q * Q := Nat.mul_le_mul hq₁Q hq₂Q
    have hr : ((q₁ * q₂ : ℕ) : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, sq] using hr
  have hlt1 : |(((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ) + k * ((q₁ * q₂ : ℕ) : ℤ) : ℤ)| <
      (1 : ℤ) := by
    have hr : |((((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ) +
        k * ((q₁ * q₂ : ℕ) : ℤ) : ℤ) : ℝ)| < 1 := by
      rw [← hnum_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        ((q₁ * q₂ : ℕ) : ℝ) * |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ + (k : ℝ)|
          ≤ (Q : ℝ) ^ 2 * (2 * (W / N)) :=
            mul_le_mul hqq_le habs_diff (abs_nonneg _) (sq_nonneg _)
        _ = (2 * (Q : ℝ) ^ 2 * W) / N := by ring
        _ < 1 := (div_lt_one hNr).mpr hdisj
    exact_mod_cast hr
  have hbounds1 := abs_lt.mp hlt1
  have hzero : ((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ) + k * ((q₁ * q₂ : ℕ) : ℤ) = 0 := by
    omega
  have hk0 : k = 0 := by
    by_contra hk
    have hqq_pos : (0 : ℤ) < ((q₁ * q₂ : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hq₁1 hq₂1
    have hge : ((q₁ * q₂ : ℕ) : ℤ) ≤ |k * ((q₁ * q₂ : ℕ) : ℤ)| := by
      rw [abs_mul, abs_of_pos hqq_pos]
      exact le_mul_of_one_le_left hqq_pos.le (Int.one_le_abs hk)
    have hlt_qq : |((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ)| < ((q₁ * q₂ : ℕ) : ℤ) := by
      have h1 : a₁ * q₂ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right ha₁lt hq₂1
      have h2 : a₂ * q₁ < q₁ * q₂ := by
        simpa only [mul_comm q₂ q₁] using Nat.mul_lt_mul_of_pos_right ha₂lt hq₁1
      have h1z : ((a₁ * q₂ : ℕ) : ℤ) < ((q₁ * q₂ : ℕ) : ℤ) := by exact_mod_cast h1
      have h2z : ((a₂ * q₁ : ℕ) : ℤ) < ((q₁ * q₂ : ℕ) : ℤ) := by exact_mod_cast h2
      rw [abs_lt]
      constructor <;> omega
    have heq' : k * ((q₁ * q₂ : ℕ) : ℤ) = -(((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ)) := by
      omega
    rw [heq', abs_neg] at hge
    linarith only [hge, hlt_qq]
  rw [hk0, zero_mul, add_zero] at hzero
  have haq : a₁ * q₂ = a₂ * q₁ := by omega
  have hq₁_dvd : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith only [haq]⟩
  have hq₂_dvd : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith only [haq]⟩
  have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd hq₂_dvd
  subst hq_eq
  have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hq₁1 haq
  exact hne (Prod.ext rfl ha_eq)

/-- On `R = 5N`, each inner major arc `{r ∈ range R : |circOffset R q a r| ≤ W / N}` contains at
most `10 W + 1` grid points. -/
theorem card_innerMajorArc_le {R N : ℕ} {W : ℝ} (hR : R = 5 * N) (hN : 0 < N) (hW0 : 0 ≤ W)
    (q a : ℕ) :
    (((range R).filter (fun r => |circOffset R q a r| ≤ W / N)).card : ℝ) ≤ 10 * W + 1 := by
  have hR0 : 0 < R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set A := (range R).filter (fun r => |circOffset R q a r| ≤ W / N)
  set f : ℕ → ℕ := fun r => ⌊(R : ℝ) * (circOffset R q a r + W / N)⌋₊
  have hf_mem : ∀ r ∈ A, f r ∈ range (⌊10 * W⌋₊ + 1) := by
    intro r hr
    have hθ := abs_le.mp (mem_filter.mp hr).2
    rw [mem_range, Nat.lt_succ_iff]
    refine Nat.floor_mono ?_
    have hRN : (R : ℝ) * (2 * (W / N)) = 10 * W := by
      rw [hR]
      push_cast
      rw [← mul_assoc, show (5 : ℝ) * (N : ℝ) * 2 = 10 * (N : ℝ) by ring,
        mul_assoc (10 : ℝ) (N : ℝ), mul_div_cancel₀ _ hNr.ne']
    calc
      (R : ℝ) * (circOffset R q a r + W / N)
        ≤ (R : ℝ) * (2 * (W / N)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hθ.2]) hRr.le
      _ = 10 * W := hRN
  have hf_inj : Set.InjOn f A := by
    intro r₁ hr₁ r₂ hr₂ hfeq
    have hθ₁ := abs_le.mp (mem_filter.mp hr₁).2
    have hθ₂ := abs_le.mp (mem_filter.mp hr₂).2
    have hu₁0 : 0 ≤ (R : ℝ) * (circOffset R q a r₁ + W / N) :=
      mul_nonneg hRr.le (by linarith only [hθ₁.1])
    have hu₂0 : 0 ≤ (R : ℝ) * (circOffset R q a r₂ + W / N) :=
      mul_nonneg hRr.le (by linarith only [hθ₂.1])
    have h1L : (f r₁ : ℝ) ≤ (R : ℝ) * (circOffset R q a r₁ + W / N) := Nat.floor_le hu₁0
    have h1U : (R : ℝ) * (circOffset R q a r₁ + W / N) < (f r₁ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2L : (f r₁ : ℝ) ≤ (R : ℝ) * (circOffset R q a r₂ + W / N) := by
      rw [hfeq]; exact Nat.floor_le hu₂0
    have h2U : (R : ℝ) * (circOffset R q a r₂ + W / N) < (f r₁ : ℝ) + 1 := by
      rw [hfeq]; exact Nat.lt_floor_add_one _
    have hdiff_lt : |(R : ℝ) * (circOffset R q a r₁ - circOffset R q a r₂)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith only [h1L, h1U, h2L, h2U]
    rw [abs_mul, abs_of_pos hRr] at hdiff_lt
    have hsep : |circOffset R q a r₁ - circOffset R q a r₂| < 1 / (R : ℝ) :=
      (lt_div_iff₀ hRr).mpr (by linarith only [hdiff_lt])
    exact grid_eq_of_abs_fractSym_sub_lt hR0
      (mem_range.mp (mem_filter.mp hr₁).1)
      (mem_range.mp (mem_filter.mp hr₂).1)
      ((a : ℝ) / q) hsep
  have hcard : A.card ≤ (range (⌊10 * W⌋₊ + 1)).card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [card_range] at hcard
  have hcr : (A.card : ℝ) ≤ (⌊10 * W⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hfl : (⌊10 * W⌋₊ : ℝ) ≤ 10 * W := Nat.floor_le (by positivity)
  linarith only [hcr, hfl]

private lemma inv_sq_le_sub {x : ℝ} (hx : 2 ≤ x) :
    (1 : ℝ) / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 0 < x - 1 := by linarith only [hx]
  rw [div_sub_div _ _ hx1.ne' hx0.ne', one_mul, mul_one, sub_sub_cancel,
    div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx1 hx0)]
  nlinarith only [hx]

private lemma sum_inv_sq_Icc_le_sub {K R : ℕ} (hK : 2 ≤ K) (hKR : K ≤ R) :
    ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) - 1 / (R : ℝ) := by
  induction R, hKR using Nat.le_induction with
  | base =>
      rw [Icc_self, sum_singleton]
      exact inv_sq_le_sub (by exact_mod_cast hK)
  | succ m hm ih =>
      have hnotMem : m + 1 ∉ Icc K m := by simp only [mem_Icc]; omega
      have hIcc : Icc K (m + 1) = insert (m + 1) (Icc K m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert hnotMem]
      have hm1 : 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ m + 1 by omega)
      have hstep := inv_sq_le_sub hm1
      have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hcast] at hstep
      linarith only [ih, hstep]

private lemma sum_inv_sq_Icc_le {K R : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) := by
  by_cases hKR : K ≤ R
  · have h1 := sum_inv_sq_Icc_le_sub hK hKR
    have hR0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith only [h1, hR0]
  · have hempty : Icc K R = ∅ := Icc_eq_empty hKR
    rw [hempty, sum_empty]
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hpos : 0 < (K : ℝ) - 1 := by linarith only [hKr]
    positivity

/-- **Grid `L²` tail bound.** On `R = 5N` (`N ≥ 1`), for any shift `α₀ ∈ ℝ` and cutoff `W ≥ 1`,
`(1 / R) ∑_{r < R, |fractSym(r/R - α₀)| > W / N} ‖I_N(fractSym(r/R - α₀))‖² ≤ N / W`. -/
theorem sum_tail_dyadicIntervalGridSum_sq_le {R N : ℕ} {W : ℝ}
    (hR : R = 5 * N) (hN : 1 ≤ N) (hW : 1 ≤ W) (α₀ : ℝ) :
    (1 / (R : ℝ)) *
        ∑ r ∈ (range R).filter (fun r : ℕ => W / N < |fractSym ((r : ℝ) / R - α₀)|),
          ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      (N : ℝ) / W := by
  have hR0 : 0 < R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  set K : ℕ := ⌊5 * W⌋₊
  have hK5 : 5 ≤ K := by
    have h5 : (5 : ℝ) ≤ 5 * W := by linarith only [hW]
    exact (show 5 = ⌊(5 : ℝ)⌋₊ by norm_num) ▸ Nat.floor_mono h5
  have hK2 : 2 ≤ K := by omega
  set Spos := (range R).filter (fun r : ℕ => W / N < fractSym ((r : ℝ) / R - α₀))
  set Sneg := (range R).filter (fun r : ℕ => fractSym ((r : ℝ) / R - α₀) < -(W / N))
  have hsplit : (range R).filter (fun r : ℕ => W / N < |fractSym ((r : ℝ) / R - α₀)|) =
      Spos ∪ Sneg := by
    ext r
    simp only [Spos, Sneg, mem_filter, mem_union]
    have hWN0 : 0 < W / N := div_pos hW0 hNr
    constructor
    · rintro ⟨hr, habs⟩
      rcases lt_abs.mp habs with h1 | h2
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr ⟨hr, by linarith only [h2]⟩
    · rintro (⟨hr, h1⟩ | ⟨hr, h2⟩)
      · exact ⟨hr, lt_abs.mpr (Or.inl h1)⟩
      · exact ⟨hr, lt_abs.mpr (Or.inr (by linarith only [h2]))⟩
  have hdisj_pn : Disjoint Spos Sneg := by
    rw [disjoint_left]
    intro r hr1 hr2
    have h1 := (mem_filter.mp hr1).2
    have h2 := (mem_filter.mp hr2).2
    have hWN0 : 0 < W / N := div_pos hW0 hNr
    linarith only [h1, h2, hWN0]
  have hRN_eq : (R : ℝ) * (W / N) = 5 * W := by
    rw [hR]; push_cast
    rw [mul_assoc, mul_div_cancel₀ _ hNr.ne']
  -- Bound the positive half by injective bucketing `r ↦ ⌊R · θ(r)⌋₊ ∈ Icc K R`
  have hpos_le : ∑ r ∈ Spos,
        ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      ∑ k ∈ Icc K R, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    set fpos : ℕ → ℕ := fun r => ⌊(R : ℝ) * fractSym ((r : ℝ) / R - α₀)⌋₊
    have hmaps : Set.MapsTo fpos Spos (Icc K R) := by
      intro r hr
      have hr_lt := mem_range.mp (mem_filter.mp hr).1
      have hθgt := (mem_filter.mp hr).2
      have hθle := (abs_le.mp (abs_fractSym_le ((r : ℝ) / R - α₀))).2
      rw [coe_Icc, Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · refine Nat.floor_mono ?_
        have := mul_lt_mul_of_pos_left hθgt hRr
        linarith only [this, hRN_eq]
      · have hleR : (R : ℝ) * fractSym ((r : ℝ) / R - α₀) ≤ R := by
          calc
            (R : ℝ) * fractSym ((r : ℝ) / R - α₀)
              ≤ (R : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hθle hRr.le
            _ ≤ R := by linarith only [hRr]
        exact (Nat.floor_mono hleR).trans (by simp)
    have hinj : Set.InjOn fpos Spos := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have hθ₁gt := (mem_filter.mp hr₁).2
      have hθ₂gt := (mem_filter.mp hr₂).2
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hu₁ : 0 ≤ (R : ℝ) * fractSym ((r₁ : ℝ) / R - α₀) :=
        mul_nonneg hRr.le (lt_trans hWN0 hθ₁gt).le
      have hu₂ : 0 ≤ (R : ℝ) * fractSym ((r₂ : ℝ) / R - α₀) :=
        mul_nonneg hRr.le (lt_trans hWN0 hθ₂gt).le
      have h1L := Nat.floor_le hu₁
      have h1U := Nat.lt_floor_add_one ((R : ℝ) * fractSym ((r₁ : ℝ) / R - α₀))
      have h2L : (fpos r₁ : ℝ) ≤ (R : ℝ) * fractSym ((r₂ : ℝ) / R - α₀) := by
        rw [hfeq]; exact Nat.floor_le hu₂
      have h2U : (R : ℝ) * fractSym ((r₂ : ℝ) / R - α₀) < (fpos r₁ : ℝ) + 1 := by
        rw [hfeq]; exact Nat.lt_floor_add_one _
      have hd : |(R : ℝ) * (fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀))| < 1 := by
        rw [abs_lt]; constructor <;> linarith only [h1L, h1U, h2L, h2U]
      rw [abs_mul, abs_of_pos hRr] at hd
      exact grid_eq_of_abs_fractSym_sub_lt hR0
        (mem_range.mp (mem_filter.mp hr₁).1) (mem_range.mp (mem_filter.mp hr₂).1) α₀
        ((lt_div_iff₀ hRr).mpr (by linarith only [hd]))
    have hterm_pos : ∀ r ∈ Spos,
        ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
          (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (fpos r : ℝ) ^ 2) := by
      intro r hr
      have hθgt := (mem_filter.mp hr).2
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hθpos : 0 < fractSym ((r : ℝ) / R - α₀) := lt_trans hWN0 hθgt
      have hgeom := norm_dyadicIntervalGridSum_le_inv_two_abs N hθpos.ne' (abs_fractSym_le _)
      rw [abs_of_pos hθpos] at hgeom
      have hk_mem : K ≤ fpos r := (mem_Icc.mp (hmaps hr)).1
      have hkr_pos : (0 : ℝ) < fpos r := by exact_mod_cast (show 0 < fpos r by omega)
      have hfl : (fpos r : ℝ) ≤ (R : ℝ) * fractSym ((r : ℝ) / R - α₀) :=
        Nat.floor_le (by positivity)
      have hinv_le : 1 / (2 * fractSym ((r : ℝ) / R - α₀)) ≤ (R : ℝ) / (2 * (fpos r : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hfl]
      have hnorm_le := hgeom.trans hinv_le
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      calc
        ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
          ≤ ((R : ℝ) / (2 * (fpos r : ℝ))) ^ 2 := hsq
        _ = (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (fpos r : ℝ) ^ 2) := by ring
    have himg_sub : Spos.image fpos ⊆ Icc K R := by
      intro k hk
      rcases mem_image.mp hk with ⟨r, hr, rfl⟩
      exact hmaps hr
    calc
      ∑ r ∈ Spos, ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
        ≤ ∑ r ∈ Spos, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (fpos r : ℝ) ^ 2) := sum_le_sum hterm_pos
      _ = ∑ k ∈ Spos.image fpos, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ => (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2))
            fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h).symm
      _ ≤ ∑ k ∈ Icc K R, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  -- Bound the negative half identically via `r ↦ ⌊R · (-θ(r))⌋₊ ∈ Icc K R`
  have hneg_le : ∑ r ∈ Sneg,
        ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      ∑ k ∈ Icc K R, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    set fneg : ℕ → ℕ := fun r => ⌊(R : ℝ) * (-fractSym ((r : ℝ) / R - α₀))⌋₊
    have hmaps : Set.MapsTo fneg Sneg (Icc K R) := by
      intro r hr
      have hθlt := (mem_filter.mp hr).2
      have hθge := (abs_le.mp (abs_fractSym_le ((r : ℝ) / R - α₀))).1
      rw [coe_Icc, Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · refine Nat.floor_mono ?_
        have hgt : W / N < -fractSym ((r : ℝ) / R - α₀) := by linarith only [hθlt]
        have := mul_lt_mul_of_pos_left hgt hRr
        linarith only [this, hRN_eq]
      · have hleR : (R : ℝ) * (-fractSym ((r : ℝ) / R - α₀)) ≤ R := by
          calc
            (R : ℝ) * (-fractSym ((r : ℝ) / R - α₀))
              ≤ (R : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith only [hθge]) hRr.le
            _ ≤ R := by linarith only [hRr]
        exact (Nat.floor_mono hleR).trans (by simp)
    have hinj : Set.InjOn fneg Sneg := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have hθ₁lt := (mem_filter.mp hr₁).2
      have hθ₂lt := (mem_filter.mp hr₂).2
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hu₁ : 0 ≤ (R : ℝ) * (-fractSym ((r₁ : ℝ) / R - α₀)) :=
        mul_nonneg hRr.le (by linarith only [hθ₁lt, hWN0])
      have hu₂ : 0 ≤ (R : ℝ) * (-fractSym ((r₂ : ℝ) / R - α₀)) :=
        mul_nonneg hRr.le (by linarith only [hθ₂lt, hWN0])
      have h1L := Nat.floor_le hu₁
      have h1U := Nat.lt_floor_add_one ((R : ℝ) * (-fractSym ((r₁ : ℝ) / R - α₀)))
      have h2L : (fneg r₁ : ℝ) ≤ (R : ℝ) * (-fractSym ((r₂ : ℝ) / R - α₀)) := by
        rw [hfeq]; exact Nat.floor_le hu₂
      have h2U : (R : ℝ) * (-fractSym ((r₂ : ℝ) / R - α₀)) < (fneg r₁ : ℝ) + 1 := by
        rw [hfeq]; exact Nat.lt_floor_add_one _
      have hd : |(R : ℝ) * (fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀))| < 1 := by
        rw [abs_lt]; constructor <;> linarith only [h1L, h1U, h2L, h2U]
      rw [abs_mul, abs_of_pos hRr] at hd
      exact grid_eq_of_abs_fractSym_sub_lt hR0
        (mem_range.mp (mem_filter.mp hr₁).1) (mem_range.mp (mem_filter.mp hr₂).1) α₀
        ((lt_div_iff₀ hRr).mpr (by linarith only [hd]))
    have hterm_neg : ∀ r ∈ Sneg,
        ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
          (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (fneg r : ℝ) ^ 2) := by
      intro r hr
      have hθlt := (mem_filter.mp hr).2
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hθneg : fractSym ((r : ℝ) / R - α₀) < 0 := by linarith only [hθlt, hWN0]
      have hneg_pos : 0 < -fractSym ((r : ℝ) / R - α₀) := neg_pos.mpr hθneg
      have hgeom := norm_dyadicIntervalGridSum_le_inv_two_abs N hθneg.ne (abs_fractSym_le _)
      rw [abs_of_neg hθneg] at hgeom
      have hfl : (fneg r : ℝ) ≤ (R : ℝ) * (-fractSym ((r : ℝ) / R - α₀)) :=
        Nat.floor_le (mul_nonneg hRr.le hneg_pos.le)
      have hk_mem : K ≤ fneg r := (mem_Icc.mp (hmaps hr)).1
      have hkr_pos : (0 : ℝ) < fneg r := by exact_mod_cast (show 0 < fneg r by omega)
      have hinv_le : 1 / (2 * (-fractSym ((r : ℝ) / R - α₀))) ≤ (R : ℝ) / (2 * (fneg r : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos two_pos hneg_pos) (mul_pos two_pos hkr_pos)]
        linarith only [hfl]
      have hnorm_le := hgeom.trans hinv_le
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      calc
        ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
          ≤ ((R : ℝ) / (2 * (fneg r : ℝ))) ^ 2 := hsq
        _ = (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (fneg r : ℝ) ^ 2) := by ring
    have himg_sub : Sneg.image fneg ⊆ Icc K R := by
      intro k hk
      rcases mem_image.mp hk with ⟨r, hr, rfl⟩
      exact hmaps hr
    calc
      ∑ r ∈ Sneg, ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
        ≤ ∑ r ∈ Sneg, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (fneg r : ℝ) ^ 2) := sum_le_sum hterm_neg
      _ = ∑ k ∈ Sneg.image fneg, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ => (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2))
            fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h).symm
      _ ≤ ∑ k ∈ Icc K R, (R : ℝ) ^ 2 / 4 * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  rw [hsplit, sum_union hdisj_pn]
  have hboth : ∑ r ∈ Spos, ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 +
        ∑ r ∈ Sneg, ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      ((R : ℝ) ^ 2 / 2) * ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 := by
    have hadd := add_le_add hpos_le hneg_le
    rw [← mul_sum] at hadd
    linarith only [hadd]
  have hK_gt : 3 * W < (K : ℝ) - 1 := by
    have hlt : 5 * W < (K : ℝ) + 1 := Nat.lt_floor_add_one (5 * W)
    linarith only [hlt, hW]
  have htel : ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (3 * W) :=
    (sum_inv_sq_Icc_le hK2).trans
      (one_div_le_one_div_of_le (by positivity) hK_gt.le)
  calc
    (1 / (R : ℝ)) * (∑ r ∈ Spos, ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 +
        ∑ r ∈ Sneg, ‖dyadicIntervalGridSum N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2)
      ≤ (1 / (R : ℝ)) * (((R : ℝ) ^ 2 / 2) * (1 / (3 * W))) :=
        mul_le_mul_of_nonneg_left
          (hboth.trans (mul_le_mul_of_nonneg_left htel (by positivity))) (by positivity)
    _ = (5 / 6 : ℝ) * ((N : ℝ) / W) := by
        have hcancelR : (1 / (R : ℝ)) * (((R : ℝ) ^ 2 / 2) * (1 / (3 * W))) =
            (R : ℝ) / (6 * W) := by
          rw [sq,
            show (R : ℝ) * (R : ℝ) / 2 * (1 / (3 * W)) = (R : ℝ) * ((R : ℝ) / (6 * W)) by ring,
            ← mul_assoc, one_div_mul_cancel hRr.ne', one_mul]
        rw [hcancelR, hR]
        push_cast
        ring
    _ ≤ (N : ℝ) / W := by
        have hNW : 0 ≤ (N : ℝ) / W := div_nonneg hNr.le hW0.le
        linarith only [hNW]

/-! ## Squarefree totient bound, Kluyver's Ramanujan formula, and truncated singular series -/

/-- Every squarefree positive integer satisfies `q ≤ 2 φ(q)²`. -/
theorem le_two_mul_totient_sq_of_squarefree {q : ℕ} (hq : Squarefree q) :
    q ≤ 2 * q.totient ^ 2 := by
  have hpf : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hq_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hq
  have htot_eq : ∏ p ∈ q.primeFactors, (p - 1) = q.totient := by
    have hind : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
        (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp_notMem ih =>
          intro hs
          have hp : p.Prime := hs p (mem_insert_self p s)
          have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
          have hnp : ¬ p ∣ ∏ r ∈ s, r := by
            rw [hp.prime.dvd_finsetProd_iff]
            rintro ⟨r, hr, hpr⟩
            exact hp_notMem (((hs' r hr).dvd_iff_eq hp.ne_one).mp hpr ▸ hr)
          rw [prod_insert hp_notMem, prod_insert hp_notMem,
            Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hnp), Nat.totient_prime hp, ih hs']
    rw [← hind q.primeFactors hpf, hq_eq]
  have hrhs_rw : 2 * ∏ p ∈ q.primeFactors, (p - 1) ^ 2 = 2 * q.totient ^ 2 := by
    rw [prod_pow, htot_eq]
  refine (hq_eq.symm.le.trans ?_).trans_eq hrhs_rw
  by_cases h2 : 2 ∈ q.primeFactors
  · rw [← insert_erase h2, prod_insert (notMem_erase 2 _), prod_insert (notMem_erase 2 _)]
    have hodd : ∏ p ∈ q.primeFactors.erase 2, p ≤
        ∏ p ∈ q.primeFactors.erase 2, (p - 1) ^ 2 := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      have hp_pr : p.Prime := hpf p (mem_of_mem_erase hp)
      have hp_ne2 : p ≠ 2 := ne_of_mem_erase hp
      have hp3 : 3 ≤ p := lt_of_le_of_ne hp_pr.two_le (Ne.symm hp_ne2)
      have hsub : p ≤ (p - 1) * (p - 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, p = d + 3 := ⟨p - 3, by omega⟩
        change d + 3 ≤ (d + 2) * (d + 2)
        nlinarith
      simpa only [sq] using hsub
    simpa using Nat.mul_le_mul_left 2 hodd
  · have hodd : ∏ p ∈ q.primeFactors, p ≤ ∏ p ∈ q.primeFactors, (p - 1) ^ 2 := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      have hp_pr : p.Prime := hpf p hp
      have hp_ne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hp3 : 3 ≤ p := lt_of_le_of_ne hp_pr.two_le (Ne.symm hp_ne2)
      have hsub : p ≤ (p - 1) * (p - 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, p = d + 3 := ⟨p - 3, by omega⟩
        change d + 3 ≤ (d + 2) * (d + 2)
        nlinarith
      simpa only [sq] using hsub
    exact hodd.trans (Nat.le_mul_of_pos_left _ two_pos)

/-- Ramanujan's exponential sum `c_q(M) = ∑_{0 ≤ a < q, (a, q) = 1} e(-a M / q)`. -/
def ramanujanSum (q M : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (·.Coprime q), ex (-((a : ℝ) * M / q))

/-- Kluyver's integer divisor expression `∑_{d ∣ gcd(M, q)} d · μ(q / d)` for Ramanujan's sum. -/
def ramanujanInt (q M : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd M q).divisors, (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)

/-- **Kluyver's divisor formula for Ramanujan's sum.** For `q > 0` and any `M : ℕ`,
`c_q(M) = ∑_{d ∣ gcd(M, q)} d · μ(q / d)`. -/
theorem ramanujanSum_eq_ramanujanInt {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ramanujanSum q M = ((ramanujanInt q M : ℤ) : ℂ) := by
  unfold ramanujanSum ramanujanInt
  rw [sum_filter]
  have hmoeb : ∀ a ∈ range q,
      (if a.Coprime q then ex (-((a : ℝ) * M / q)) else 0) =
        ∑ e ∈ q.divisors,
          (if e ∣ a then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ex (-((a : ℝ) * M / q))
           else 0) := by
    intro a _
    have hgcd_pos : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right a hq
    have hdiv_eq : (Nat.gcd a q).divisors = q.divisors.filter (fun e => e ∣ a) := by
      ext e
      simp only [Nat.mem_divisors, mem_filter, hq.ne', hgcd_pos.ne', Ne, not_false_eq_true,
        Nat.dvd_gcd_iff]
      tauto
    have h1 : (if a.Coprime q then (1 : ℤ) else 0) =
        ∑ e ∈ (Nat.gcd a q).divisors, (ArithmeticFunction.moebius e : ℤ) := by
      have hid := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta)
        (Nat.gcd a q)
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hid
      simpa only [Nat.Coprime] using hid.symm
    have h1c : (if a.Coprime q then (1 : ℂ) else 0) =
        ∑ e ∈ q.divisors, if e ∣ a then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0 := by
      have hcast : (((if a.Coprime q then (1 : ℤ) else 0) : ℤ) : ℂ) =
          ((∑ e ∈ (Nat.gcd a q).divisors, (ArithmeticFunction.moebius e : ℤ) : ℤ) : ℂ) :=
        congrArg Int.cast h1
      by_cases hcop : a.Coprime q
      · rw [if_pos hcop] at hcast ⊢
        rw [Int.cast_one, Int.cast_sum, hdiv_eq, sum_filter] at hcast
        refine hcast.trans (sum_congr rfl fun e _ => ?_)
        split_ifs <;> simp
      · rw [if_neg hcop] at hcast ⊢
        rw [Int.cast_zero, Int.cast_sum, hdiv_eq, sum_filter] at hcast
        refine hcast.trans (sum_congr rfl fun e _ => ?_)
        split_ifs <;> simp
    calc
      (if a.Coprime q then ex (-((a : ℝ) * M / q)) else 0)
        = (if a.Coprime q then (1 : ℂ) else 0) * ex (-((a : ℝ) * M / q)) := by
            split_ifs <;> ring
      _ = ∑ e ∈ q.divisors,
            (if e ∣ a then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ex (-((a : ℝ) * M / q))
             else 0) := by
            rw [h1c, sum_mul]
            refine sum_congr rfl fun e _ => ?_
            split_ifs <;> ring
  rw [sum_congr rfl hmoeb, sum_comm]
  have hinner : ∀ e ∈ q.divisors,
      ∑ a ∈ range q,
          (if e ∣ a then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ex (-((a : ℝ) * M / q))
           else 0) =
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (if q / e ∣ M then ((q / e : ℕ) : ℂ) else 0) := by
    intro e he
    have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    set d := q / e
    have hed : e * d = q := Nat.mul_div_cancel' he_dvd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hq he_dvd) he_pos
    rw [← sum_filter]
    have himg : (range q).filter (fun a => e ∣ a) =
        (range d).map ⟨(e * ·), mul_right_injective₀ he_pos.ne'⟩ := by
      ext a
      rw [mem_filter, mem_range, Finset.mem_map]
      constructor
      · rintro ⟨haq, b, rfl⟩
        refine ⟨b, mem_range.mpr ?_, rfl⟩
        rw [← hed] at haq
        exact (Nat.mul_lt_mul_left he_pos).mp haq
      · rintro ⟨b, hbd, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk]
        refine ⟨?_, dvd_mul_right e b⟩
        rw [← hed]
        exact (Nat.mul_lt_mul_left he_pos).mpr (mem_range.mp hbd)
    rw [himg, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [← mul_sum]
    congr 1
    have herr : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
    have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    set q_div : ℕ := M / d
    set r_mod : ℕ := M % d
    have hdivM : (M : ℝ) = (q_div : ℝ) * d + (r_mod : ℝ) := by
      have hm : M = d * q_div + r_mod := (Nat.div_add_mod M d).symm
      have hmr : (M : ℝ) = ((d * q_div + r_mod : ℕ) : ℝ) := by exact_mod_cast hm
      push_cast at hmr
      linarith only [hmr]
    have hterm : ∀ b ∈ range d,
        ex (-(((e * b : ℕ) : ℝ) * M / q)) = ex ((-((r_mod : ℤ)) : ℤ) * b / d) := by
      intro b _
      have hq_cast : (q : ℝ) = (e : ℝ) * d := by exact_mod_cast hed.symm
      have hexp : -(((e * b : ℕ) : ℝ) * M / q) =
          (((-((r_mod : ℤ)) : ℤ) : ℝ) * (b : ℝ) / d) + ((-((b * q_div : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [hq_cast, hdivM, Nat.cast_mul (α := ℝ) e b, Int.cast_neg, Int.cast_natCast,
          Int.cast_neg, Int.cast_natCast, Nat.cast_mul (α := ℝ) b q_div]
        have hcancel : ∀ x : ℝ, (e : ℝ) * x / ((e : ℝ) * d) = x / d := fun x =>
          mul_div_mul_left x (d : ℝ) herr
        rw [show (e : ℝ) * b * ((q_div : ℝ) * d + (r_mod : ℝ)) =
          (e : ℝ) * (b * ((q_div : ℝ) * d + (r_mod : ℝ))) by ring, hcancel]
        rw [show (b : ℝ) * ((q_div : ℝ) * d + (r_mod : ℝ)) =
          (b : ℝ) * (q_div : ℝ) * d + (b : ℝ) * (r_mod : ℝ) by ring,
          add_div, mul_div_cancel_right₀ _ hdr]
        ring
      rw [hexp, ex_add_int]
    rw [sum_congr rfl hterm]
    have hmod_lt : |(-((r_mod : ℤ)) : ℤ)| < d := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.mod_lt M hd_pos
    rw [sum_ex_mul_div hd_pos hmod_lt]
    by_cases hdm : d ∣ M
    · have h0 : (-((r_mod : ℤ)) : ℤ) = 0 := by
        have hm0 : r_mod = 0 := Nat.mod_eq_zero_of_dvd hdm
        simp [hm0]
      rw [if_pos h0, if_pos hdm]
    · have h0 : (-((r_mod : ℤ)) : ℤ) ≠ 0 := by
        have hm0 : r_mod ≠ 0 := fun h => hdm (Nat.dvd_of_mod_eq_zero h)
        omega
      rw [if_neg h0, if_neg hdm]
  rw [sum_congr rfl hinner, ← Nat.sum_div_divisors q (fun e =>
    ((ArithmeticFunction.moebius e : ℤ) : ℂ) * (if q / e ∣ M then ((q / e : ℕ) : ℂ) else 0))]
  have hgcd_pos : 0 < Nat.gcd M q := Nat.gcd_pos_of_pos_right M hq
  have hdiv_M : (Nat.gcd M q).divisors = q.divisors.filter (fun d => d ∣ M) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, hq.ne', hgcd_pos.ne', Ne, not_false_eq_true,
      Nat.dvd_gcd_iff]
    tauto
  push_cast
  rw [hdiv_M, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hquot_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hd_dvd) hd_pos
  have hqq : q / (q / d) = d :=
    Nat.div_eq_of_eq_mul_left hquot_pos (Nat.mul_div_cancel' hd_dvd).symm
  rw [hqq]
  by_cases hdm : d ∣ M
  · simp only [if_pos hdm]; ring
  · simp only [if_neg hdm, mul_zero]

/-- Explicit factorization `c_{∏_{p ∈ t} p}(M) = ∏_{p ∈ t} (p - 1 if p ∣ M else -1)` for any finite
set `t` of distinct primes. -/
private lemma ramanujanInt_prod_primes (M : ℕ) :
    ∀ (t : Finset ℕ), (∀ p ∈ t, p.Prime) →
      ramanujanInt (∏ p ∈ t, p) M =
        ∏ p ∈ t, (if p ∣ M then ((p : ℤ) - 1) else (-1 : ℤ)) := by
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro _
      simp [ramanujanInt]
  | @insert p s hp_notMem ih =>
      intro hs
      have hp : p.Prime := hs p (mem_insert_self p s)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
      set q := ∏ r ∈ s, r
      have hq_pos : 0 < q := Finset.prod_pos fun r hr => (hs' r hr).pos
      have hnpq : ¬ p ∣ q := by
        rw [hp.prime.dvd_finsetProd_iff]
        rintro ⟨r, hr, hpr⟩
        exact hp_notMem (((hs' r hr).dvd_iff_eq hp.ne_one).mp hpr ▸ hr)
      have hpq_cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr hnpq
      rw [prod_insert hp_notMem, prod_insert hp_notMem, ← ih hs']
      change ramanujanInt (p * q) M =
        (if p ∣ M then ((p : ℤ) - 1) else (-1 : ℤ)) * ramanujanInt q M
      by_cases hpM : p ∣ M
      · rw [if_pos hpM]
        obtain ⟨M', hM'⟩ := hpM
        have hgcd_pq : Nat.gcd M (p * q) = p * Nat.gcd M q := by
          rw [hM', Nat.gcd_mul_left]
          congr 1
          refine Nat.dvd_antisymm
            (Nat.dvd_gcd ((Nat.gcd_dvd_left M' q).trans (dvd_mul_left M' p))
              (Nat.gcd_dvd_right M' q)) ?_
          refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          have hcop_g : (Nat.gcd (p * M') q).Coprime p :=
            hpq_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
          exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (p * M') q)
        set g := Nat.gcd M q
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right M hq_pos
        have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right M q
        have hnpg : ¬ p ∣ g := fun h => hnpq (h.trans hg_dvd_q)
        have hdiv_union : (p * g).divisors =
            g.divisors ∪ g.divisors.map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩ := by
          ext x
          rw [mem_union, Finset.mem_map]
          simp only [Nat.mem_divisors, hg_pos.ne', (Nat.mul_pos hp.pos hg_pos).ne', Ne,
            not_false_eq_true, and_true]
          constructor
          · intro hx
            by_cases hpx : p ∣ x
            · obtain ⟨d, rfl⟩ := hpx
              exact Or.inr ⟨d, (mul_dvd_mul_iff_left hp.ne_zero).mp hx, rfl⟩
            · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hx)
          · rintro (hxg | ⟨d, hdg, rfl⟩)
            · exact hxg.trans (dvd_mul_left g p)
            · dsimp only [Function.Embedding.coeFn_mk]
              exact mul_dvd_mul_left p hdg
        have hdisj : Disjoint g.divisors
            (g.divisors.map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩) := by
          rw [disjoint_left]
          intro x hxg hxp
          rw [Finset.mem_map] at hxp
          rcases hxp with ⟨d, _, rfl⟩
          exact hnpg ((dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors hxg))
        unfold ramanujanInt
        rw [hgcd_pq, hdiv_union, sum_union hdisj, sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hsum1 : ∑ d ∈ g.divisors, (d : ℤ) * (ArithmeticFunction.moebius ((p * q) / d) : ℤ) =
            -(∑ d ∈ g.divisors, (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun d hd => ?_
          have hdq : d ∣ q := (Nat.dvd_of_mem_divisors hd).trans hg_dvd_q
          have hdiv_eq : (p * q) / d = p * (q / d) := Nat.mul_div_assoc p hdq
          have hnp_qd : ¬ p ∣ (q / d) := fun h =>
            hnpq (h.trans ⟨d, (Nat.div_mul_cancel hdq).symm⟩)
          have hcop_qd : p.Coprime (q / d) := hp.coprime_iff_not_dvd.mpr hnp_qd
          rw [hdiv_eq,
            ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
              ArithmeticFunction.isMultiplicative_moebius hcop_qd,
            ArithmeticFunction.moebius_apply_prime hp]
          ring
        have hsum2 : ∑ d ∈ g.divisors,
              (((p * d : ℕ) : ℤ) * (ArithmeticFunction.moebius ((p * q) / (p * d)) : ℤ)) =
            (p : ℤ) * ∑ d ∈ g.divisors, (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [Nat.mul_div_mul_left _ _ hp.pos]
          push_cast
          ring
        rw [hsum1, hsum2]
        ring
      · rw [if_neg hpM]
        have hcop_pM : p.Coprime M := hp.coprime_iff_not_dvd.mpr hpM
        have hgcd_pq : Nat.gcd M (p * q) = Nat.gcd M q := by
          refine Nat.dvd_antisymm ?_
            (Nat.dvd_gcd (Nat.gcd_dvd_left M q)
              ((Nat.gcd_dvd_right M q).trans (dvd_mul_left q p)))
          refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
          have hcop_g : (Nat.gcd M (p * q)).Coprime p :=
            hcop_pM.symm.coprime_dvd_left (Nat.gcd_dvd_left _ _)
          exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_right M (p * q))
        unfold ramanujanInt
        rw [hgcd_pq]
        have hsum1 : ∑ d ∈ (Nat.gcd M q).divisors,
              (d : ℤ) * (ArithmeticFunction.moebius ((p * q) / d) : ℤ) =
            (-1 : ℤ) * ∑ d ∈ (Nat.gcd M q).divisors,
              (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) := by
          rw [mul_sum]
          refine sum_congr rfl fun d hd => ?_
          have hdq : d ∣ q := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right M q)
          have hdiv_eq : (p * q) / d = p * (q / d) := Nat.mul_div_assoc p hdq
          have hnp_qd : ¬ p ∣ (q / d) := fun h =>
            hnpq (h.trans ⟨d, (Nat.div_mul_cancel hdq).symm⟩)
          have hcop_qd : p.Coprime (q / d) := hp.coprime_iff_not_dvd.mpr hnp_qd
          rw [hdiv_eq,
            ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
              ArithmeticFunction.isMultiplicative_moebius hcop_qd,
            ArithmeticFunction.moebius_apply_prime hp]
          ring
        exact hsum1

/-- Local singular-series factor `(p - 1)^{-1}` (when `p ∣ M`) or `-(p - 1)^{-2}` (when `p ∤ M`). -/
def localSingularFactor (M p : ℕ) : ℝ :=
  if p ∣ M then 1 / ((p : ℝ) - 1) else -1 / ((p : ℝ) - 1) ^ 2

private lemma singularTerm_prod_primes (M : ℕ) :
    ∀ (t : Finset ℕ), (∀ p ∈ t, p.Prime) →
      (((ArithmeticFunction.moebius (∏ p ∈ t, p) : ℤ) : ℝ) ^ 2 /
          ((∏ p ∈ t, p).totient : ℝ) ^ 2) * (ramanujanInt (∏ p ∈ t, p) M : ℝ) =
        ∏ p ∈ t, localSingularFactor M p := by
  intro t ht
  have hram := ramanujanInt_prod_primes M t ht
  have hind : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      Squarefree (∏ p ∈ s, p) ∧
        ((ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) ^ 2 = 1) ∧
          (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert p s hp_notMem ih =>
        intro hs
        have hp : p.Prime := hs p (mem_insert_self p s)
        have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
        rcases ih hs' with ⟨hsq, hmu, htot⟩
        have hnp : ¬ p ∣ ∏ r ∈ s, r := by
          rw [hp.prime.dvd_finsetProd_iff]
          rintro ⟨r, hr, hpr⟩
          exact hp_notMem (((hs' r hr).dvd_iff_eq hp.ne_one).mp hpr ▸ hr)
        have hcop : p.Coprime (∏ r ∈ s, r) := hp.coprime_iff_not_dvd.mpr hnp
        rw [prod_insert hp_notMem, prod_insert hp_notMem]
        refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩, ?_, ?_⟩
        · rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
            ArithmeticFunction.isMultiplicative_moebius hcop,
            ArithmeticFunction.moebius_apply_prime hp, mul_pow, hmu]
          norm_num
        · rw [Nat.totient_mul hcop, Nat.totient_prime hp, htot]
  rcases hind t ht with ⟨_, hmu, htot⟩
  have hmu_r : (((ArithmeticFunction.moebius (∏ p ∈ t, p) : ℤ) : ℝ) ^ 2) = 1 := by
    exact_mod_cast hmu
  rw [hmu_r, htot, hram]
  push_cast
  rw [← prod_pow, one_div_mul_eq_div, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (ht p hp).two_le
  have hpr1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith only [this]
  have hcast_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  rw [hcast_sub]
  unfold localSingularFactor
  by_cases hpM : p ∣ M
  · simp only [if_pos hpM]
    rw [sq, div_mul_eq_div_div, div_self hpr1.ne']
  · simp only [if_neg hpM]

private lemma prod_wallis_Icc_ge (Q : ℕ) :
    ((Q : ℝ) + 1) / (2 * (Q : ℝ) + 1) ≤
      ∏ k ∈ Icc 1 Q, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
  induction Q with
  | zero =>
      have hempty : Icc 1 0 = ∅ := Icc_eq_empty (by omega)
      rw [hempty, prod_empty]
      norm_num
  | succ m ih =>
      have hnotMem : m + 1 ∉ Icc 1 m := by simp only [mem_Icc]; omega
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, prod_insert hnotMem]
      set x : ℝ := (m : ℝ) + 1
      have hx1 : 1 ≤ x := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        dsimp only [x]; linarith only [hm0]
      have hcast : ((m + 1 : ℕ) : ℝ) = x := by push_cast; rfl
      rw [hcast]
      have hfac0 : 0 ≤ 1 - 1 / (4 * x ^ 2) := by
        have hx2 : (1 : ℝ) ≤ 4 * x ^ 2 := by nlinarith only [hx1]
        have hle1 : 1 / (4 * x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hx2
        linarith only [hle1]
      have hstep : (x + 1) / (2 * x + 1) ≤
          (1 - 1 / (4 * x ^ 2)) * (x / (2 * x - 1)) := by
        have hd1 : 0 < 2 * x + 1 := by linarith only [hx1]
        have hd2 : 0 < 4 * x ^ 2 := by positivity
        have hd3 : 0 < 2 * x - 1 := by linarith only [hx1]
        have hrhs : (1 - 1 / (4 * x ^ 2)) * (x / (2 * x - 1)) =
            ((4 * x ^ 2 - 1) * x) / (4 * x ^ 2 * (2 * x - 1)) := by
          rw [one_sub_div hd2.ne', div_mul_div_comm]
        rw [hrhs, div_le_div_iff₀ hd1 (mul_pos hd2 hd3)]
        nlinarith only [hx1]
      have hih' : x / (2 * x - 1) ≤ ∏ k ∈ Icc 1 m, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
        have heq1 : 2 * x - 1 = 2 * (m : ℝ) + 1 := by dsimp only [x]; ring
        rw [heq1]
        exact ih
      exact hstep.trans (mul_le_mul_of_nonneg_left hih' hfac0)

private lemma one_le_prod_localSingularFactor {Q M : ℕ} (hQ : 2 ≤ Q) (hM : Even M) :
    (1 : ℝ) ≤ ∏ p ∈ (Icc 2 Q).filter Nat.Prime, (1 + localSingularFactor M p) := by
  set P_Q := (Icc 2 Q).filter Nat.Prime
  have h2_mem : 2 ∈ P_Q := by
    simp only [P_Q, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hQ⟩, Nat.prime_two⟩
  rw [← insert_erase h2_mem, prod_insert (notMem_erase 2 _)]
  have h2_val : 1 + localSingularFactor M 2 = 2 := by
    unfold localSingularFactor
    rw [if_pos (even_iff_two_dvd.mp hM)]
    norm_num
  rw [h2_val]
  -- Map each odd prime `p ∈ P_Q.erase 2` to `k = (p - 1) / 2 ∈ Icc 1 Q`
  set g : ℕ → ℕ := fun p => (p - 1) / 2
  have hmaps : Set.MapsTo g (P_Q.erase 2) (Icc 1 Q) := by
    intro p hp
    have hp_ne2 : p ≠ 2 := ne_of_mem_erase hp
    have hp_in := mem_filter.mp (mem_of_mem_erase hp)
    have hp_le : p ≤ Q := (mem_Icc.mp hp_in.1).2
    have hp3 : 3 ≤ p := lt_of_le_of_ne hp_in.2.two_le (Ne.symm hp_ne2)
    rw [coe_Icc, Set.mem_Icc]
    refine ⟨?_, ?_⟩ <;> dsimp only [g] <;> omega
  have hinj : Set.InjOn g (P_Q.erase 2) := by
    intro p₁ hp₁ p₂ hp₂ hgeq
    have h₁_ne2 : p₁ ≠ 2 := ne_of_mem_erase hp₁
    have h₂_ne2 : p₂ ≠ 2 := ne_of_mem_erase hp₂
    have h₁_pr : p₁.Prime := (mem_filter.mp (mem_of_mem_erase hp₁)).2
    have h₂_pr : p₂.Prime := (mem_filter.mp (mem_of_mem_erase hp₂)).2
    have h₁_odd : p₁ % 2 = 1 := h₁_pr.eq_two_or_odd.resolve_left h₁_ne2
    have h₂_odd : p₂ % 2 = 1 := h₂_pr.eq_two_or_odd.resolve_left h₂_ne2
    dsimp only [g] at hgeq
    omega
  have himg_sub : (P_Q.erase 2).image g ⊆ Icc 1 Q := by
    intro k hk
    rcases mem_image.mp hk with ⟨p, hp, rfl⟩
    exact hmaps hp
  have hprod_odd : ((Q : ℝ) + 1) / (2 * (Q : ℝ) + 1) ≤
      ∏ p ∈ P_Q.erase 2, (1 + localSingularFactor M p) := by
    calc
      ((Q : ℝ) + 1) / (2 * (Q : ℝ) + 1)
        ≤ ∏ k ∈ Icc 1 Q, (1 - 1 / (4 * (k : ℝ) ^ 2)) := prod_wallis_Icc_ge Q
      _ ≤ ∏ k ∈ (P_Q.erase 2).image g, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
          refine Finset.prod_le_prod_of_subset_of_le_one himg_sub (fun k hk => ?_)
            (fun k _ _ => ?_)
          · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
            have h4 : (1 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith only [hk1]
            have hle1 : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h4
            linarith only [hle1]
          · have hpos : 0 ≤ 1 / (4 * (k : ℝ) ^ 2) := by positivity
            linarith only [hpos]
      _ = ∏ p ∈ P_Q.erase 2, (1 - 1 / (4 * (g p : ℝ) ^ 2)) := prod_image hinj
      _ ≤ ∏ p ∈ P_Q.erase 2, (1 + localSingularFactor M p) := by
          refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have hk1 : (1 : ℝ) ≤ g p := by exact_mod_cast (mem_Icc.mp (hmaps hp)).1
            have h4 : (1 : ℝ) ≤ 4 * (g p : ℝ) ^ 2 := by nlinarith only [hk1]
            have hle1 : 1 / (4 * (g p : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h4
            linarith only [hle1]
          · have hp_ne2 : p ≠ 2 := ne_of_mem_erase hp
            have hp_pr : p.Prime := (mem_filter.mp (mem_of_mem_erase hp)).2
            have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left hp_ne2
            have hp3 : 3 ≤ p := lt_of_le_of_ne hp_pr.two_le (Ne.symm hp_ne2)
            have hgp : 2 * g p + 1 = p := by dsimp only [g]; omega
            have hp1_eq : (p : ℝ) - 1 = 2 * (g p : ℝ) := by
              have hr : (2 : ℝ) * (g p : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hgp
              linarith only [hr]
            have h4g : 4 * (g p : ℝ) ^ 2 = ((p : ℝ) - 1) ^ 2 := by rw [hp1_eq]; ring
            rw [h4g]
            unfold localSingularFactor
            by_cases hpM : p ∣ M
            · rw [if_pos hpM]
              have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
              have hp1_pos : 0 < (p : ℝ) - 1 := by linarith only [hpr]
              have hpos1 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
              have hpos2 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
              linarith only [hpos1, hpos2]
            · rw [if_neg hpM]
              ring_nf
              exact le_rfl
  have hQ_pos : 0 < 2 * (Q : ℝ) + 1 := by positivity
  have h1le : (1 : ℝ) ≤ 2 * (((Q : ℝ) + 1) / (2 * (Q : ℝ) + 1)) := by
    rw [mul_div_assoc', one_le_div hQ_pos]
    linarith
  exact h1le.trans (mul_le_mul_of_nonneg_left hprod_odd (by norm_num))

private lemma sum_sqrt_div_sub_one_sq_Icc_le :
    ∀ m : ℕ,
      ∑ n ∈ Icc 3 (m + 2), Real.sqrt (n : ℝ) / ((n : ℝ) - 1) ^ 2 ≤
        4 - 4 / Real.sqrt ((m : ℝ) + 1) := by
  intro m
  induction m with
  | zero =>
      have hempty : Icc 3 2 = ∅ := Icc_eq_empty (by omega)
      rw [hempty, sum_empty]
      simp
  | succ m ih =>
      have hnotMem : m + 3 ∉ Icc 3 (m + 2) := by simp only [mem_Icc]; omega
      have hIcc : Icc 3 (m + 1 + 2) = insert (m + 3) (Icc 3 (m + 2)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert hnotMem]
      set a : ℝ := (m : ℝ) + 1
      have ha1 : 1 ≤ a := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        dsimp only [a]; linarith only [hm0]
      have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
      have ha1_pos : 0 < a + 1 := by linarith only [ha0]
      have hcast3 : ((m + 3 : ℕ) : ℝ) = a + 2 := by dsimp only [a]; push_cast; ring
      have hcast2 : (((m + 1 : ℕ) : ℝ) + 1) = a + 1 := by dsimp only [a]; push_cast; ring
      rw [hcast3, hcast2]
      have hsub1 : (a + 2) - 1 = a + 1 := by ring
      rw [hsub1]
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      have hsa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1_pos
      have hdiff_eq : 4 / Real.sqrt a - 4 / Real.sqrt (a + 1) =
          4 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)) := by
        have hden : 0 < Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a) := by
          positivity
        rw [div_sub_div _ _ hsa.ne' hsa1.ne',
          div_eq_div_iff (mul_ne_zero hsa.ne' hsa1.ne') hden.ne']
        have hsq_diff : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
          calc
            (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)
              = Real.sqrt (a + 1) ^ 2 - Real.sqrt a ^ 2 := by ring
            _ = (a + 1) - a := by rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0.le]
            _ = 1 := by ring
        calc
          (4 * Real.sqrt (a + 1) - Real.sqrt a * 4) *
              (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))
            = 4 * ((Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)) *
                (Real.sqrt a * Real.sqrt (a + 1)) := by ring
          _ = 4 * 1 * (Real.sqrt a * Real.sqrt (a + 1)) := by rw [hsq_diff]
          _ = 4 * (Real.sqrt a * Real.sqrt (a + 1)) := by ring
      have hstep : Real.sqrt (a + 2) / (a + 1) ^ 2 ≤
          4 / Real.sqrt a - 4 / Real.sqrt (a + 1) := by
        rw [hdiff_eq,
          div_le_div_iff₀ (sq_pos_of_pos ha1_pos)
            (by positivity : 0 < Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))]
        have hle_s : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith only [ha0])
        have hb1 : Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a) ≤ 2 * (a + 1) := by
          calc
            Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a)
              ≤ Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt (a + 1)) :=
                mul_le_mul hle_s (by linarith only [hle_s]) (by positivity) hsa1.le
            _ = 2 * Real.sqrt (a + 1) ^ 2 := by ring
            _ = 2 * (a + 1) := by rw [Real.sq_sqrt ha1_pos.le]
        have hb2 : Real.sqrt (a + 2) * Real.sqrt (a + 1) ≤ 2 * (a + 1) := by
          rw [← Real.sqrt_mul (by linarith only [ha0])]
          refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
          nlinarith only [ha1]
        calc
          Real.sqrt (a + 2) *
              (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))
            = (Real.sqrt (a + 2) * Real.sqrt (a + 1)) *
                (Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a)) := by ring
          _ ≤ (2 * (a + 1)) * (2 * (a + 1)) :=
              mul_le_mul hb2 hb1 (by positivity) (by positivity)
          _ = 4 * (a + 1) ^ 2 := by ring
      linarith only [ih, hstep]

private lemma prod_dvd_of_primes_dvd (M : ℕ) :
    ∀ (U : Finset ℕ), (∀ p ∈ U, p.Prime ∧ p ∣ M) → (∏ p ∈ U, p) ∣ M := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | @insert p s hp_notMem ih =>
      intro hU
      have hp : p.Prime := (hU p (mem_insert_self p s)).1
      have hpM : p ∣ M := (hU p (mem_insert_self p s)).2
      have hs : ∀ r ∈ s, r.Prime ∧ r ∣ M := fun r hr => hU r (mem_insert_of_mem hr)
      have hnp : ¬ p ∣ ∏ r ∈ s, r := by
        rw [hp.prime.dvd_finsetProd_iff]
        rintro ⟨r, hr, hpr⟩
        exact hp_notMem (((hs r hr).1.dvd_iff_eq hp.ne_one).mp hpr ▸ hr)
      rw [prod_insert hp_notMem]
      exact (hp.coprime_iff_not_dvd.mpr hnp).mul_dvd_of_dvd_of_dvd hpM (ih hs)

private lemma singular_re_eq_powerset_le (Q M : ℕ) :
    (∑ q ∈ Icc 1 Q,
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ramanujanSum q M).re =
      ∑ t ∈ ((Icc 2 Q).filter Nat.Prime).powerset.filter (fun t => ∏ p ∈ t, p ≤ Q),
        ∏ p ∈ t, localSingularFactor M p := by
  have hreal_sum :
      ∑ q ∈ Icc 1 Q,
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ramanujanSum q M =
        ((∑ q ∈ Icc 1 Q,
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            (ramanujanInt q M : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun q hq => ?_
    rw [ramanujanSum_eq_ramanujanInt (mem_Icc.mp hq).1 M]
  have hre_eq :
      (∑ q ∈ Icc 1 Q,
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ramanujanSum q M).re =
      ∑ q ∈ (Icc 1 Q).filter Squarefree,
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
          (ramanujanInt q M : ℝ) := by
    rw [hreal_sum, Complex.ofReal_re, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hsq : Squarefree q
    · rw [if_pos hsq]
    · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  rw [hre_eq]
  symm
  refine sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    rcases mem_filter.mp ht with ⟨htP, htQ⟩
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp =>
      (mem_filter.mp (mem_powerset.mp htP hp)).2
    have hpos : 1 ≤ ∏ p ∈ t, p := Finset.prod_pos fun p hp => (ht_pr p hp).pos
    have hsq_t : Squarefree (∏ p ∈ t, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hrr
      have hr_mem : r ∈ (∏ p ∈ t, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, (dvd_mul_left r r).trans hrr, (by omega)⟩
      rw [Nat.primeFactors_prod ht_pr] at hr_mem
      have hnot : ¬ r ∣ ∏ p ∈ t.erase r, p := by
        rw [hr.prime.dvd_finsetProd_iff]
        rintro ⟨u, hu, hru⟩
        exact ne_of_mem_erase hu (((ht_pr u (mem_of_mem_erase hu)).dvd_iff_eq hr.ne_one).mp hru)
      rw [← insert_erase hr_mem, prod_insert (notMem_erase r _)] at hrr
      exact hnot ((mul_dvd_mul_iff_left hr.ne_zero).mp hrr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, htQ⟩, hsq_t⟩
  · intro t₁ ht₁ t₂ ht₂ hprod_eq
    have h₁ : ∀ p ∈ t₁, p.Prime := fun p hp =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht₁).1 hp)).2
    have h₂ : ∀ p ∈ t₂, p.Prime := fun p hp =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht₂).1 hp)).2
    rw [← Nat.primeFactors_prod h₁, hprod_eq, Nat.primeFactors_prod h₂]
  · intro q hq
    rcases mem_filter.mp hq with ⟨hq_Icc, hq_sq⟩
    rcases mem_Icc.mp hq_Icc with ⟨hq1, hqQ⟩
    refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hq_sq⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, ?_⟩
    · rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, (Nat.le_of_dvd hq1 hp_dvd).trans hqQ⟩,
        hp_pr⟩
    · rw [Nat.prod_primeFactors_of_squarefree hq_sq]
      exact hqQ
  · intro t ht
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)).2
    exact (singularTerm_prod_primes M t ht_pr).symm

private lemma abs_sum_powerset_gt_le {Q M : ℕ} (hQ2 : 2 ≤ Q) :
    |∑ t ∈ ((Icc 2 Q).filter Nat.Prime).powerset.filter (fun t => ¬ ∏ p ∈ t, p ≤ Q),
        ∏ p ∈ t, localSingularFactor M p| ≤
      (∏ p ∈ (Icc 2 Q).filter Nat.Prime,
        (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|)) / Real.sqrt (Q : ℝ) := by
  have hQr_pos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hsqrtQ_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQr_pos
  rw [Finset.prod_one_add, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun t ht => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      div_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        hsqrtQ_pos.le)
  have ht_gt : (Q : ℝ) < ((∏ p ∈ t, p : ℕ) : ℝ) := by
    have hnat : Q < ∏ p ∈ t, p := Nat.lt_of_not_ge (mem_filter.mp ht).2
    exact_mod_cast hnat
  have h1le_weight : 1 ≤ (∏ p ∈ t, Real.sqrt (p : ℝ)) / Real.sqrt (Q : ℝ) := by
    rw [one_le_div hsqrtQ_pos]
    have hprod_sqrt : Real.sqrt (((∏ p ∈ t, p : ℕ) : ℝ)) = ∏ p ∈ t, Real.sqrt (p : ℝ) := by
      push_cast
      exact Finset.prod_hom_rel (s := t) (r := fun x y => Real.sqrt x = y) (Real.sqrt_one)
        (fun a b c hbc => by rw [← hbc, Real.sqrt_mul (Nat.cast_nonneg a)])
    rw [← hprod_sqrt]
    exact Real.sqrt_le_sqrt ht_gt.le
  rw [Finset.abs_prod, Finset.prod_mul_distrib]
  calc
    ∏ p ∈ t, |localSingularFactor M p|
      ≤ ((∏ p ∈ t, Real.sqrt (p : ℝ)) / Real.sqrt (Q : ℝ)) *
          ∏ p ∈ t, |localSingularFactor M p| :=
        le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1le_weight
    _ = ((∏ p ∈ t, Real.sqrt (p : ℝ)) * ∏ p ∈ t, |localSingularFactor M p|) /
          Real.sqrt (Q : ℝ) := by ring

private lemma prod_sqrt_nondiv_le {Q M : ℕ} (hQ2 : 2 ≤ Q) (hMeven : Even M) :
    ∏ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
        (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|) ≤
      3 * Real.exp 4 := by
  have h2not : 2 ∉ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M) := by
    simp only [mem_filter]
    rintro ⟨_, h2M⟩
    exact h2M (even_iff_two_dvd.mp hMeven)
  have hsub_Icc : ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M) ⊆ Icc 3 Q := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpP, _⟩
    have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hpP).1).1
    have hpQ : p ≤ Q := (mem_Icc.mp (mem_filter.mp hpP).1).2
    have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    exact mem_Icc.mpr ⟨by omega, hpQ⟩
  have hrw : ∀ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
      1 + Real.sqrt (p : ℝ) * |localSingularFactor M p| =
        1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hpM : ¬ p ∣ M := (mem_filter.mp hp).2
    unfold localSingularFactor
    rw [if_neg hpM, abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _), mul_one_div]
  have hexp_le :
      ∏ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|) ≤
        Real.exp (∑ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [prod_congr rfl hrw]
    calc
      ∏ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2)
        ≤ ∏ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
            Real.exp (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) :=
          prod_le_prod
            (fun p _ => add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
            fun p _ => by
              rw [add_comm]
              exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
            Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
  have hsum_le4 :
      ∑ p ∈ ((Icc 2 Q).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 4 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub_Icc
      fun _ _ _ => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)).trans ?_
    have hQm : Q = (Q - 2) + 2 := by omega
    rw [hQm]
    have htel := sum_sqrt_div_sub_one_sq_Icc_le (Q - 2)
    have hpos : 0 ≤ 4 / Real.sqrt (((Q - 2 : ℕ) : ℝ) + 1) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith only [htel, hpos]
  have hexp4 := Real.exp_le_exp.mpr hsum_le4
  have hexp_pos := Real.exp_pos 4
  linarith only [hexp_le, hexp4, hexp_pos]

private lemma prod_sqrt_small_div_le {Q M N K : ℕ} (hNr : (0 : ℝ) < N)
    (hK_le : (K : ℝ) ≤ Real.log (N : ℝ) / 30000) :
    ∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
        (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|) ≤
      (N : ℝ) ^ (1 / 15000 : ℝ) := by
  have hsub_K :
      (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K) ⊆
        Icc 1 K := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpS, hpK⟩
    have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hpS).1).1).1
    exact mem_Icc.mpr ⟨by omega, hpK⟩
  have h3_exp : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp 2
    linarith only [h]
  have hfac : ∀ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
      1 + Real.sqrt (p : ℝ) * |localSingularFactor M p| ≤ Real.exp 2 := by
    intro p hp
    rcases mem_filter.mp (mem_filter.mp hp).1 with ⟨hpP, hpM⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hpP).1).1
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith only [hp2]
    unfold localSingularFactor
    rw [if_pos hpM, abs_of_nonneg (one_div_nonneg.mpr hp1_pos.le), mul_one_div]
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
      refine (Real.sqrt_le_iff).mpr ⟨by linarith only [hp1_pos], ?_⟩
      nlinarith only [hp2]
    have hdiv_le : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 2 :=
      (div_le_iff₀ hp1_pos).mpr hsqrt_le
    linarith only [hdiv_le, h3_exp]
  have hcard_K :
      ((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K)).card ≤ K := by
    simpa [Nat.card_Icc] using card_le_card hsub_K
  calc
    ∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
        (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|)
      ≤ ∏ _p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
          Real.exp 2 :=
        prod_le_prod
          (fun _ _ => add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
          hfac
    _ = (Real.exp 2) ^
          ((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K)).card :=
        prod_const _
    _ ≤ (Real.exp 2) ^ K :=
        pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hcard_K
    _ = Real.exp ((K : ℝ) * 2) := (Real.exp_nat_mul 2 K).symm
    _ ≤ Real.exp (Real.log (N : ℝ) * (1 / 15000 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [hK_le])
    _ = (N : ℝ) ^ (1 / 15000 : ℝ) := (Real.rpow_def_of_pos hNr _).symm

private lemma prod_sqrt_large_div_le {Q M N K : ℕ} (hNr : (0 : ℝ) < N)
    (hM2 : 2 ≤ M) (hM4N : M ≤ 4 * N) (hK_ge : Real.exp 15000 ≤ (K : ℝ)) :
    ∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
        (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|) ≤
      (4 * (N : ℝ)) ^ (1 / 15000 : ℝ) := by
  have h5_exp : (5 : ℝ) ≤ Real.exp 15000 := by
    have h := Real.add_one_le_exp 15000
    linarith only [h]
  have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith only [h]
  have hfac :
      ∀ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
        1 + Real.sqrt (p : ℝ) * |localSingularFactor M p| ≤ Real.exp 1 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpS, hpK⟩
    have hpM : p ∣ M := (mem_filter.mp hpS).2
    have hpr_gt : (K : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hpK)
    have hp5 : (5 : ℝ) ≤ p := by linarith only [h5_exp, hK_ge, hpr_gt]
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith only [hp5]
    unfold localSingularFactor
    rw [if_pos hpM, abs_of_nonneg (one_div_nonneg.mpr hp1_pos.le), mul_one_div]
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 := by
      refine (Real.sqrt_le_iff).mpr ⟨hp1_pos.le, ?_⟩
      nlinarith only [hp5]
    have hdiv_le : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 1 :=
      (div_le_one hp1_pos).mpr hsqrt_le
    linarith only [hdiv_le, h2_exp]
  have hprod_dvd_M :
      (∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K), p) ∣
        M :=
    prod_dvd_of_primes_dvd M _ fun p hp =>
      ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2,
       (mem_filter.mp (mem_filter.mp hp).1).2⟩
  have hexp_le_4N :
      Real.exp
          ((((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter
            (fun p => ¬ p ≤ K)).card : ℝ) * 15000) ≤
        4 * (N : ℝ) := by
    have hnat_le :
        ∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K), p ≤
          4 * N :=
      (Nat.le_of_dvd (by omega) hprod_dvd_M).trans hM4N
    have hreal_le :
        ((∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
          p : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast hnat_le
    calc
      Real.exp
          ((((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter
            (fun p => ¬ p ≤ K)).card : ℝ) * 15000)
        = (Real.exp 15000) ^
            ((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter
              (fun p => ¬ p ≤ K)).card :=
          Real.exp_nat_mul 15000 _
      _ = ∏ _p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
            Real.exp 15000 :=
          (prod_const _).symm
      _ ≤ ∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
            (p : ℝ) := by
          refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
          have hpr_gt : (K : ℝ) < (p : ℝ) := by
            exact_mod_cast (Nat.lt_of_not_ge (mem_filter.mp hp).2)
          linarith only [hK_ge, hpr_gt]
      _ = ((∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
            p : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ 4 * (N : ℝ) := hreal_le
  have hcard_log :
      (((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter
        (fun p => ¬ p ≤ K)).card : ℝ) ≤
        Real.log (4 * (N : ℝ)) * (1 / 15000 : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le_4N
    rw [Real.log_exp] at hlog
    linarith only [hlog]
  have h4N_pos : 0 < 4 * (N : ℝ) := by linarith only [hNr]
  calc
    ∏ p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
        (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|)
      ≤ ∏ _p ∈ (((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
          Real.exp 1 :=
        prod_le_prod
          (fun _ _ => add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
          hfac
    _ = (Real.exp 1) ^
          ((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter
            (fun p => ¬ p ≤ K)).card :=
        prod_const _
    _ = Real.exp
          ((((((Icc 2 Q).filter Nat.Prime).filter (fun p => p ∣ M)).filter
            (fun p => ¬ p ≤ K)).card : ℝ) * 1) :=
        (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (Real.log (4 * (N : ℝ)) * (1 / 15000 : ℝ)) := by
        rw [mul_one]
        exact Real.exp_le_exp.mpr hcard_log
    _ = (4 * (N : ℝ)) ^ (1 / 15000 : ℝ) :=
        (Real.rpow_def_of_pos h4N_pos _).symm

/-- **Uniform truncated singular-series lower bound.** There exists `N_ss` such that for all
`N ≥ N_ss` and all even `M` with `2 ≤ M ≤ 4N`,
`Re ∑_{1 ≤ q ≤ ⌊N^{1/3000}⌋} (μ(q)² / φ(q)²) c_q(M) ≥ 1 / 2`. -/
theorem exists_truncated_singular_series_ge_half :
    ∃ N_ss : ℕ, ∀ N : ℕ, N_ss ≤ N → ∀ M : ℕ, Even M → 2 ≤ M → M ≤ 4 * N →
      (1 / 2 : ℝ) ≤
        (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ramanujanSum q M).re := by
  have hlim : ∀ᶠ N : ℕ in atTop,
      2 ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ ∧
        Real.exp 15000 + 1 ≤ Real.log (N : ℝ) / 30000 ∧
          ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ)) /
              Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ≤
            (1 / 2 : ℝ) := by
    have ht_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hevQ : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
      ht_rpow.eventually_ge_atTop 4
    have hev_log : ∀ᶠ N : ℕ in atTop, Real.exp 15000 + 1 ≤ Real.log (N : ℝ) / 30000 := by
      have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [ht_log.eventually_ge_atTop (30000 * (Real.exp 15000 + 1))] with N hN
      linarith only [hN]
    have ht_neg : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 30000 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 30000)).comp
        tendsto_natCast_atTop_atTop
    have hev_small : ∀ᶠ N : ℕ in atTop,
        ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2) *
            (N : ℝ) ^ (-(1 / 30000 : ℝ)) <
          (1 / 2 : ℝ) := by
      have ht_mul := ht_neg.const_mul
        ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2)
      rw [mul_zero] at ht_mul
      exact ht_mul.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hevQ, hev_log, hev_small, eventually_ge_atTop 1] with N hQ4 hlogK hsm hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hQ2 : 2 ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ := by
      have h24 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) := by linarith only [hQ4]
      exact (show 2 = ⌊(2 : ℝ)⌋₊ by norm_num) ▸ Nat.floor_mono h24
    refine ⟨hQ2, hlogK, ?_⟩
    have hQ_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3000 : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) := by
      have hlt : (N : ℝ) ^ (1 / 3000 : ℝ) < (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith only [hlt, hQ4]
    have hsqrtQ :
        (N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2 ≤ Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) := by
      have hsq_eq : Real.sqrt ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3000 : ℝ)) =
          (N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_eq_rpow ((N : ℝ) ^ (1 / 3000 : ℝ)), ← Real.rpow_mul hNr.le]
        norm_num
        ring
      rw [← hsq_eq]
      exact Real.sqrt_le_sqrt hQ_half
    have hC0_nn : 0 ≤ 3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 4).le)
        (Real.rpow_nonneg (by norm_num) _)
    calc
      ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ)) /
          Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ)
        ≤ ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ)) /
            ((N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hC0_nn (Real.rpow_nonneg hNr.le _))
            (div_pos (Real.rpow_pos_of_pos hNr _) (Real.sqrt_pos.mpr zero_lt_two)) hsqrtQ
      _ = ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2) *
            ((N : ℝ) ^ (2 / 15000 : ℝ) / (N : ℝ) ^ (1 / 6000 : ℝ)) := by
          rw [div_div_eq_mul_div]
          ring
      _ = ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2) *
            (N : ℝ) ^ (-(1 / 30000 : ℝ)) := by
          rw [← Real.rpow_sub hNr]
          congr 2
          norm_num
      _ ≤ 1 / 2 := hsm.le
  obtain ⟨N_ss, hN_ss⟩ := eventually_atTop.mp hlim
  refine ⟨max N_ss 1, fun N hN M hMeven hM2 hM4N => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hQ2, hlogK, htail_le⟩ := hN_ss N ((le_max_left _ _).trans hN)
  rw [singular_re_eq_powerset_le]
  have hK_ge : Real.exp 15000 ≤ (⌊Real.log (N : ℝ) / 30000⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (N : ℝ) / 30000)
    linarith only [hlogK, hlt]
  have hK_le : (⌊Real.log (N : ℝ) / 30000⌋₊ : ℝ) ≤ Real.log (N : ℝ) / 30000 :=
    Nat.floor_le (le_trans (add_nonneg (Real.exp_pos 15000).le zero_le_one) hlogK)
  have hprod_split :
      ∏ p ∈ (Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime,
          (1 + localSingularFactor M p) =
        ∑ t ∈ ((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).powerset.filter
            (fun t => ∏ p ∈ t, p ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊),
          (∏ p ∈ t, localSingularFactor M p) +
        ∑ t ∈ ((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).powerset.filter
            (fun t => ¬ ∏ p ∈ t, p ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊),
          (∏ p ∈ t, localSingularFactor M p) := by
    rw [Finset.prod_one_add, sum_filter_add_sum_filter_not]
  have hmain_ge1 := one_le_prod_localSingularFactor hQ2 hMeven
  have hQr_pos : (0 : ℝ) < ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ := by
    exact_mod_cast (show 0 < ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ by omega)
  have hsqrtQ_pos : 0 < Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) :=
    Real.sqrt_pos.mpr hQr_pos
  have hnon := prod_sqrt_nondiv_le hQ2 hMeven
  have hsm := prod_sqrt_small_div_le (Q := ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊) (M := M) hNr hK_le
  have hlg := prod_sqrt_large_div_le (Q := ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊) hNr hM2 hM4N hK_ge
  have hprod_upper :
      ∏ p ∈ (Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime,
          (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|) ≤
        (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ) := by
    rw [← prod_filter_mul_prod_filter_not ((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime)
      (fun p => p ∣ M),
      ← prod_filter_mul_prod_filter_not
        (((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).filter (fun p => p ∣ M))
        (fun p => p ≤ ⌊Real.log (N : ℝ) / 30000⌋₊)]
    have hSM := mul_le_mul hsm hlg
      (Finset.prod_nonneg fun _ _ =>
        add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
      (Real.rpow_nonneg hNr.le _)
    have h4N_nn : 0 ≤ 4 * (N : ℝ) := by linarith only [hNr]
    calc
      ((∏ p ∈ (((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).filter
            (fun p => p ∣ M)).filter (fun p => p ≤ ⌊Real.log (N : ℝ) / 30000⌋₊),
          (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|)) *
        ∏ p ∈ (((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).filter
            (fun p => p ∣ M)).filter (fun p => ¬ p ≤ ⌊Real.log (N : ℝ) / 30000⌋₊),
          (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|)) *
        ∏ p ∈ ((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          (1 + Real.sqrt (p : ℝ) * |localSingularFactor M p|)
        ≤ ((N : ℝ) ^ (1 / 15000 : ℝ) * (4 * (N : ℝ)) ^ (1 / 15000 : ℝ)) * (3 * Real.exp 4) :=
          mul_le_mul hSM hnon
            (Finset.prod_nonneg fun _ _ =>
              add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
            (mul_nonneg (Real.rpow_nonneg hNr.le _) (Real.rpow_nonneg h4N_nn _))
      _ = (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) *
            ((N : ℝ) ^ (1 / 15000 : ℝ) * (N : ℝ) ^ (1 / 15000 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hNr.le]
          ring
      _ = (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ) := by
          rw [← Real.rpow_add hNr]
          norm_num
  have htail_bound :
      |∑ t ∈ ((Icc 2 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).filter Nat.Prime).powerset.filter
          (fun t => ¬ ∏ p ∈ t, p ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊),
        ∏ p ∈ t, localSingularFactor M p| ≤ 1 / 2 :=
    ((abs_sum_powerset_gt_le hQ2).trans
      (div_le_div_of_nonneg_right hprod_upper hsqrtQ_pos.le)).trans htail_le
  have htail_upper := (abs_le.mp htail_bound).2
  linarith only [hprod_split, hmain_ge1, htail_upper]

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_dyadicIntervalGridSum_sq_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.div_three_le_dyadicTentCount
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.disjoint_innerMajorArc
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.card_innerMajorArc_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_tail_dyadicIntervalGridSum_sq_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.le_two_mul_totient_sq_of_squarefree
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ramanujanSum_eq_ramanujanInt
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.exists_truncated_singular_series_ge_half
