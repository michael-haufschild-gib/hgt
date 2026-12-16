import GaloisForLFunctions.RHTower.MobiusPrimeSemiprimeCellMatching

/-!
# Arbitrary-Roughness Prime-to-Semiprime Dipole Matching, Smooth Goldbach Annihilation, and the Cubic-Rough Short-Window Möbius Surplus

In `RHTower.PrimeCells.exists_prime_semiprime_matching`, every prime `p ∈ (R, 2 R]` is matched
injectively inside its own polylogarithmic cell of width `≤ 2 R / (log R)^B` to a squarefree
semiprime `q r` with `q ∈ {2, 3, 5}`, because `(99 / 100)(1 / 2 + 1 / 3 + 1 / 5) > 101 / 100`.
This module proves that no fixed pre-sieve roughness cutoff `minFac n ≥ z₀` can escape local
prime-to-semiprime dipole matching or smooth Möbius-signed Goldbach cancellation, whereas crossing
into the cubic-rough regime `2 R < (minFac n)^3` reverses the local balance macroscopically in
every polylogarithmic subwindow:

1. **Arbitrary-roughness Mertens band & cellwise prime-to-semiprime matching
   (`exists_primeReciprocalBand_ge`, `exists_arbitrary_rough_prime_semiprime_matching`):**
   By Mertens' second theorem (`RHTower.Sieve.le_mertensS`), for every fixed roughness threshold
   `z₀ : ℕ` there exists `Z₁ ≥ max z₀ 2` such that `∑_{z₀ ≤ q ≤ Z₁, q prime} 1 / q ≥ 102 / 99`.
   Consequently, for every `B > 0` and all sufficiently large `R`, an injection `φ` on
   `windowPrimes R (2 * R)` maps every prime `p ∈ (R, 2 R]` to a `z₀`-rough squarefree semiprime
   `φ(p) ∈ (R, 2 R]` (`minFac (φ p) ≥ z₀`, `μ(φ p) = +1`) at distance `|φ(p) - p| ≤ 2 R / (log R)^B`.

2. **Bilinear second-difference identity & fourth-power smooth Goldbach dipole annihilation
   (`moebius_goldbach_kernel_dipole_eq_second_diff`, `abs_moebius_goldbach_smooth_dipole_le`):**
   On any matched dipole set `D = P ∪ P.image φ` with `μ(p) = -1` and `μ(φ p) = +1`, the
   Möbius-weighted bilinear Goldbach sum `∑_{a, b ∈ D} μ(a) μ(b) K(a + b)` collapses to the double
   sum of mixed second differences `(K(φ p₁ + φ p₂) - K(φ p₁ + p₂)) - (K(p₁ + φ p₂) - K(p₁ + p₂))`.
   Whenever `K(n) = f(n)` for differentiable `f : ℝ → ℝ` with `L₂`-Lipschitz derivative, the Mean
   Value Theorem bounds the entire bilinear Goldbach sum by `L₂ Δ² |P|²`.

3. **Sharp `(2 R)^(1/3)` cubic-rough phase transition: two-band Mertens-first `6 / 7` semiprime
   ceiling, uniform `+1 / 14` short-window `-μ` surplus, and dipole-injection impossibility
   (`exists_card_cubicRoughSemiprimesIn_le`, `cubicRoughWindow_moebius_classification`,
   `exists_cubicRoughWindow_neg_moebius_surplus_and_no_injOn`):**
   Splitting cubic-rough semiprime factors `p ∈ ((2 R)^(1/3), (2 R)^(1/2)]` at `(2 R)^(5/12)` and
   applying Mertens' first theorem on each sub-band (`3 / 7 + 2 / 5 = 29 / 35 < 6 / 7 < 13 / 14`)
   proves that in every subwindow `(u, v] ⊆ [R, 2 R]` of width `≥ R / (log R)^B`, cubic-rough
   semiprimes fall strictly below primes by at least `(1 / 14)(v - u) / log R`, forbidding any
   prime-to-cubic-rough-semiprime injection and forcing `∑_{n ∈ D} (-μ(n)) ≥ (1 / 14)(v - u) / log R`
   across every subset `windowPrimes u v ⊆ D ⊆ cubicRoughWindow R u v`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Filter Topology _root_.RHTower _root_.RHTower.PrimeCells
open _root_.RHTower.Sieve
  (mertensS mertensSecondLowerConst le_mertensS logLog mertensA mertensFirstConst
    abs_mertensA_sub_log_le)
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Arbitrary-Roughness Mertens Bands and Cellwise Prime-to-Semiprime Matching -/

private lemma minFac_mul_of_prime_lt {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    (p * r).minFac = p := by
  have hne1 : p * r ≠ 1 := by
    have hp2 := hp.two_le
    have hr2 := hr.two_le
    nlinarith
  have hm_pr : (p * r).minFac.Prime := Nat.minFac_prime hne1
  have hm_dvd : (p * r).minFac ∣ p * r := Nat.minFac_dvd (p * r)
  have hm_le : (p * r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)
  rcases hm_pr.dvd_mul.mp hm_dvd with h1 | h2
  · exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp h1
  · have hmr := (Nat.prime_dvd_prime_iff_eq hm_pr hr).mp h2
    omega

/-- **Unbounded prime-reciprocal supply above any fixed cutoff `z₀`:**
for every `z₀ : ℕ` and `M : ℝ`, there exists `Z₁ ≥ max z₀ 2` such that the primes in `[z₀, Z₁]`
have reciprocal sum at least `M`. -/
theorem exists_primeReciprocalBand_ge (z₀ : ℕ) (M : ℝ) :
    ∃ Z₁ : ℕ, max z₀ 2 ≤ Z₁ ∧
      M ≤ ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q), 1 / (q : ℝ) := by
  have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hev : ∀ᶠ x : ℝ in atTop,
      ((max z₀ 2 : ℕ) : ℝ) ≤ x ∧ M + mertensSecondLowerConst + (z₀ : ℝ) ≤ Real.log (Real.log x) :=
    (eventually_ge_atTop _).and (htend.eventually_ge_atTop _)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  set Z₁ : ℕ := max (max z₀ 2) ⌈X⌉₊
  have hZ_ge_max : max z₀ 2 ≤ Z₁ := le_max_left _ _
  have hZ2 : 2 ≤ Z₁ := (le_max_right z₀ 2).trans hZ_ge_max
  have hXZ : X ≤ (Z₁ : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨_, hll⟩ := hX (Z₁ : ℝ) hXZ
  refine ⟨Z₁, hZ_ge_max, ?_⟩
  have hsplit :
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q), 1 / (q : ℝ) +
        ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q), 1 / (q : ℝ) = mertensS Z₁ := by
    unfold mertensS
    exact sum_filter_add_sum_filter_not (Nat.primesLE Z₁) (fun q => z₀ ≤ q) (fun q => 1 / (q : ℝ))
  have hsmall_sub : (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q) ⊆ Finset.range z₀ := by
    intro q hq
    rw [mem_range]
    have hnq := (mem_filter.mp hq).2
    omega
  have hsmall_le :
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q), 1 / (q : ℝ) ≤ (z₀ : ℝ) := by
    calc
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q), 1 / (q : ℝ)
          ≤ ∑ q ∈ Finset.range z₀, 1 / (q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsmall_sub fun _ _ _ => by positivity
      _ ≤ ∑ _q ∈ Finset.range z₀, (1 : ℝ) := by
            refine sum_le_sum fun q _ => ?_
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · norm_num
            · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp
              exact div_le_one_of_le₀ hq1 (by positivity)
      _ = (z₀ : ℝ) := by simp
  have hmert := le_mertensS hZ2
  unfold logLog at hmert
  linarith

/-- Divided-window prime lower bound uniformly across `2 ≤ q ≤ Z₁` for arbitrary fixed `Z₁ ≥ 2`. -/
private lemma exists_card_windowPrimes_div_ge_le_Z (B : ℝ) {Z₁ : ℕ} (hZ₁ : 2 ≤ Z₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ q : ℝ, 2 ≤ q → q ≤ (Z₁ : ℝ) →
      ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R → R / Real.log R ^ B ≤ v - u →
      (1 - ε) * (v - u) / (q * Real.log R) ≤ ((windowPrimes (u / q) (v / q)).card : ℝ) := by
  set A : ℕ := ⌈B⌉₊ + 1 with hA
  have hAB : B + 1 ≤ A := by
    have hceil := Nat.le_ceil B
    rw [hA]; push_cast; linarith
  have hZpos : (0 : ℝ) < (Z₁ : ℝ) := by exact_mod_cast (show 0 < Z₁ by omega)
  obtain ⟨C, hC, T, hT, hθ⟩ := exists_abs_theta_sub_le A
  have hev : ∀ᶠ R : ℝ in atTop,
      (Z₁ : ℝ) * T ≤ R ∧ 1 ≤ Real.log R ∧ 2 * Real.log (Z₁ : ℝ) ≤ Real.log R ∧
        4 * C * 2 ^ A / ε ≤ Real.log R :=
    (eventually_ge_atTop _).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and
        (Real.tendsto_log_atTop.eventually_ge_atTop _)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨max X 3, le_max_right _ _, fun R hR q hq2 hqZ u v hRu huv hv hgap => ?_⟩
  obtain ⟨hTR, hL1, hLZ, hLC⟩ := hX R ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right X 3).trans hR)
  have hL0 : 0 < Real.log R := by linarith
  have hq0 : 0 < q := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le hR0 hRu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hab : u / q ≤ v / q := by gcongr
  have haT : T ≤ u / q := by
    rw [le_div_iff₀ hq0]
    have hTq : T * q ≤ T * (Z₁ : ℝ) := by gcongr
    linarith
  have hinc := abs_theta_increment_le hC.le hT hθ haT hab
  have hloga : Real.log R / 2 ≤ Real.log (u / q) := by
    have h1 : R / (Z₁ : ℝ) ≤ u / q := by
      rw [div_le_div_iff₀ hZpos hq0]
      nlinarith
    have h2 : Real.log (R / (Z₁ : ℝ)) ≤ Real.log (u / q) := Real.log_le_log (by positivity) h1
    rw [Real.log_div hR0.ne' hZpos.ne'] at h2
    linarith
  have hlogb : Real.log (v / q) ≤ Real.log R := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hq0]
    nlinarith
  have hLA0 : 0 < (Real.log R / 2) ^ A := by positivity
  have hLA : (Real.log R / 2) ^ A ≤ Real.log (u / q) ^ A := by gcongr
  have herr : 2 * C * (v / q) / Real.log (u / q) ^ A ≤ ε * ((v - u) / q) := by
    have h1 : 2 * C * (v / q) / Real.log (u / q) ^ A ≤
        1 / q * (4 * C * 2 ^ A * (R / Real.log R ^ A)) := by
      calc
        2 * C * (v / q) / Real.log (u / q) ^ A
            ≤ 2 * C * (v / q) / (Real.log R / 2) ^ A :=
              div_le_div_of_nonneg_left (by positivity) hLA0 hLA
        _ ≤ 2 * C * (2 * R / q) / (Real.log R / 2) ^ A := by gcongr
        _ = 1 / q * (4 * C * 2 ^ A * (R / Real.log R ^ A)) := by
              rw [div_pow]; field_simp; ring
    have h2 : R / Real.log R ^ A ≤ R / Real.log R ^ B / Real.log R :=
      rpow_logPow_le hR0.le hL1 hAB
    have h3 : 4 * C * 2 ^ A * (R / Real.log R ^ B / Real.log R) ≤ ε * (R / Real.log R ^ B) := by
      rw [div_le_iff₀ hε] at hLC
      have hqB : 0 ≤ R / Real.log R ^ B := by positivity
      rw [mul_div_assoc', div_le_iff₀ hL0]
      nlinarith
    have h4 : ε * (R / Real.log R ^ B) ≤ ε * (v - u) := by gcongr
    have h5 : 4 * C * 2 ^ A * (R / Real.log R ^ A) ≤ ε * (v - u) := by
      have hC0 : 0 ≤ 4 * C * 2 ^ A := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
    calc
      2 * C * (v / q) / Real.log (u / q) ^ A ≤ 1 / q * (4 * C * 2 ^ A * (R / Real.log R ^ A)) := h1
      _ ≤ 1 / q * (ε * (v - u)) := by gcongr
      _ = ε * ((v - u) / q) := by ring
  have hθge : (1 - ε) * ((v - u) / q) ≤ Chebyshev.theta (v / q) - Chebyshev.theta (u / q) := by
    have hlow := (abs_le.mp hinc).1
    have e : v / q - u / q = (v - u) / q := by ring
    rw [e] at hlow
    linarith
  have hcard := theta_sub_le_card_mul_log (show 0 ≤ u / q by positivity) hab
  have hc0 : (0 : ℝ) ≤ (windowPrimes (u / q) (v / q)).card := Nat.cast_nonneg _
  have hmain : (1 - ε) * ((v - u) / q) ≤ ((windowPrimes (u / q) (v / q)).card : ℝ) * Real.log R :=
    hθge.trans (hcard.trans (mul_le_mul_of_nonneg_left hlogb hc0))
  rw [div_le_iff₀ (by positivity)]
  calc
    (1 - ε) * (v - u) = (1 - ε) * ((v - u) / q) * q := by field_simp
    _ ≤ ((windowPrimes (u / q) (v / q)).card : ℝ) * Real.log R * q := by gcongr
    _ = ((windowPrimes (u / q) (v / q)).card : ℝ) * (q * Real.log R) := by ring

private def roughSemiprimeTargets (z₀ Z₁ : ℕ) (u v : ℝ) : Finset ℕ :=
  ((Nat.primesLE Z₁).filter (fun q => z₀ ≤ q)).biUnion fun q =>
    (windowPrimes (u / q) (v / q)).image (q * ·)

private lemma mem_roughSemiprimeTargets {z₀ Z₁ : ℕ} {u v : ℝ}
    (hu : ((Z₁ : ℝ) + 1) ^ 2 ≤ u) (huv : u ≤ v) {n : ℕ}
    (hn : n ∈ roughSemiprimeTargets z₀ Z₁ u v) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ z₀ ≤ q ∧ q ≤ Z₁ ∧ Z₁ < r ∧
      n = q * r ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v := by
  unfold roughSemiprimeTargets at hn
  obtain ⟨q, hq, hn'⟩ := mem_biUnion.mp hn
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hn'
  obtain ⟨hq_pLE, hqz₀⟩ := mem_filter.mp hq
  obtain ⟨hqZ₁, hqp⟩ := Nat.mem_primesLE.mp hq_pLE
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
  have hqZ' : (q : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hqZ₁
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hv0 : 0 ≤ v := hu0.trans huv
  obtain ⟨hrp, hlt, hle⟩ := (mem_windowPrimes (by positivity) (by positivity)).mp hr
  rw [div_lt_iff₀ hq0] at hlt
  rw [le_div_iff₀ hq0] at hle
  have hZr : (Z₁ : ℝ) < (r : ℝ) := by
    by_contra hleZ
    push Not at hleZ
    have hprod : (r : ℝ) * (q : ℝ) ≤ (Z₁ : ℝ) * (Z₁ : ℝ) := by gcongr
    nlinarith
  exact ⟨q, r, hqp, hrp, hqz₀, hqZ₁, by exact_mod_cast hZr, rfl,
    by push_cast; linarith, by push_cast; linarith⟩

private lemma card_roughSemiprimeTargets {z₀ Z₁ : ℕ} {u v : ℝ}
    (hu : ((Z₁ : ℝ) + 1) ^ 2 ≤ u) (huv : u ≤ v) :
    (roughSemiprimeTargets z₀ Z₁ u v).card =
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q), (windowPrimes (u / q) (v / q)).card := by
  unfold roughSemiprimeTargets
  rw [card_biUnion]
  · refine sum_congr rfl fun q hq => card_image_of_injOn fun r _ r' _ h => ?_
    have hqp := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
    exact Nat.eq_of_mul_eq_mul_left hqp.pos h
  · intro q hq q' hq' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn hn'
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    have hv0 : 0 ≤ v := hu0.trans huv
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hn
    obtain ⟨r', hr', h⟩ := mem_image.mp hn'
    obtain ⟨hqZ, hqp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    obtain ⟨hqZ', hqp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq').1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hq0' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hqp'.pos
    obtain ⟨hrp, hlt, -⟩ := (mem_windowPrimes (by positivity) (by positivity)).mp hr
    obtain ⟨hrp', hlt', -⟩ := (mem_windowPrimes (by positivity) (by positivity)).mp hr'
    rw [div_lt_iff₀ hq0] at hlt
    rw [div_lt_iff₀ hq0'] at hlt'
    have hqr : q < r := by
      have hqR : (q : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hqZ
      have hrR : (Z₁ : ℝ) < (r : ℝ) := by
        by_contra hle
        push Not at hle
        have hprod : (r : ℝ) * (q : ℝ) ≤ (Z₁ : ℝ) * (Z₁ : ℝ) := by gcongr
        nlinarith
      exact_mod_cast lt_of_le_of_lt hqR hrR
    have hqr' : q' < r' := by
      have hqR' : (q' : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hqZ'
      have hrR' : (Z₁ : ℝ) < (r' : ℝ) := by
        by_contra hle
        push Not at hle
        have hprod : (r' : ℝ) * (q' : ℝ) ≤ (Z₁ : ℝ) * (Z₁ : ℝ) := by gcongr
        nlinarith
      exact_mod_cast lt_of_le_of_lt hqR' hrR'
    exact hne (prime_eq_of_mul_eq hqp' hrp' hqp hrp hqr' hqr h).symm

/-- **Arbitrary-roughness cellwise prime-to-semiprime matching:**
for every fixed roughness cutoff `z₀ : ℕ` and every `B > 0`, there exist `Z₁ ≥ max z₀ 2` and `R₀`
such that for all `R ≥ R₀`, every prime `p ∈ windowPrimes R (2 * R)` is matched injectively to a
`z₀`-rough squarefree semiprime `φ(p) ∈ (R, 2 R]` (`minFac (φ p) ≥ z₀`, `μ(φ p) = +1`) at
distance `|φ(p) - p| ≤ 2 R / (log R)^B`. -/
theorem exists_arbitrary_rough_prime_semiprime_matching (z₀ : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ Z₁ : ℕ, max z₀ 2 ≤ Z₁ ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∃ φ : ℕ → ℕ, Set.InjOn φ ↑(windowPrimes R (2 * R)) ∧
        (∀ p ∈ windowPrimes R (2 * R),
          R < φ p ∧ φ p ≤ 2 * R ∧ Squarefree (φ p) ∧ (φ p).primeFactors.card = 2 ∧
            z₀ ≤ (φ p).minFac) ∧
        (∀ p ∈ windowPrimes R (2 * R),
          |(φ p : ℝ) - p| ≤ 2 * R / Real.log R ^ B ∧ (μ p = -1 ∧ μ (φ p) = 1)) ∧
        Disjoint (windowPrimes R (2 * R)) ((windowPrimes R (2 * R)).image φ) ∧
        windowPrimes R (2 * R) ∪ (windowPrimes R (2 * R)).image φ ⊆ Ioc R (2 * R) := by
  obtain ⟨Z₁, hZ₁_max, hQ_sum⟩ := exists_primeReciprocalBand_ge z₀ (102 / 99)
  have hZ₁2 : 2 ≤ Z₁ := (le_max_right z₀ 2).trans hZ₁_max
  obtain ⟨R₁, -, hup⟩ := exists_card_windowPrimes_le B (ε := 1 / 100) (by norm_num)
  obtain ⟨R₂, -, hlow⟩ := exists_card_windowPrimes_div_ge_le_Z B hZ₁2 (ε := 1 / 100) (by norm_num)
  have hev : ∀ᶠ R : ℝ in atTop,
      R₁ ≤ R ∧ R₂ ≤ R ∧ ((Z₁ : ℝ) + 1) ^ 2 ≤ R ∧ 1 ≤ Real.log R :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (Real.tendsto_log_atTop.eventually_ge_atTop 1)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨Z₁, hZ₁_max, ⌈X⌉₊, fun R hR => ?_⟩
  have hRX : X ≤ (R : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hR)
  obtain ⟨hR1, hR2, hRZ, hL1⟩ := hX (R : ℝ) hRX
  have hR0 : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hRZ
  have hL0 : 0 < Real.log R := by linarith
  have hx : 1 ≤ Real.log R ^ B := Real.one_le_rpow hL1 hB.le
  obtain ⟨hJ1, hhlow, hhup, hJh⟩ := cell_scale hR0 hx
  set h : ℝ := (R : ℝ) / ⌊Real.log R ^ B⌋₊ with hhdef
  rw [← hhdef] at hhlow hhup hJh
  have hh : 0 < h := by rw [hhdef]; positivity
  have hcell : ∀ i < ⌊Real.log R ^ B⌋₊,
      (R : ℝ) ≤ R + i * h ∧ (R : ℝ) + i * h ≤ R + (i + 1) * h ∧
        (R : ℝ) + (i + 1) * h ≤ 2 * R ∧
        (R : ℝ) / Real.log R ^ B ≤ R + (i + 1) * h - (R + i * h) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ ⌊Real.log R ^ B⌋₊ := by exact_mod_cast hi
    have h1 : (0 : ℝ) ≤ i * h := by positivity
    have h2 : ((i : ℝ) + 1) * h ≤ ⌊Real.log R ^ B⌋₊ * h := by gcongr
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hPmem : ∀ p ∈ windowPrimes R (2 * R), p.Prime ∧ (R : ℝ) < p ∧ (p : ℝ) ≤ 2 * R :=
    fun p hp => (mem_windowPrimes (by positivity) (by positivity)).mp hp
  have hPc : ∀ p ∈ windowPrimes R (2 * R), cellIndex R h p < ⌊Real.log R ^ B⌋₊ := by
    intro p hp
    obtain ⟨-, h1, h2⟩ := hPmem p hp
    exact cellIndex_lt hh h1 (by rw [hJh]; linarith)
  set T : Finset ℕ := (range ⌊Real.log R ^ B⌋₊).biUnion fun i =>
    roughSemiprimeTargets z₀ Z₁ ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h)
  have hcount : ∀ i,
      ((windowPrimes R (2 * R)).filter (cellIndex R h · = i)).card ≤
        (T.filter (cellIndex R h · = i)).card := by
    intro i
    by_cases hi : i < ⌊Real.log R ^ B⌋₊
    · obtain ⟨hu, huv, hv, hgap⟩ := hcell i hi
      have huZ : ((Z₁ : ℝ) + 1) ^ 2 ≤ (R : ℝ) + i * h := hRZ.trans hu
      have hsub1 : (windowPrimes R (2 * R)).filter (cellIndex R h · = i) ⊆
          windowPrimes ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h) := by
        intro p hp
        obtain ⟨hp, hpi⟩ := mem_filter.mp hp
        obtain ⟨hpp, h1, -⟩ := hPmem p hp
        obtain ⟨h3, h4⟩ := cellIndex_spec hh h1
        rw [hpi] at h3 h4
        exact (mem_windowPrimes (by linarith) (by linarith)).mpr ⟨hpp, h3, h4⟩
      have hsub2 : roughSemiprimeTargets z₀ Z₁ ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h) ⊆
          T.filter (cellIndex R h · = i) := by
        intro n hn
        obtain ⟨-, -, -, -, -, -, -, -, h3, h4⟩ := mem_roughSemiprimeTargets huZ huv hn
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_range.mpr hi, hn⟩, cellIndex_eq hh h3 h4⟩
      have htarget_ge :
          (1 + 1 / 100) * (((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R ≤
            ((roughSemiprimeTargets z₀ Z₁ ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h)).card : ℝ) := by
        rw [card_roughSemiprimeTargets huZ huv]
        push_cast
        have hterm : ∀ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q),
            (99 / 100) * ((((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R) *
              (1 / (q : ℝ)) ≤
              ((windowPrimes (((R : ℝ) + i * h) / q) (((R : ℝ) + (i + 1) * h) / q)).card : ℝ) := by
          intro q hq
          obtain ⟨hqZ, hqp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
          have hlow_q := hlow R hR2 q (by exact_mod_cast hqp.two_le) (by exact_mod_cast hqZ)
            ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h) hu huv hv hgap
          have heq :
              (1 - 1 / 100) * (((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / (q * Real.log R) =
                (99 / 100) * ((((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R) *
                  (1 / (q : ℝ)) := by
            ring
          linarith
        have hsum := sum_le_sum hterm
        rw [← mul_sum] at hsum
        have hw0 : 0 ≤ (((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R := by positivity
        have hbase :
            (1 + 1 / 100) * (((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R ≤
              (99 / 100) * ((((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R) *
                (102 / 99) := by
          nlinarith
        have hmult :
            (99 / 100) * ((((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R) *
              (102 / 99) ≤
              (99 / 100) * ((((R : ℝ) + (i + 1) * h) - ((R : ℝ) + i * h)) / Real.log R) *
                ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q), 1 / (q : ℝ) :=
          mul_le_mul_of_nonneg_left hQ_sum (by positivity)
        exact hbase.trans (hmult.trans hsum)
      have hle_real :
          ((windowPrimes ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h)).card : ℝ) ≤
            ((roughSemiprimeTargets z₀ Z₁ ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h)).card : ℝ) :=
        (hup R hR1 _ _ hu huv hv hgap).trans htarget_ge
      have hle_nat :
          (windowPrimes ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h)).card ≤
            (roughSemiprimeTargets z₀ Z₁ ((R : ℝ) + i * h) ((R : ℝ) + (i + 1) * h)).card := by
        exact_mod_cast hle_real
      exact (card_le_card hsub1).trans (hle_nat.trans (card_le_card hsub2))
    · have hemp : (windowPrimes R (2 * R)).filter (cellIndex R h · = i) = ∅ := by
        refine filter_eq_empty_iff.mpr fun p hp hpi => hi ?_
        rw [← hpi]; exact hPc p hp
      rw [hemp]; exact Nat.zero_le _
  obtain ⟨φ, hinj, hφ⟩ := exists_cellwise_injOn _ _ T hcount
  have hφ_facts : ∀ p ∈ windowPrimes R (2 * R),
      R < φ p ∧ φ p ≤ 2 * R ∧ Squarefree (φ p) ∧ (φ p).primeFactors.card = 2 ∧
        z₀ ≤ (φ p).minFac ∧ |(φ p : ℝ) - p| ≤ 2 * R / Real.log R ^ B ∧
        μ p = -1 ∧ μ (φ p) = 1 := by
    intro p hp
    obtain ⟨hφT, hφc⟩ := hφ p hp
    obtain ⟨i, hi, hn⟩ := mem_biUnion.mp hφT
    have hi' := mem_range.mp hi
    obtain ⟨hu, huv, hv, -⟩ := hcell i hi'
    have huZ : ((Z₁ : ℝ) + 1) ^ 2 ≤ (R : ℝ) + i * h := hRZ.trans hu
    obtain ⟨q, r, hqp, hrp, hqz₀, hqZ₁, hZr, heq, hlt, hle⟩ :=
      mem_roughSemiprimeTargets huZ huv hn
    have hqr : q < r := lt_of_le_of_lt hqZ₁ hZr
    have hci : cellIndex R h (φ p) = i := cellIndex_eq hh hlt hle
    obtain ⟨hpp, h1, -⟩ := hPmem p hp
    obtain ⟨h3, h4⟩ := cellIndex_spec hh h1
    rw [← hφc, hci] at h3 h4
    obtain ⟨hsf, hcard2⟩ := squarefree_card_primeFactors_two_iff.mpr ⟨q, r, hqp, hrp, hqr, heq⟩
    have hmin : z₀ ≤ (φ p).minFac := by
      rw [heq, minFac_mul_of_prime_lt hqp hrp hqr]
      exact hqz₀
    have hdist : |(φ p : ℝ) - p| ≤ 2 * R / Real.log R ^ B := by
      rw [abs_le]
      constructor <;> linarith
    have hμp : μ p = -1 := ArithmeticFunction.moebius_apply_prime hpp
    have hμφ : μ (φ p) = 1 := by
      rw [heq,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          ((Nat.coprime_primes hqp hrp).mpr hqr.ne),
        ArithmeticFunction.moebius_apply_prime hqp,
        ArithmeticFunction.moebius_apply_prime hrp]
      norm_num
    have hφ_gt : (R : ℝ) < (φ p : ℝ) := lt_of_le_of_lt hu hlt
    have hφ_le : (φ p : ℝ) ≤ 2 * (R : ℝ) := hle.trans hv
    exact ⟨by exact_mod_cast hφ_gt, by exact_mod_cast hφ_le, hsf, hcard2, hmin, hdist, hμp, hμφ⟩
  have hdisj : Disjoint (windowPrimes R (2 * R)) ((windowPrimes R (2 * R)).image φ) := by
    rw [disjoint_left]
    intro n hnP hnI
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hnI
    have hnp_pr : (φ p).Prime := (hPmem _ hnP).1
    have hcard1 : (φ p).primeFactors.card = 1 := by
      rw [hnp_pr.primeFactors, card_singleton]
    have hcard2 := (hφ_facts p hp).2.2.2.1
    omega
  have hsub : windowPrimes R (2 * R) ∪ (windowPrimes R (2 * R)).image φ ⊆ Ioc R (2 * R) := by
    intro n hn
    rw [mem_Ioc]
    rcases mem_union.mp hn with hnP | hnI
    · obtain ⟨-, h1, h2⟩ := hPmem n hnP
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hnI
      exact ⟨(hφ_facts p hp).1, (hφ_facts p hp).2.1⟩
  exact ⟨φ, hinj,
    fun p hp => ⟨(hφ_facts p hp).1, (hφ_facts p hp).2.1, (hφ_facts p hp).2.2.1,
      (hφ_facts p hp).2.2.2.1, (hφ_facts p hp).2.2.2.2.1⟩,
    fun p hp => ⟨(hφ_facts p hp).2.2.2.2.2.1, (hφ_facts p hp).2.2.2.2.2.2⟩,
    hdisj, hsub⟩

/-! ## §2. Exact Bilinear Second-Difference Identity and Smooth Goldbach Dipole Annihilation -/

private lemma sum_dipole_moebius_apply (P : Finset ℕ) (φ : ℕ → ℕ) (F : ℕ → ℝ)
    (hinj : Set.InjOn φ ↑P) (hdisj : Disjoint P (P.image φ))
    (hμ : ∀ p ∈ P, μ p = -1 ∧ μ (φ p) = 1) :
    ∑ a ∈ P ∪ P.image φ, ((μ a : ℤ) : ℝ) * F a = ∑ p ∈ P, (F (φ p) - F p) := by
  rw [sum_union hdisj, sum_image hinj, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [(hμ p hp).1, (hμ p hp).2]
  push_cast
  ring

/-- **Exact Möbius-signed Goldbach bilinear second-difference identity:**
on any matched dipole set `P ∪ P.image φ` with `μ(p) = -1` and `μ(φ p) = +1`, the double
Möbius-weighted Goldbach sum of `K(a + b)` equals the double sum over `(p₁, p₂) ∈ P × P` of mixed
second differences `(K(φ p₁ + φ p₂) - K(φ p₁ + p₂)) - (K(p₁ + φ p₂) - K(p₁ + p₂))`. -/
theorem moebius_goldbach_kernel_dipole_eq_second_diff (P : Finset ℕ) (φ : ℕ → ℕ) (K : ℕ → ℝ)
    (hinj : Set.InjOn φ ↑P) (hdisj : Disjoint P (P.image φ))
    (hμ : ∀ p ∈ P, μ p = -1 ∧ μ (φ p) = 1) :
    ∑ a ∈ P ∪ P.image φ, ∑ b ∈ P ∪ P.image φ,
        ((μ a : ℤ) : ℝ) * ((μ b : ℤ) : ℝ) * K (a + b) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P,
        ((K (φ p₁ + φ p₂) - K (φ p₁ + p₂)) - (K (p₁ + φ p₂) - K (p₁ + p₂))) := by
  have houter :
      ∑ a ∈ P ∪ P.image φ, ∑ b ∈ P ∪ P.image φ,
          ((μ a : ℤ) : ℝ) * ((μ b : ℤ) : ℝ) * K (a + b) =
        ∑ a ∈ P ∪ P.image φ,
          ((μ a : ℤ) : ℝ) * (∑ b ∈ P ∪ P.image φ, ((μ b : ℤ) : ℝ) * K (a + b)) := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    ring
  rw [houter, sum_dipole_moebius_apply P φ _ hinj hdisj hμ]
  refine sum_congr rfl fun p₁ _ => ?_
  rw [sum_dipole_moebius_apply P φ (fun b => K (φ p₁ + b)) hinj hdisj hμ,
    sum_dipole_moebius_apply P φ (fun b => K (p₁ + b)) hinj hdisj hμ,
    ← sum_sub_distrib]

private lemma abs_second_diff_le_of_lipschitz_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {L₂ : ℝ} (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ L₂ * |x - y|)
    (x₁ y₁ x₂ y₂ : ℝ) :
    |(f (y₁ + y₂) - f (y₁ + x₂)) - (f (x₁ + y₂) - f (x₁ + x₂))| ≤
      L₂ * |y₁ - x₁| * |y₂ - x₂| := by
  set g : ℝ → ℝ := fun t => f (t + y₂) - f (t + x₂)
  set g' : ℝ → ℝ := fun t => deriv f (t + y₂) - deriv f (t + x₂)
  have hg_der : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f (s + y₂)) (deriv f (t + y₂)) t := by
      simpa using (hf (t + y₂)).hasDerivAt.comp t ((hasDerivAt_id t).add_const y₂)
    have h2 : HasDerivAt (fun s => f (s + x₂)) (deriv f (t + x₂)) t := by
      simpa using (hf (t + x₂)).hasDerivAt.comp t ((hasDerivAt_id t).add_const x₂)
    exact h1.sub h2
  have hg'_le : ∀ t : ℝ, ‖g' t‖ ≤ L₂ * |y₂ - x₂| := by
    intro t
    rw [Real.norm_eq_abs]
    calc
      |deriv f (t + y₂) - deriv f (t + x₂)| ≤ L₂ * |(t + y₂) - (t + x₂)| := hLip _ _
      _ = L₂ * |y₂ - x₂| := by ring_nf
  have hseg : ∀ a b : ℝ, a ≤ b → |g b - g a| ≤ (L₂ * |y₂ - x₂|) * (b - a) := by
    intro a b hab
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := g) (f' := g') (a := a) (b := b) (C := L₂ * |y₂ - x₂|)
      (fun t _ => (hg_der t).hasDerivWithinAt)
      (fun t _ => hg'_le t)
      b (Set.right_mem_Icc.mpr hab)
    simpa [Real.norm_eq_abs] using hmv
  change |g y₁ - g x₁| ≤ L₂ * |y₁ - x₁| * |y₂ - x₂|
  rcases le_total x₁ y₁ with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    calc
      |g y₁ - g x₁| ≤ (L₂ * |y₂ - x₂|) * (y₁ - x₁) := hseg x₁ y₁ hxy
      _ = L₂ * (y₁ - x₁) * |y₂ - x₂| := by ring
  · rw [abs_sub_comm (g y₁) (g x₁), abs_sub_comm y₁ x₁, abs_of_nonneg (sub_nonneg.mpr hyx)]
    calc
      |g x₁ - g y₁| ≤ (L₂ * |y₂ - x₂|) * (x₁ - y₁) := hseg y₁ x₁ hyx
      _ = L₂ * (x₁ - y₁) * |y₂ - x₂| := by ring

/-- **Fourth-power `O(L₂ Δ² |P|²)` smooth Goldbach dipole annihilation:**
for any differentiable `f : ℝ → ℝ` with `L₂`-Lipschitz derivative and any dipole matching `φ` on
`P` with displacement `|φ p - p| ≤ Δ`, the Möbius-signed Goldbach bilinear form over
`P ∪ P.image φ` is bounded in magnitude by `L₂ Δ² |P|²`. -/
theorem abs_moebius_goldbach_smooth_dipole_le (P : Finset ℕ) (φ : ℕ → ℕ)
    (hinj : Set.InjOn φ ↑P) (hdisj : Disjoint P (P.image φ))
    (hμ : ∀ p ∈ P, μ p = -1 ∧ μ (φ p) = 1)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ p ∈ P, |(φ p : ℝ) - p| ≤ Δ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {L₂ : ℝ} (hL₂0 : 0 ≤ L₂)
    (hLip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ L₂ * |x - y|) :
    |∑ a ∈ P ∪ P.image φ, ∑ b ∈ P ∪ P.image φ,
        ((μ a : ℤ) : ℝ) * ((μ b : ℤ) : ℝ) * f ((a + b : ℕ) : ℝ)| ≤
      L₂ * Δ ^ 2 * (P.card : ℝ) ^ 2 := by
  rw [moebius_goldbach_kernel_dipole_eq_second_diff P φ (fun n => f (n : ℝ)) hinj hdisj hμ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have houter : ∀ p₁ ∈ P,
      |∑ p₂ ∈ P, ((f ((φ p₁ + φ p₂ : ℕ) : ℝ) - f ((φ p₁ + p₂ : ℕ) : ℝ)) -
          (f ((p₁ + φ p₂ : ℕ) : ℝ) - f ((p₁ + p₂ : ℕ) : ℝ)))| ≤
        (P.card : ℝ) * (L₂ * Δ ^ 2) := by
    intro p₁ hp₁
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ p₂ ∈ P,
        |(f ((φ p₁ + φ p₂ : ℕ) : ℝ) - f ((φ p₁ + p₂ : ℕ) : ℝ)) -
            (f ((p₁ + φ p₂ : ℕ) : ℝ) - f ((p₁ + p₂ : ℕ) : ℝ))| ≤ L₂ * Δ ^ 2 := by
      intro p₂ hp₂
      push_cast
      have hsd := abs_second_diff_le_of_lipschitz_deriv hf hLip (p₁ : ℝ) (φ p₁ : ℝ) (p₂ : ℝ) (φ p₂ : ℝ)
      have hd1 := hΔ p₁ hp₁
      have hd2 := hΔ p₂ hp₂
      calc
        |(f ((φ p₁ : ℝ) + (φ p₂ : ℝ)) - f ((φ p₁ : ℝ) + (p₂ : ℝ))) -
            (f ((p₁ : ℝ) + (φ p₂ : ℝ)) - f ((p₁ : ℝ) + (p₂ : ℝ)))|
            ≤ L₂ * |(φ p₁ : ℝ) - p₁| * |(φ p₂ : ℝ) - p₂| := hsd
        _ ≤ L₂ * Δ * Δ := by
              have hstep1 : L₂ * |(φ p₁ : ℝ) - p₁| ≤ L₂ * Δ :=
                mul_le_mul_of_nonneg_left hd1 hL₂0
              exact mul_le_mul hstep1 hd2 (abs_nonneg _) (by positivity)
        _ = L₂ * Δ ^ 2 := by ring
    calc
      ∑ p₂ ∈ P, |(f ((φ p₁ + φ p₂ : ℕ) : ℝ) - f ((φ p₁ + p₂ : ℕ) : ℝ)) -
          (f ((p₁ + φ p₂ : ℕ) : ℝ) - f ((p₁ + p₂ : ℕ) : ℝ))|
          ≤ ∑ _p₂ ∈ P, (L₂ * Δ ^ 2) := sum_le_sum hinner
      _ = (P.card : ℝ) * (L₂ * Δ ^ 2) := by simp
  calc
    ∑ p₁ ∈ P, |∑ p₂ ∈ P, ((f ((φ p₁ + φ p₂ : ℕ) : ℝ) - f ((φ p₁ + p₂ : ℕ) : ℝ)) -
        (f ((p₁ + φ p₂ : ℕ) : ℝ) - f ((p₁ + p₂ : ℕ) : ℝ)))|
        ≤ ∑ _p₁ ∈ P, (P.card : ℝ) * (L₂ * Δ ^ 2) := sum_le_sum houter
    _ = L₂ * Δ ^ 2 * (P.card : ℝ) ^ 2 := by simp; ring

/-! ## §3. Cubic-Rough Semiprime Ceiling, Short-Window `-μ` Surplus, and Dipole Impossibility -/

/-- Cubic-rough integers `n ∈ (u, v]` satisfying `2 R < (minFac n)^3`. -/
def cubicRoughWindow (R u v : ℝ) : Finset ℕ :=
  (Ioc ⌊u⌋₊ ⌊v⌋₊).filter fun n => 2 * R < (n.minFac : ℝ) ^ 3

/-- Cubic-rough squarefree semiprimes `n ∈ (u, v]` satisfying `2 R < (minFac n)^3`. -/
def cubicRoughSemiprimesIn (R u v : ℝ) : Finset ℕ :=
  (semiprimesIn u v).filter fun n => 2 * R < (n.minFac : ℝ) ^ 3

private def bandPrimes (a b : ℕ) : Finset ℕ :=
  (Nat.primesLE b).filter fun p => a < p

private lemma cubicRoughSemiprimesIn_subset {R u v : ℝ}
    (hR1 : 1 ≤ R) (hRu : R ≤ u) (hv : v ≤ 2 * R) :
    cubicRoughSemiprimesIn R u v ⊆
      (bandPrimes ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ∪
        bandPrimes ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊).biUnion
        fun p => (windowPrimes (u / p) (v / p)).image (p * ·) := by
  intro n hn
  obtain ⟨hn_semi, hcub⟩ := mem_filter.mp hn
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by
    have : 0 ≤ 2 * R := by linarith
    -- Wait: if u ≤ v we know 0 ≤ v; if v < u then semiprimesIn u v is empty!
    by_contra hvn
    push Not at hvn
    have hfl : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    unfold semiprimesIn at hn_semi
    rw [hfl] at hn_semi
    simp at hn_semi
  obtain ⟨hun, hnv, p, r, hp, hr, hpr, rfl⟩ := (mem_semiprimesIn hu0 hv0).mp hn_semi
  rw [minFac_mul_of_prime_lt hp hr hpr] at hcub
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpr' : (p : ℝ) < r := by exact_mod_cast hpr
  push_cast at hun hnv
  have hpp : (p : ℝ) ^ 2 ≤ 2 * R := by nlinarith
  have hpsq : (p : ℝ) ≤ (2 * R) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hp0.le (by linarith)).mpr hpp
  have hp_le_N2 : p ≤ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊ := Nat.le_floor hpsq
  have hN1_lt_p : ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ < p := by
    by_contra hle
    push Not at hle
    have hp_le : (p : ℝ) ≤ (2 * R) ^ ((1 : ℝ) / 3) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have hcube : (p : ℝ) ^ 3 ≤ ((2 * R) ^ ((1 : ℝ) / 3)) ^ 3 := by gcongr
    have hrpow3 : ((2 * R) ^ ((1 : ℝ) / 3)) ^ 3 = 2 * R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    linarith
  rw [mem_biUnion]
  refine ⟨p, ?_, mem_image.mpr ⟨r, ?_, rfl⟩⟩
  · rw [mem_union]
    by_cases hmid : p ≤ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hmid, hp⟩, hN1_lt_p⟩)
    · exact Or.inr (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_N2, hp⟩, by omega⟩)
  · rw [mem_windowPrimes (by positivity) (by positivity)]
    refine ⟨hr, ?_, ?_⟩
    · rw [div_lt_iff₀ hp0]; linarith
    · rw [le_div_iff₀ hp0]; linarith

private lemma sum_bandPrimes_log_div_le {R α β : ℝ}
    (hR4 : 4 ≤ R) (hα : 1 / 3 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    ∑ p ∈ bandPrimes ⌊(2 * R) ^ α⌋₊ ⌊(2 * R) ^ β⌋₊, Real.log p / (p : ℝ) ≤
      (β - α) * Real.log R + (2 * Real.log 2 + 2 * mertensFirstConst) := by
  have h2R : (8 : ℝ) ≤ 2 * R := by linarith
  have hpow_ge2 : (2 : ℝ) ≤ (2 * R) ^ α := by
    have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h23 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h23, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc
      (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := h8
      _ ≤ (2 * R) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) h2R (by norm_num)
      _ ≤ (2 * R) ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα
  set Na : ℕ := ⌊(2 * R) ^ α⌋₊
  set Nb : ℕ := ⌊(2 * R) ^ β⌋₊
  have hNa1 : 1 ≤ Na := Nat.le_floor (by linarith)
  have hNaNb : Na ≤ Nb :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hαβ)
  have hNb1 : 1 ≤ Nb := hNa1.trans hNaNb
  have hcompl : (Nat.primesLE Nb).filter (fun p => ¬ Na < p) = Nat.primesLE Na := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    constructor
    · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨hle, hp⟩
    · rintro ⟨hle, hp⟩; exact ⟨⟨hle.trans hNaNb, hp⟩, hle⟩
  have hsplit :
      ∑ p ∈ bandPrimes Na Nb, Real.log p / (p : ℝ) + mertensA Na = mertensA Nb := by
    unfold bandPrimes mertensA
    have hs := sum_filter_add_sum_filter_not (Nat.primesLE Nb) (fun p => Na < p)
      (fun p => Real.log p / (p : ℝ))
    rwa [hcompl] at hs
  have hup_b : mertensA Nb ≤ β * Real.log (2 * R) + mertensFirstConst := by
    have h1 := (abs_le.mp (abs_mertensA_sub_log_le hNb1)).2
    have hNb_le : (Nb : ℝ) ≤ (2 * R) ^ β := Nat.floor_le (by positivity)
    have hNb_pos : (0 : ℝ) < (Nb : ℝ) := by exact_mod_cast (show 0 < Nb by omega)
    have hlog_le : Real.log (Nb : ℝ) ≤ β * Real.log (2 * R) := by
      calc
        Real.log (Nb : ℝ) ≤ Real.log ((2 * R) ^ β) := Real.log_le_log hNb_pos hNb_le
        _ = β * Real.log (2 * R) := Real.log_rpow (by linarith) β
    linarith
  have hlow_a : α * Real.log (2 * R) - Real.log 2 - mertensFirstConst ≤ mertensA Na := by
    have h1 := (abs_le.mp (abs_mertensA_sub_log_le hNa1)).1
    have hNa_ge : (2 * R) ^ α / 2 ≤ (Na : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((2 * R) ^ α)
      have hNa1' : (1 : ℝ) ≤ (Na : ℝ) := by exact_mod_cast hNa1
      linarith
    have hlog_ge : α * Real.log (2 * R) - Real.log 2 ≤ Real.log (Na : ℝ) := by
      have hl := Real.log_le_log (by positivity) hNa_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)] at hl
      linarith
    linarith
  have hlog2R : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβα_le1 : β - α ≤ 1 := by linarith
  nlinarith

private lemma sum_bandPrimes_windowPrimes_le {C T : ℝ} {A : ℕ}
    (hC : 0 < C) (hT : 3 ≤ T)
    (hθ : ∀ t : ℝ, T ≤ t → |Chebyshev.theta t - t| ≤ C * t / Real.log t ^ A)
    {R u v α β : ℝ} (hR4 : 4 ≤ R) (hRT : 2 * T ^ 2 ≤ R) (hL1 : 1 ≤ Real.log R)
    (hL2 : 1000 * Real.log 2 ≤ Real.log R)
    (hRu : R ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * R)
    (hRA : R / Real.log R ^ A ≤ (v - u) / Real.log R)
    (hα : 1 / 3 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    ∑ p ∈ bandPrimes ⌊(2 * R) ^ α⌋₊ ⌊(2 * R) ^ β⌋₊,
        ((windowPrimes (u / p) (v / p)).card : ℝ) ≤
      ((v - u) / Real.log R) *
        ((1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R) *
          ((β - α) / α + (2 * Real.log 2 + 2 * mertensFirstConst) / (α * Real.log R))) := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < Real.log R := by linarith
  have hα0 : 0 < α := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le hR0 hRu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hvu : 0 ≤ v - u := by linarith
  have hden0 : 0 < 1 - β - 1 / 1000 := by linarith
  have hterm : ∀ p ∈ bandPrimes ⌊(2 * R) ^ α⌋₊ ⌊(2 * R) ^ β⌋₊,
      ((windowPrimes (u / p) (v / p)).card : ℝ) ≤
        ((v - u) / (Real.log R ^ 2 * α) *
          (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) *
          (Real.log p / (p : ℝ)) := by
    intro p hp
    obtain ⟨hp_pLE, hNa_lt⟩ := mem_filter.mp hp
    obtain ⟨hp_le_Nb, hpp⟩ := Nat.mem_primesLE.mp hp_pLE
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp_gt : (2 * R) ^ α < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hNa_lt
    have hp_le : (p : ℝ) ≤ (2 * R) ^ β :=
      (Nat.cast_le.mpr hp_le_Nb).trans (Nat.floor_le (by positivity))
    have hlogp_ge : α * Real.log R ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((2 * R) ^ α) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hp_gt.le
      rw [Real.log_rpow (by linarith)] at h1
      have h2 : Real.log R ≤ Real.log (2 * R) := Real.log_le_log hR0 (by linarith)
      nlinarith
    have hinv_p : 1 / (p : ℝ) ≤ (1 / (α * Real.log R)) * (Real.log p / (p : ℝ)) := by
      have hαL : 0 < α * Real.log R := by positivity
      have hratio : 1 ≤ Real.log (p : ℝ) / (α * Real.log R) := ( one_le_div hαL ).mpr hlogp_ge
      calc
        1 / (p : ℝ) ≤ (Real.log (p : ℝ) / (α * Real.log R)) * (1 / (p : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hratio
        _ = (1 / (α * Real.log R)) * (Real.log p / (p : ℝ)) := by ring
    have hpsq : (p : ℝ) ^ 2 ≤ 2 * R := by
      have hp_half : (p : ℝ) ≤ (2 * R) ^ ((1 : ℝ) / 2) :=
        hp_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ)
      rw [← Real.sqrt_eq_rpow] at hp_half
      have hsq : (p : ℝ) ^ 2 ≤ Real.sqrt (2 * R) ^ 2 := by gcongr
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have hpT : (p : ℝ) * T ≤ R := by
      have h1 : ((p : ℝ) * T) ^ 2 ≤ R ^ 2 := by
        calc
          ((p : ℝ) * T) ^ 2 = (p : ℝ) ^ 2 * T ^ 2 := by ring
          _ ≤ 2 * R * T ^ 2 := by gcongr
          _ ≤ R * R := by nlinarith
          _ = R ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) hR0.le two_ne_zero).mp h1
    have haT : T ≤ u / p := by
      rw [le_div_iff₀ hp0]
      linarith
    have hab : u / p ≤ v / p := by gcongr
    have hinc := abs_theta_increment_le hC.le hT hθ haT hab
    have hlogp_up : Real.log (p : ℝ) ≤ β * (Real.log R + Real.log 2) := by
      have h1 : Real.log (p : ℝ) ≤ Real.log ((2 * R) ^ β) := Real.log_le_log hp0 hp_le
      rw [Real.log_rpow (by linarith), Real.log_mul (by norm_num) hR0.ne', add_comm] at h1
      exact h1
    have hloga : (1 - β - 1 / 1000) * Real.log R ≤ Real.log (u / p) := by
      rw [Real.log_div (by linarith) hp0.ne']
      have hlogu : Real.log R ≤ Real.log u := Real.log_le_log hR0 hRu
      have hβ0 : 0 ≤ β := by linarith
      nlinarith
    have hL3 : Real.log R / 3 ≤ Real.log (u / p) := by
      have hcoef : (1 : ℝ) / 3 ≤ 1 - β - 1 / 1000 := by linarith
      nlinarith
    have hla : 0 < Real.log (u / p) := by linarith
    have hθ' : Chebyshev.theta (v / p) - Chebyshev.theta (u / p) ≤
        (v - u) / p + 2 * C * (v / p) / Real.log (u / p) ^ A := by
      have hup_inc := (abs_le.mp hinc).2
      have e : v / p - u / p = (v - u) / p := by ring
      linarith
    have hcard := card_windowPrimes_mul_log_le (show 1 ≤ u / p by linarith) hab
    have hc : ((windowPrimes (u / p) (v / p)).card : ℝ) ≤
        (v - u) / p / Real.log (u / p) + 2 * C * (v / p) / Real.log (u / p) ^ (A + 1) := by
      rw [pow_succ, ← div_div, ← add_div, le_div_iff₀ hla]
      linarith
    have hc1 : (v - u) / p / Real.log (u / p) ≤
        (v - u) / ((1 - β - 1 / 1000) * Real.log R) * (1 / (p : ℝ)) := by
      have hstep : (v - u) / p / Real.log (u / p) ≤
          (v - u) / p / ((1 - β - 1 / 1000) * Real.log R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hloga
      calc
        (v - u) / p / Real.log (u / p) ≤ (v - u) / p / ((1 - β - 1 / 1000) * Real.log R) := hstep
        _ = (v - u) / ((1 - β - 1 / 1000) * Real.log R) * (1 / (p : ℝ)) := by ring
    have hc2 : 2 * C * (v / p) / Real.log (u / p) ^ (A + 1) ≤
        (4 * C * 3 ^ (A + 1) * ((v - u) / Real.log R) / Real.log R) * (1 / (p : ℝ)) := by
      have hpow : (Real.log R / 3) ^ (A + 1) ≤ Real.log (u / p) ^ (A + 1) := by gcongr
      calc
        2 * C * (v / p) / Real.log (u / p) ^ (A + 1)
            ≤ 2 * C * (v / p) / (Real.log R / 3) ^ (A + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ ≤ 2 * C * (2 * R / p) / (Real.log R / 3) ^ (A + 1) := by gcongr
        _ = (4 * C * 3 ^ (A + 1) * (R / Real.log R ^ A) / Real.log R) * (1 / (p : ℝ)) := by
              rw [div_pow, pow_succ (Real.log R)]; field_simp; ring
        _ ≤ (4 * C * 3 ^ (A + 1) * ((v - u) / Real.log R) / Real.log R) * (1 / (p : ℝ)) := by
              gcongr
    have hcomb : ((windowPrimes (u / p) (v / p)).card : ℝ) ≤
        ((v - u) / Real.log R * (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) *
          (1 / (p : ℝ)) := by
      have heq :
          (v - u) / ((1 - β - 1 / 1000) * Real.log R) * (1 / (p : ℝ)) +
              (4 * C * 3 ^ (A + 1) * ((v - u) / Real.log R) / Real.log R) * (1 / (p : ℝ)) =
            ((v - u) / Real.log R *
              (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) * (1 / (p : ℝ)) := by
        field_simp; ring
      linarith
    have hcoef_nn :
        0 ≤ (v - u) / Real.log R *
          (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R) := by positivity
    calc
      ((windowPrimes (u / p) (v / p)).card : ℝ)
          ≤ ((v - u) / Real.log R *
              (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) *
              ((1 / (α * Real.log R)) * (Real.log p / (p : ℝ))) :=
            hcomb.trans (mul_le_mul_of_nonneg_left hinv_p hcoef_nn)
      _ = ((v - u) / (Real.log R ^ 2 * α) *
            (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) *
            (Real.log p / (p : ℝ)) := by
            field_simp; ring
  calc
    ∑ p ∈ bandPrimes ⌊(2 * R) ^ α⌋₊ ⌊(2 * R) ^ β⌋₊,
        ((windowPrimes (u / p) (v / p)).card : ℝ)
        ≤ ((v - u) / (Real.log R ^ 2 * α) *
            (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) *
            ∑ p ∈ bandPrimes ⌊(2 * R) ^ α⌋₊ ⌊(2 * R) ^ β⌋₊, Real.log p / (p : ℝ) := by
          rw [mul_sum]
          exact sum_le_sum hterm
    _ ≤ ((v - u) / (Real.log R ^ 2 * α) *
          (1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R)) *
          ((β - α) * Real.log R + (2 * Real.log 2 + 2 * mertensFirstConst)) := by
          gcongr
          exact sum_bandPrimes_log_div_le hR4 hα hαβ hβ
    _ = ((v - u) / Real.log R) *
          ((1 / (1 - β - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R) *
            ((β - α) / α + (2 * Real.log 2 + 2 * mertensFirstConst) / (α * Real.log R))) := by
          field_simp; ring

private lemma exists_card_windowPrimes_ge_thirteen_fourteenths (B : ℝ) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R →
      R / Real.log R ^ B ≤ v - u →
      (13 / 14) * (v - u) / Real.log R ≤ ((windowPrimes u v).card : ℝ) := by
  set A : ℕ := ⌈B⌉₊ + 1 with hA
  have hAB : B + 1 ≤ A := by
    have hceil := Nat.le_ceil B
    rw [hA]; push_cast; linarith
  obtain ⟨C, hC, T, hT, hθ⟩ := exists_abs_theta_sub_le A
  have hev : ∀ᶠ R : ℝ in atTop,
      T ≤ R ∧ 1 ≤ Real.log R ∧ 28 * Real.log 2 ≤ Real.log R ∧ 4 * C * 28 ≤ Real.log R :=
    (eventually_ge_atTop T).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and
        (Real.tendsto_log_atTop.eventually_ge_atTop _)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨max X 3, le_max_right _ _, fun R hR u v hRu huv hv hgap => ?_⟩
  obtain ⟨hTR, hL1, hL2, hLC⟩ := hX R ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right X 3).trans hR)
  have hL0 : 0 < Real.log R := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le hR0 hRu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hlogu : Real.log R ≤ Real.log u := Real.log_le_log hR0 hRu
  have hinc := abs_theta_increment_le hC.le hT hθ (hTR.trans hRu) huv
  have hLA : Real.log R ^ A ≤ Real.log u ^ A := by gcongr
  have herr : 2 * C * v / Real.log u ^ A ≤ (1 / 28) * (v - u) := by
    have h1 : 2 * C * v / Real.log u ^ A ≤ 4 * C * (R / Real.log R ^ A) := by
      calc
        2 * C * v / Real.log u ^ A ≤ 2 * C * v / Real.log R ^ A :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hLA
        _ ≤ 2 * C * (2 * R) / Real.log R ^ A := by gcongr
        _ = 4 * C * (R / Real.log R ^ A) := by ring
    have h2 : R / Real.log R ^ A ≤ R / Real.log R ^ B / Real.log R :=
      rpow_logPow_le hR0.le hL1 hAB
    have h3 : 4 * C * (R / Real.log R ^ B / Real.log R) ≤ (1 / 28) * (R / Real.log R ^ B) := by
      have hqB : 0 ≤ R / Real.log R ^ B := by positivity
      rw [mul_div_assoc', div_le_iff₀ hL0]
      nlinarith
    have h4 : (1 / 28) * (R / Real.log R ^ B) ≤ (1 / 28) * (v - u) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C by positivity)]
  have hθge : (27 / 28) * (v - u) ≤ Chebyshev.theta v - Chebyshev.theta u := by
    have hlow := (abs_le.mp hinc).1
    linarith
  have hcard := theta_sub_le_card_mul_log (by linarith) huv
  have hlogv : Real.log v ≤ (29 / 28) * Real.log R := by
    have h1 : Real.log v ≤ Real.log (2 * R) := Real.log_le_log (by linarith) hv
    rw [Real.log_mul (by norm_num) hR0.ne'] at h1
    linarith
  have hc0 : (0 : ℝ) ≤ (windowPrimes u v).card := Nat.cast_nonneg _
  have hmain : (27 / 28) * (v - u) ≤ ((windowPrimes u v).card : ℝ) * ((29 / 28) * Real.log R) :=
    hθge.trans (hcard.trans (mul_le_mul_of_nonneg_left hlogv hc0))
  rw [div_le_iff₀ hL0]
  have hvu : 0 ≤ v - u := by linarith
  nlinarith

/-- **Two-band Mertens-first cubic-rough semiprime ceiling and short-window prime surplus:**
for every `B : ℝ`, for all sufficiently large `R` and every subwindow `(u, v] ⊆ [R, 2 R]` of width
`v - u ≥ R / (log R)^B`, cubic-rough squarefree semiprimes number at most `(6 / 7)(v - u) / log R`
and fall strictly below `windowPrimes u v` by at least `(1 / 14)(v - u) / log R`. -/
theorem exists_card_cubicRoughSemiprimesIn_le (B : ℝ) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R →
      R / Real.log R ^ B ≤ v - u →
      ((cubicRoughSemiprimesIn R u v).card : ℝ) ≤ (6 / 7) * (v - u) / Real.log R ∧
        ((cubicRoughSemiprimesIn R u v).card : ℝ) + (1 / 14) * (v - u) / Real.log R ≤
          ((windowPrimes u v).card : ℝ) := by
  set A : ℕ := ⌈B⌉₊ + 1 with hA
  have hAB : B + 1 ≤ A := by
    have hceil := Nat.le_ceil B
    rw [hA]; push_cast; linarith
  obtain ⟨C, hC, T, hT, hθ⟩ := exists_abs_theta_sub_le A
  obtain ⟨R_p, hRp3, hp_low⟩ := exists_card_windowPrimes_ge_thirteen_fourteenths B
  set K₀ : ℝ := 2 * Real.log 2 + 2 * mertensFirstConst
  have hev : ∀ᶠ R : ℝ in atTop,
      R_p ≤ R ∧ 4 ≤ R ∧ 2 * T ^ 2 ≤ R ∧ 1 ≤ Real.log R ∧
        1000 * Real.log 2 ≤ Real.log R ∧
        1000 * (4 * C * 3 ^ (A + 1)) ≤ Real.log R ∧
        3000 * K₀ ≤ Real.log R :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
        ((Real.tendsto_log_atTop.eventually_ge_atTop _).and
          ((Real.tendsto_log_atTop.eventually_ge_atTop _).and
            (Real.tendsto_log_atTop.eventually_ge_atTop _))))))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨max X 3, le_max_right _ _, fun R hR u v hRu huv hv hgap => ?_⟩
  obtain ⟨hRRp, hR4, hRT, hL1, hL2, hLC, hLK⟩ := hX R ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < Real.log R := by linarith
  have hvu : 0 ≤ v - u := by linarith
  have hRA : R / Real.log R ^ A ≤ (v - u) / Real.log R :=
    (rpow_logPow_le hR0.le hL1 hAB).trans (by gcongr)
  have hsub := cubicRoughSemiprimesIn_subset (by linarith) hRu hv
  have hcard_union :
      (cubicRoughSemiprimesIn R u v).card ≤
        ∑ p ∈ bandPrimes ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊,
          (windowPrimes (u / p) (v / p)).card +
        ∑ p ∈ bandPrimes ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊,
          (windowPrimes (u / p) (v / p)).card := by
    calc
      (cubicRoughSemiprimesIn R u v).card
          ≤ ((bandPrimes ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ∪
              bandPrimes ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊).biUnion
              fun p => (windowPrimes (u / p) (v / p)).image (p * ·)).card := card_le_card hsub
      _ ≤ ∑ p ∈ (bandPrimes ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ∪
            bandPrimes ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊),
            (windowPrimes (u / p) (v / p)).card :=
          card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
      _ ≤ _ := sum_union_le
  have hb1 := sum_bandPrimes_windowPrimes_le hC hT hθ hR4 hRT hL1 hL2 hRu huv hv hRA
    (α := 1 / 3) (β := 5 / 12) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := sum_bandPrimes_windowPrimes_le hC hT hθ hR4 hRT hL1 hL2 hRu huv hv hRA
    (α := 5 / 12) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have herrC : 4 * C * 3 ^ (A + 1) / Real.log R ≤ 1 / 1000 := by
    rw [div_le_iff₀ hL0]; linarith
  have herrK1 : K₀ / ((1 / 3 : ℝ) * Real.log R) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have herrK2 : K₀ / ((5 / 12 : ℝ) * Real.log R) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    have hK0_nn : 0 ≤ K₀ := by
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h2 := mertensFirstConst_nonneg
      linarith
    linarith
  have hw0 : 0 ≤ (v - u) / Real.log R := by positivity
  have hprod1 :
      (1 / (1 - (5 / 12 : ℝ) - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R) *
        (((5 / 12 : ℝ) - 1 / 3) / (1 / 3) + K₀ / ((1 / 3 : ℝ) * Real.log R)) ≤
        (43 / 25 : ℝ) * (251 / 1000) := by
    have hf1 : 1 / (1 - (5 / 12 : ℝ) - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R ≤ 43 / 25 := by
      linarith
    have hf2 : ((5 / 12 : ℝ) - 1 / 3) / (1 / 3) + K₀ / ((1 / 3 : ℝ) * Real.log R) ≤ 251 / 1000 := by
      linarith
    have hf1_nn : 0 ≤ 1 / (1 - (5 / 12 : ℝ) - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R := by
      positivity
    exact mul_le_mul hf1 hf2 (by
      have hK0_nn : 0 ≤ K₀ := by
        have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h2 := mertensFirstConst_nonneg
        linarith
      positivity) (by norm_num)
  have hprod2 :
      (1 / (1 - (1 / 2 : ℝ) - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R) *
        (((1 / 2 : ℝ) - 5 / 12) / (5 / 12) + K₀ / ((5 / 12 : ℝ) * Real.log R)) ≤
        (201 / 100 : ℝ) * (201 / 1000) := by
    have hf1 : 1 / (1 - (1 / 2 : ℝ) - 1 / 1000) + 4 * C * 3 ^ (A + 1) / Real.log R ≤ 201 / 100 := by
      linarith
    have hf2 : ((1 / 2 : ℝ) - 5 / 12) / (5 / 12) + K₀ / ((5 / 12 : ℝ) * Real.log R) ≤ 201 / 1000 := by
      linarith
    exact mul_le_mul hf1 hf2 (by
      have hK0_nn : 0 ≤ K₀ := by
        have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h2 := mertensFirstConst_nonneg
        linarith
      positivity) (by norm_num)
  have hsemi_le : ((cubicRoughSemiprimesIn R u v).card : ℝ) ≤ (6 / 7) * (v - u) / Real.log R := by
    have hcast :
        ((cubicRoughSemiprimesIn R u v).card : ℝ) ≤
          ∑ p ∈ bandPrimes ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊,
            ((windowPrimes (u / p) (v / p)).card : ℝ) +
          ∑ p ∈ bandPrimes ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊,
            ((windowPrimes (u / p) (v / p)).card : ℝ) := by
      exact_mod_cast hcard_union
    have hb1' :
        ∑ p ∈ bandPrimes ⌊(2 * R) ^ ((1 : ℝ) / 3)⌋₊ ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊,
          ((windowPrimes (u / p) (v / p)).card : ℝ) ≤
          ((v - u) / Real.log R) * ((43 / 25 : ℝ) * (251 / 1000)) :=
      hb1.trans (mul_le_mul_of_nonneg_left hprod1 hw0)
    have hb2' :
        ∑ p ∈ bandPrimes ⌊(2 * R) ^ ((5 : ℝ) / 12)⌋₊ ⌊(2 * R) ^ ((1 : ℝ) / 2)⌋₊,
          ((windowPrimes (u / p) (v / p)).card : ℝ) ≤
          ((v - u) / Real.log R) * ((201 / 100 : ℝ) * (201 / 1000)) :=
      hb2.trans (mul_le_mul_of_nonneg_left hprod2 hw0)
    have hnum : (43 / 25 : ℝ) * (251 / 1000) + (201 / 100 : ℝ) * (201 / 1000) ≤ 6 / 7 := by
      norm_num
    have htot :
        ((v - u) / Real.log R) * ((43 / 25 : ℝ) * (251 / 1000)) +
          ((v - u) / Real.log R) * ((201 / 100 : ℝ) * (201 / 1000)) ≤
          (6 / 7) * (v - u) / Real.log R := by
      have hrw : (6 / 7) * (v - u) / Real.log R = ((v - u) / Real.log R) * (6 / 7) := by ring
      rw [hrw, ← mul_add]
      exact mul_le_mul_of_nonneg_left hnum hw0
    linarith
  have hp_ge := hp_low R hRRp u v hRu huv hv hgap
  refine ⟨hsemi_le, ?_⟩
  have h13 : (6 / 7) * (v - u) / Real.log R + (1 / 14) * (v - u) / Real.log R =
      (13 / 14) * (v - u) / Real.log R := by ring
  linarith

/-- **Exact Möbius classification on `cubicRoughWindow R u v` (`R ≥ 4`):**
every prime in `windowPrimes u v` lies in `cubicRoughWindow R u v` with `μ(p) = -1`, while every
nonprime `n ∈ cubicRoughWindow R u v` with `μ(n) ≠ 0` lies in `cubicRoughSemiprimesIn R u v` with
`μ(n) = +1`. -/
theorem cubicRoughWindow_moebius_classification {R u v : ℝ}
    (hR4 : 4 ≤ R) (hRu : R ≤ u) (hv : v ≤ 2 * R) :
    windowPrimes u v ⊆ cubicRoughWindow R u v ∧
      ∀ n ∈ cubicRoughWindow R u v, ¬ n.Prime → μ n ≠ 0 →
        n ∈ cubicRoughSemiprimesIn R u v ∧ μ n = 1 := by
  have hu0 : 0 ≤ u := by linarith
  refine ⟨?_, ?_⟩
  · intro p hp
    unfold windowPrimes at hp
    obtain ⟨hp_ioc, hpp⟩ := mem_filter.mp hp
    unfold cubicRoughWindow
    refine mem_filter.mpr ⟨hp_ioc, ?_⟩
    rw [hpp.minFac_eq]
    have hp_gt : u < (p : ℝ) := (Nat.floor_lt hu0).mp (mem_Ioc.mp hp_ioc).1
    have hp4 : (4 : ℝ) < (p : ℝ) := by linarith
    nlinarith
  · intro n hn hnp hμne
    obtain ⟨hn_ioc, hcub⟩ := mem_filter.mp hn
    have hv0 : 0 ≤ v := by
      by_contra hvn
      push Not at hvn
      have hfl : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hfl] at hn_ioc
      simp at hn_ioc
    have hn_gt_u : u < (n : ℝ) := (Nat.floor_lt hu0).mp (mem_Ioc.mp hn_ioc).1
    have hn_le_v : (n : ℝ) ≤ v :=
      (Nat.cast_le.mpr (mem_Ioc.mp hn_ioc).2).trans (Nat.floor_le hv0)
    have hn2 : 2 ≤ n := by
      have : (4 : ℝ) < (n : ℝ) := by linarith
      have : 4 < n := by exact_mod_cast this
      omega
    have hsf : Squarefree n := by
      by_contra hnsf
      exact hμne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf)
    have hlt3 : n.primeFactors.card < 3 := by
      by_contra hge3
      have h3 : 3 ≤ n.primeFactors.card := by omega
      have hmin_pos : 0 < (n.minFac : ℝ) := by
        exact_mod_cast (Nat.minFac_pos n)
      have hmin_ge1 : (1 : ℝ) ≤ (n.minFac : ℝ) := by
        have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
        exact_mod_cast hpr.one_lt.le
      have hpow_nat : n.minFac ^ n.primeFactors.card ≤ n := by
        calc
          n.minFac ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, n.minFac := by
            rw [Finset.prod_const]
          _ ≤ ∏ p ∈ n.primeFactors, p := by
                refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
                have hp_pr := Nat.prime_of_mem_primeFactors hp
                have hp_dvd := Nat.dvd_of_mem_primeFactors hp
                exact Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd
          _ = n := Nat.prod_primeFactors_of_squarefree hsf
      have hcube_nat : n.minFac ^ 3 ≤ n :=
        (Nat.pow_le_pow_right (Nat.minFac_pos n) h3).trans hpow_nat
      have hcube_real : (n.minFac : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hcube_nat
      linarith
    have hcard2 : n.primeFactors.card = 2 := by
      have hcases :
          n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exfalso
        have hprod := Nat.prod_primeFactors_of_squarefree hsf
        rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
        omega
      · exfalso
        exact hnp (Nat.squarefree_and_prime_pow_iff_prime.mp
          ⟨hsf, isPrimePow_iff_card_primeFactors_eq_one.mpr h1⟩)
      · exact h2
    have hsemi : n ∈ semiprimesIn u v := by
      unfold semiprimesIn
      exact mem_filter.mpr ⟨hn_ioc, hsf, hcard2⟩
    have hμ1 : μ n = 1 := by
      rw [moebius_eq_neg_one_pow_card_primeFactors hsf, hcard2]
      norm_num
    exact ⟨mem_filter.mpr ⟨hsemi, hcub⟩, hμ1⟩

/-- **Uniform adversarial short-window `-μ` surplus and dipole-injection impossibility:**
for every `B : ℝ`, there exists `R₀ ≥ 4` such that for all `R ≥ R₀` and every subwindow
`(u, v] ⊆ [R, 2 R]` with `R / (log R)^B ≤ v - u`:
1. every subset `D` satisfying `windowPrimes u v ⊆ D ⊆ cubicRoughWindow R u v` obeys
   `(1 / 14)(v - u) / log R ≤ ∑_{n ∈ D} (-μ(n))`;
2. no injection `φ` on `windowPrimes u v` can map `windowPrimes u v` into
   `cubicRoughSemiprimesIn R u v`. -/
theorem exists_cubicRoughWindow_neg_moebius_surplus_and_no_injOn (B : ℝ) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R →
      R / Real.log R ^ B ≤ v - u →
      (∀ D : Finset ℕ, windowPrimes u v ⊆ D → D ⊆ cubicRoughWindow R u v →
        (1 / 14) * (v - u) / Real.log R ≤ ∑ n ∈ D, -((μ n : ℤ) : ℝ)) ∧
      ¬ ∃ φ : ℕ → ℕ, Set.InjOn φ ↑(windowPrimes u v) ∧
        ∀ p ∈ windowPrimes u v, φ p ∈ cubicRoughSemiprimesIn R u v := by
  obtain ⟨R₁, _, hsemi⟩ := exists_card_cubicRoughSemiprimesIn_le B
  refine ⟨max R₁ 4, le_max_right _ _, fun R hR u v hRu huv hv hgap => ?_⟩
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR4 : 4 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < Real.log R := Real.log_pos (by linarith)
  obtain ⟨_, hsurplus⟩ := hsemi R hR₁ u v hRu huv hv hgap
  obtain ⟨hP_sub, hclass⟩ := cubicRoughWindow_moebius_classification hR4 hRu hv
  refine ⟨fun D hPD hDC => ?_, ?_⟩
  · have hsplit := (sum_filter_add_sum_filter_not D Nat.Prime fun n => -((μ n : ℤ) : ℝ)).symm
    have hD_prime : D.filter Nat.Prime = windowPrimes u v := by
      apply Subset.antisymm
      · intro p hp
        obtain ⟨hpD, hpp⟩ := mem_filter.mp hp
        have hpC := hDC hpD
        unfold cubicRoughWindow at hpC
        unfold windowPrimes
        exact mem_filter.mpr ⟨(mem_filter.mp hpC).1, hpp⟩
      · intro p hp
        exact mem_filter.mpr ⟨hPD hp, (mem_filter.mp hp).2⟩
    have hsum_prime :
        ∑ n ∈ D.filter Nat.Prime, -((μ n : ℤ) : ℝ) = ((windowPrimes u v).card : ℝ) := by
      rw [hD_prime]
      have hcong : ∀ p ∈ windowPrimes u v, -((μ p : ℤ) : ℝ) = 1 := by
        intro p hp
        have hpp : p.Prime := (mem_filter.mp hp).2
        rw [ArithmeticFunction.moebius_apply_prime hpp]
        norm_num
      rw [sum_congr rfl hcong]
      simp
    have hsum_comp :
        -((cubicRoughSemiprimesIn R u v).card : ℝ) ≤
          ∑ n ∈ D.filter (fun n => ¬ n.Prime), -((μ n : ℤ) : ℝ) := by
      set Dc := D.filter (fun n => ¬ n.Prime)
      have hsplit_c :=
        (sum_filter_add_sum_filter_not Dc (fun n => μ n ≠ 0) fun n => -((μ n : ℤ) : ℝ)).symm
      have hzero :
          ∑ n ∈ Dc.filter (fun n => ¬ μ n ≠ 0), -((μ n : ℤ) : ℝ) = 0 := by
        refine sum_eq_zero fun n hn => ?_
        have hμ0 : μ n = 0 := not_not.mp (mem_filter.mp hn).2
        simp [hμ0]
      have hsub_semi : Dc.filter (fun n => μ n ≠ 0) ⊆ cubicRoughSemiprimesIn R u v := by
        intro n hn
        obtain ⟨hnDc, hμne⟩ := mem_filter.mp hn
        obtain ⟨hnD, hnp⟩ := mem_filter.mp hnDc
        exact (hclass n (hDC hnD) hnp hμne).1
      have hval_neg1 :
          ∑ n ∈ Dc.filter (fun n => μ n ≠ 0), -((μ n : ℤ) : ℝ) =
            -(((Dc.filter (fun n => μ n ≠ 0)).card : ℝ)) := by
        have hcong : ∀ n ∈ Dc.filter (fun n => μ n ≠ 0), -((μ n : ℤ) : ℝ) = -1 := by
          intro n hn
          obtain ⟨hnDc, hμne⟩ := mem_filter.mp hn
          obtain ⟨hnD, hnp⟩ := mem_filter.mp hnDc
          rw [(hclass n (hDC hnD) hnp hμne).2]
          norm_num
        rw [sum_congr rfl hcong]
        simp
      have hcard_le :
          (((Dc.filter (fun n => μ n ≠ 0)).card : ℝ)) ≤
            ((cubicRoughSemiprimesIn R u v).card : ℝ) := by
        exact_mod_cast card_le_card hsub_semi
      rw [hsplit_c, hzero, add_zero, hval_neg1]
      linarith
    rw [hsplit, hsum_prime]
    linarith
  · rintro ⟨φ, hinj, hmaps⟩
    have himg_sub : (windowPrimes u v).image φ ⊆ cubicRoughSemiprimesIn R u v := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      exact hmaps p hp
    have hcard_le : (windowPrimes u v).card ≤ (cubicRoughSemiprimesIn R u v).card := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card himg_sub
    have hcard_le_real :
        ((windowPrimes u v).card : ℝ) ≤ ((cubicRoughSemiprimesIn R u v).card : ℝ) := by
      exact_mod_cast hcard_le
    have hvu_pos : 0 < v - u := lt_of_lt_of_le (by positivity) hgap
    have hsur_pos : 0 < (1 / 14) * (v - u) / Real.log R := by positivity
    linarith

#print axioms exists_primeReciprocalBand_ge
#print axioms exists_arbitrary_rough_prime_semiprime_matching
#print axioms moebius_goldbach_kernel_dipole_eq_second_diff
#print axioms abs_moebius_goldbach_smooth_dipole_le
#print axioms exists_card_cubicRoughSemiprimesIn_le
#print axioms cubicRoughWindow_moebius_classification
#print axioms exists_cubicRoughWindow_neg_moebius_surplus_and_no_injOn

end
end GaloisForLFunctions.Goldbach.Parity
