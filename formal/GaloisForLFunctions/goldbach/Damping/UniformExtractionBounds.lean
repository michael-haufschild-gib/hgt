import GaloisForLFunctions.goldbach.RiemannHypothesisBridge
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Continuous monotonicity and uniform fourth-order extraction bounds for two-scale damping

For the odd-sector damped divisor source `o_ε(k) = oddDampedSource ε k`, reflection overlap
`O_N(ε) = oddDampedReflectionOverlap N ε`, and two-scale minorant
`L_N(ε) = oddDampedExtractionMinorant N ε = (16 O_N(ε) - O_N(2ε)) / (12 ε²)`:

1. `monotoneOn_oddDampedReflectionOverlap_div_sq` and `antitoneOn_oddDampedExtractionMinorant`:
   `ε ↦ O_N(ε) / ε²` is monotone nondecreasing on `(0, ∞)` and `ε ↦ L_N(ε)` is monotone
   nonincreasing on `(0, ∞)`, proved without power series via the hyperbolic separation
   `12 ε² (log p)(log q) - (16 o_ε(p) o_ε(q) - o_{2ε}(p) o_{2ε}(q)) = H(u_+ ε) - H(u_- ε)`
   with `H(v) = 2 cosh(2v) - 32 cosh(v) + 30 + 12 v²` and `(v H'(v) - 2 H(v))'' = v H'''(v) ≥ 0`.
2. `oddDampedReflectionOverlap_div_sq_sub_le` and `primePairWeight_sub_oddDampedExtractionMinorant_le`:
   for every `N ≥ 3` and every `0 < ε ≤ 1 / log N`,
   `0 ≤ O_N(ε) / ε² - G(N) ≤ 4 N (log N)⁴ ε²` and
   `0 ≤ G(N) - L_N(ε) ≤ 17 N (log N)⁶ ε⁴`.
3. `primePairWeight_sub_oddDampedExtractionMinorant_logScale_le` and
   `oddDampedDyadicDefect_pos_of_primePairWeight_gt`:
   at the explicit polynomial-logarithmic scale `ε = c (log N)^{-3/2}` (`0 < c ≤ 1`),
   `0 ≤ G(N) - L_N(c (log N)^{-3/2}) ≤ 17 c⁴ N`, and any target satisfying
   `17 N (log N)⁶ ε⁴ < G(N)` (`0 < ε ≤ 1 / log N`) has `16 O_N(ε) - O_N(2ε) > 0`.
-/

namespace GaloisForLFunctions.Goldbach.Damping

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## Elementary hyperbolic calculus and arithmetic support parity -/

private lemma two_mul_sinh_mul_sinh (x y : ℝ) :
    2 * Real.sinh x * Real.sinh y = Real.cosh (x + y) - Real.cosh (x - y) := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

private lemma sub_sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => v * Real.cosh v - Real.sinh v)
      (t * Real.sinh t) t := by
    intro t
    have h := ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hm : MonotoneOn (fun v : ℝ => v * Real.cosh v - Real.sinh v) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)
  have h0 := hm Set.self_mem_Ici hu hu
  simpa only [zero_mul, Real.sinh_zero, sub_zero, sub_nonneg] using h0

private lemma monotoneOn_sinh_mul_div {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun ε : ℝ => Real.sinh (c * ε) / ε) (Set.Ioi 0) := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun ε : ℝ => Real.sinh (c * ε) / ε)
        (((c * t) * Real.cosh (c * t) - Real.sinh (c * t)) / t ^ 2) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have h1 : HasDerivAt (fun ε : ℝ => c * ε) c t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
    have h2 := ((Real.hasDerivAt_sinh (c * t)).comp t h1).div (hasDerivAt_id t) ht_ne
    exact h2.congr_deriv (by dsimp only [Function.comp_apply, id]; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
  rw [(hd t ht').deriv]
  have hct : 0 ≤ c * t := mul_nonneg hc (Set.mem_Ioi.mp ht').le
  exact div_nonneg (sub_nonneg.mpr (sub_sinh_le_mul_cosh hct)) (sq_nonneg t)

private lemma monotoneOn_two_mul_sinh {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun ε : ℝ => 2 * Real.sinh (c * ε)) (Set.Ioi 0) := by
  intro x _ y _ hxy
  exact mul_le_mul_of_nonneg_left
    (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hxy hc)) zero_le_two

private lemma monotoneOn_two_mul_cosh {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun ε : ℝ => 2 * Real.cosh (c * ε)) (Set.Ioi 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun ε : ℝ => 2 * Real.cosh (c * ε))
      (2 * c * Real.sinh (c * t)) t := by
    intro t
    have h1 : HasDerivAt (fun ε : ℝ => c * ε) c t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
    exact (((Real.hasDerivAt_cosh (c * t)).comp t h1).const_mul 2).congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (by fun_prop)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hd t).deriv]
  have hct : 0 ≤ c * t := mul_nonneg hc (Set.mem_Ioi.mp (interior_subset ht)).le
  exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hct)

private lemma monotoneOn_finset_prod {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hnn : ∀ i ∈ s, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f i x)
    (hmono : ∀ i ∈ s, MonotoneOn (f i) (Set.Ioi (0 : ℝ))) :
    MonotoneOn (fun x => ∏ i ∈ s, f i x) (Set.Ioi (0 : ℝ)) := by
  induction s using Finset.induction_on with
  | empty =>
      intro _ _ _ _ _
      simp
  | @insert a s ha ih =>
      have hnn_s : ∀ i ∈ s, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f i x :=
        fun i hi => hnn i (mem_insert_of_mem hi)
      have hmono_s : ∀ i ∈ s, MonotoneOn (f i) (Set.Ioi (0 : ℝ)) :=
        fun i hi => hmono i (mem_insert_of_mem hi)
      have ih' := ih hnn_s hmono_s
      intro x hx y hy hxy
      dsimp only
      rw [prod_insert ha, prod_insert ha]
      exact mul_le_mul (hmono a (mem_insert_self a s) hx hy hxy) (ih' hx hy hxy)
        (prod_nonneg fun i hi => hnn_s i hi x hx)
        (hnn a (mem_insert_self a s) y hy)

private lemma moebius_neg_one_primeFactors {k : ℕ} (hm : moebius k = -1) :
    Squarefree k ∧ k ≠ 1 ∧ Odd k.primeFactors.card ∧
      1 ≤ k.primeFactors.card ∧ (¬ k.Prime → 3 ≤ k.primeFactors.card) := by
  have hsq : Squarefree k := by
    by_contra hn
    have hz := moebius_eq_zero_of_not_squarefree hn
    rw [hm] at hz
    norm_num at hz
  have hne1 : k ≠ 1 := by
    rintro rfl
    norm_num at hm
  have hs : (-1 : ℤ) ^ k.primeFactors.card = -1 := by
    rw [← RHTower.Sieve.moebius_eq_neg_one_pow_card_primeFactors hsq, hm]
  have hodd : Odd k.primeFactors.card := by
    rcases Nat.even_or_odd k.primeFactors.card with hev | hod
    · rw [hev.neg_one_pow] at hs
      norm_num at hs
    · exact hod
  have hc1 : 1 ≤ k.primeFactors.card := by
    rcases hodd with ⟨m, hm'⟩
    omega
  have hcomp : ¬ k.Prime → 3 ≤ k.primeFactors.card := by
    intro hnp
    have hne_one : k.primeFactors.card ≠ 1 := fun hc =>
      hnp (Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hsq, isPrimePow_iff_card_primeFactors_eq_one.mpr hc⟩)
    rcases hodd with ⟨m, hm'⟩
    omega
  exact ⟨hsq, hne1, hodd, hc1, hcomp⟩

private lemma composite_odd_pair_card {a b : ℕ} (hnot : ¬ (a.Prime ∧ b.Prime))
    (ha : moebius a = -1) (hb : moebius b = -1) :
    (a.primeFactors.card + b.primeFactors.card = 4 ∨
        6 ≤ a.primeFactors.card + b.primeFactors.card) ∧
      4 ≤ a.primeFactors.card + b.primeFactors.card := by
  rcases moebius_neg_one_primeFactors ha with ⟨_, _, ⟨ma, hma⟩, ha1, hac⟩
  rcases moebius_neg_one_primeFactors hb with ⟨_, _, ⟨mb, hmb⟩, hb1, hbc⟩
  have hge4 : 4 ≤ a.primeFactors.card + b.primeFactors.card := by
    by_cases hap : a.Prime
    · have := hbc (fun hbp => hnot ⟨hap, hbp⟩)
      omega
    · have := hac hap
      omega
  refine ⟨?_, hge4⟩
  omega

/-! ## Continuous monotonicity of `O_N(ε) / ε²` and `L_N(ε)` on `(0, ∞)` -/

theorem monotoneOn_oddDampedSource_div (k : ℕ) :
    MonotoneOn (fun ε : ℝ => oddDampedSource ε k / ε) (Set.Ioi 0) := by
  by_cases hm : moebius k = -1
  · rcases moebius_neg_one_primeFactors hm with ⟨hsq, hne1, _, hc1, _⟩
    obtain ⟨p₀, hp₀⟩ : k.primeFactors.Nonempty := card_pos.mp (by omega)
    have hrew : ∀ ε ∈ Set.Ioi (0 : ℝ),
        oddDampedSource ε k / ε =
          (2 * (Real.sinh ((Real.log p₀ / 2) * ε) / ε)) *
            ∏ p ∈ k.primeFactors.erase p₀, (2 * Real.sinh ((Real.log p / 2) * ε)) := by
      intro ε _
      rw [oddDampedSource_eq_negativeMoebius, if_pos hm, symmetricDampedSource_eq_prod_sinh,
        if_pos ⟨hsq, hne1⟩]
      have hprod_split :
          ∏ p ∈ k.primeFactors, (2 * Real.sinh (ε * Real.log p / 2)) =
            (2 * Real.sinh ((Real.log p₀ / 2) * ε)) *
              ∏ p ∈ k.primeFactors.erase p₀, (2 * Real.sinh ((Real.log p / 2) * ε)) := by
        conv_lhs => rw [← insert_erase hp₀]
        rw [prod_insert (notMem_erase p₀ _)]
        congr 1
        · congr 1; congr 1; ring
        · refine prod_congr rfl fun p _ => ?_
          congr 2; ring
      rw [hprod_split]
      ring
    have hp₀_log : 0 ≤ Real.log p₀ / 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp₀).one_le))
        zero_le_two
    have hmono0 : MonotoneOn (fun ε : ℝ => 2 * (Real.sinh ((Real.log p₀ / 2) * ε) / ε)) (Set.Ioi 0) :=
      fun x hx y hy hxy => mul_le_mul_of_nonneg_left
        (monotoneOn_sinh_mul_div hp₀_log hx hy hxy) zero_le_two
    have hmono_rest : MonotoneOn
        (fun ε : ℝ => ∏ p ∈ k.primeFactors.erase p₀, (2 * Real.sinh ((Real.log p / 2) * ε)))
        (Set.Ioi 0) := by
      refine monotoneOn_finset_prod _ _ (fun p hp ε hε => ?_) (fun p hp => ?_)
      · have hlp : 0 ≤ Real.log p / 2 := div_nonneg
          (Real.log_nonneg (by exact_mod_cast
            (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).one_le)) zero_le_two
        exact mul_nonneg zero_le_two
          (Real.sinh_nonneg_iff.mpr (mul_nonneg hlp (Set.mem_Ioi.mp hε).le))
      · exact monotoneOn_two_mul_sinh (div_nonneg
          (Real.log_nonneg (by exact_mod_cast
            (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).one_le)) zero_le_two)
    intro x hx y hy hxy
    dsimp only
    rw [hrew x hx, hrew y hy]
    have hnn0_y : 0 ≤ 2 * (Real.sinh ((Real.log p₀ / 2) * y) / y) :=
      mul_nonneg zero_le_two (div_nonneg
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hp₀_log (Set.mem_Ioi.mp hy).le)) (Set.mem_Ioi.mp hy).le)
    have hnn_rest_x : 0 ≤ ∏ p ∈ k.primeFactors.erase p₀, (2 * Real.sinh ((Real.log p / 2) * x)) :=
      prod_nonneg fun p hp => mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr
        (mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast
          (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).one_le)) zero_le_two)
          (Set.mem_Ioi.mp hx).le))
    exact mul_le_mul (hmono0 hx hy hxy) (hmono_rest hx hy hxy) hnn_rest_x hnn0_y
  · intro x _ y _ _
    simp [oddDampedSource_eq_negativeMoebius, hm]

/-- **One-scale continuous monotonicity:** `ε ↦ O_N(ε) / ε²` is monotone nondecreasing on
`(0, ∞)`. -/
theorem monotoneOn_oddDampedReflectionOverlap_div_sq (N : ℕ) :
    MonotoneOn (fun ε : ℝ => oddDampedReflectionOverlap N ε / ε ^ 2) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [oddDampedReflectionOverlap, additivePairWeight, sum_div]
  refine sum_le_sum fun p _ => ?_
  have hrew : ∀ ε : ℝ,
      oddDampedSource ε p.1 * oddDampedSource ε p.2 / ε ^ 2 =
        (oddDampedSource ε p.1 / ε) * (oddDampedSource ε p.2 / ε) := fun ε => by
    rw [sq, div_mul_div_comm]
  rw [hrew x, hrew y]
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hy_pos : 0 < y := Set.mem_Ioi.mp hy
  exact mul_le_mul
    (monotoneOn_oddDampedSource_div p.1 hx hy hxy)
    (monotoneOn_oddDampedSource_div p.2 hx hy hxy)
    (div_nonneg (oddDampedSource_nonneg ⟨x, hx_pos.le⟩ p.2) hx_pos.le)
    (div_nonneg (oddDampedSource_nonneg ⟨y, hy_pos.le⟩ p.1) hy_pos.le)

/-- One-variable two-scale defect `H(v) = 2 cosh(2v) - 32 cosh(v) + 30 + 12 v²`. -/
private def primeDefectProfile (v : ℝ) : ℝ :=
  2 * Real.cosh (2 * v) - 32 * Real.cosh v + 30 + 12 * v ^ 2

private lemma primeDefectProfile_neg (v : ℝ) :
    primeDefectProfile (-v) = primeDefectProfile v := by
  unfold primeDefectProfile
  rw [mul_neg, Real.cosh_neg, Real.cosh_neg, neg_sq]

private lemma primeDefectProfile_abs (v : ℝ) :
    primeDefectProfile |v| = primeDefectProfile v := by
  rcases abs_choice v with h | h <;> rw [h]
  exact primeDefectProfile_neg v

private def primeDefectDeriv (v : ℝ) : ℝ :=
  4 * Real.sinh (2 * v) - 32 * Real.sinh v + 24 * v

private lemma hasDerivAt_primeDefectProfile (v : ℝ) :
    HasDerivAt primeDefectProfile (primeDefectDeriv v) v := by
  unfold primeDefectProfile primeDefectDeriv
  have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul 2
  have hc2 := ((Real.hasDerivAt_cosh (2 * v)).comp v h2).const_mul 2
  have hc1 := (Real.hasDerivAt_cosh v).const_mul 32
  have hsq := (hasDerivAt_pow 2 v).const_mul 12
  have hall := ((hc2.fun_sub hc1).add_const 30).fun_add hsq
  exact hall.congr_deriv (by ring)

private lemma primeDefectProfile_nonneg (v : ℝ) : 0 ≤ primeDefectProfile v := by
  rw [← primeDefectProfile_abs]
  have hd3 : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => 8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24)
        (32 * Real.sinh t * (Real.cosh t - 1)) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 8).fun_sub
      ((Real.hasDerivAt_cosh t).const_mul 32)).add_const 24
    refine h.congr_deriv ?_
    rw [Real.sinh_two_mul]
    ring
  have hm2 : MonotoneOn (fun u : ℝ => 8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (hd3 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hd3 t).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr ht0))
      (sub_nonneg.mpr (Real.one_le_cosh t))
  have hd2 : ∀ t : ℝ, HasDerivAt primeDefectDeriv
      (8 * Real.cosh (2 * t) - 32 * Real.cosh t + 24) t := by
    intro t
    unfold primeDefectDeriv
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 4).fun_sub
      ((Real.hasDerivAt_sinh t).const_mul 32)).fun_add ((hasDerivAt_id t).const_mul 24)
    exact h.congr_deriv (by ring)
  have hm1 : MonotoneOn primeDefectDeriv (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by unfold primeDefectDeriv; fun_prop)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hd2 t).deriv]
    have h0 := hm2 Set.self_mem_Ici ht0 ht0
    norm_num [Real.cosh_zero] at h0
    exact h0
  have hm0 : MonotoneOn primeDefectProfile (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by unfold primeDefectProfile; fun_prop)
      (fun t _ => (hasDerivAt_primeDefectProfile t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hasDerivAt_primeDefectProfile t).deriv]
    have h0 := hm1 Set.self_mem_Ici ht0 ht0
    unfold primeDefectDeriv at h0
    norm_num [Real.sinh_zero] at h0
    exact h0
  have h := hm0 Set.self_mem_Ici (abs_nonneg v) (abs_nonneg v)
  unfold primeDefectProfile at h ⊢
  norm_num [Real.cosh_zero] at h
  rw [Real.cosh_abs, sq_abs]
  exact h

private lemma monotoneOn_primeDefectSlope :
    MonotoneOn (fun v : ℝ => v * primeDefectDeriv v - 2 * primeDefectProfile v) (Set.Ici 0) := by
  have hd_inner : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => u * (8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24) -
          primeDefectDeriv u)
        (32 * t * Real.sinh t * (Real.cosh t - 1)) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have hdd2 : HasDerivAt (fun u : ℝ => 8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24)
        (16 * Real.sinh (2 * t) - 32 * Real.sinh t) t := by
      have h := ((((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 8).fun_sub
        ((Real.hasDerivAt_cosh t).const_mul 32)).add_const 24
      exact h.congr_deriv (by ring)
    have hdd1 : HasDerivAt primeDefectDeriv
        (8 * Real.cosh (2 * t) - 32 * Real.cosh t + 24) t := by
      unfold primeDefectDeriv
      have h := ((((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 4).fun_sub
        ((Real.hasDerivAt_sinh t).const_mul 32)).fun_add ((hasDerivAt_id t).const_mul 24)
      exact h.congr_deriv (by ring)
    have h := ((hasDerivAt_id t).fun_mul hdd2).fun_sub hdd1
    refine h.congr_deriv ?_
    simp only [id_eq, Real.sinh_two_mul]
    ring
  have hm_inner : MonotoneOn
      (fun u : ℝ => u * (8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24) - primeDefectDeriv u)
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by unfold primeDefectDeriv; fun_prop)
      (fun t _ => (hd_inner t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hd_inner t).deriv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) ht0) (Real.sinh_nonneg_iff.mpr ht0))
      (sub_nonneg.mpr (Real.one_le_cosh t))
  have hd_outer : ∀ t : ℝ,
      HasDerivAt (fun v : ℝ => v * primeDefectDeriv v - 2 * primeDefectProfile v)
        (t * (8 * Real.cosh (2 * t) - 32 * Real.cosh t + 24) - primeDefectDeriv t) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have hdd1 : HasDerivAt primeDefectDeriv
        (8 * Real.cosh (2 * t) - 32 * Real.cosh t + 24) t := by
      unfold primeDefectDeriv
      have h := ((((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 4).fun_sub
        ((Real.hasDerivAt_sinh t).const_mul 32)).fun_add ((hasDerivAt_id t).const_mul 24)
      exact h.congr_deriv (by ring)
    have h := ((hasDerivAt_id t).fun_mul hdd1).fun_sub
      ((hasDerivAt_primeDefectProfile t).const_mul 2)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by unfold primeDefectDeriv primeDefectProfile; fun_prop)
    (fun t _ => (hd_outer t).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht0 : 0 ≤ t := interior_subset ht
  rw [(hd_outer t).deriv]
  have h0 := hm_inner Set.self_mem_Ici ht0 ht0
  unfold primeDefectDeriv at h0 ⊢
  norm_num [Real.sinh_zero] at h0
  linarith only [h0]

private lemma prime_pair_defect_eq_profile {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    {ε : ℝ} (hε : ε ≠ 0) :
    primeLogWeight a * primeLogWeight b -
        (16 * (oddDampedSource ε a * oddDampedSource ε b) -
          oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) / (12 * ε ^ 2) =
      (primeDefectProfile (((Real.log a + Real.log b) / 2) * ε) -
        primeDefectProfile ((|Real.log a - Real.log b| / 2) * ε)) / (12 * ε ^ 2) := by
  have hsrc : ∀ (p : ℕ), p.Prime → ∀ t : ℝ,
      oddDampedSource t p = 2 * Real.sinh (t * Real.log p / 2) := fun p hp t => by
    rw [oddDampedSource_eq_negativeMoebius, if_pos (moebius_apply_prime hp),
      symmetricDampedSource_eq_prod_sinh, if_pos ⟨hp.squarefree, hp.ne_one⟩,
      hp.primeFactors, prod_singleton]
  have hprof_abs :
      primeDefectProfile ((|Real.log a - Real.log b| / 2) * ε) =
        primeDefectProfile (((Real.log a - Real.log b) / 2) * ε) := by
    rcases abs_choice (Real.log a - Real.log b) with h | h
    · rw [h]
    · rw [h, neg_div, neg_mul, primeDefectProfile_neg]
  rw [hprof_abs, primeLogWeight, if_pos ha, primeLogWeight, if_pos hb,
    hsrc a ha ε, hsrc b hb ε, hsrc a ha (2 * ε), hsrc b hb (2 * ε)]
  have h1 : (2 * Real.sinh (ε * Real.log a / 2)) * (2 * Real.sinh (ε * Real.log b / 2)) =
      2 * (Real.cosh (((Real.log a + Real.log b) / 2) * ε) -
        Real.cosh (((Real.log a - Real.log b) / 2) * ε)) := by
    calc
      (2 * Real.sinh (ε * Real.log a / 2)) * (2 * Real.sinh (ε * Real.log b / 2))
        = 2 * (2 * Real.sinh (ε * Real.log a / 2) * Real.sinh (ε * Real.log b / 2)) := by ring
      _ = 2 * (Real.cosh (ε * Real.log a / 2 + ε * Real.log b / 2) -
            Real.cosh (ε * Real.log a / 2 - ε * Real.log b / 2)) := by
          rw [two_mul_sinh_mul_sinh]
      _ = _ := by
          congr 2
          · congr 1; ring
          · congr 1; ring
  have h2 : (2 * Real.sinh (2 * ε * Real.log a / 2)) * (2 * Real.sinh (2 * ε * Real.log b / 2)) =
      2 * (Real.cosh (2 * (((Real.log a + Real.log b) / 2) * ε)) -
        Real.cosh (2 * (((Real.log a - Real.log b) / 2) * ε))) := by
    calc
      (2 * Real.sinh (2 * ε * Real.log a / 2)) * (2 * Real.sinh (2 * ε * Real.log b / 2))
        = 2 * (2 * Real.sinh (2 * ε * Real.log a / 2) *
            Real.sinh (2 * ε * Real.log b / 2)) := by ring
      _ = 2 * (Real.cosh (2 * ε * Real.log a / 2 + 2 * ε * Real.log b / 2) -
            Real.cosh (2 * ε * Real.log a / 2 - 2 * ε * Real.log b / 2)) := by
          rw [two_mul_sinh_mul_sinh]
      _ = _ := by
          congr 2
          · congr 1; ring
          · congr 1; ring
  rw [h1, h2]
  unfold primeDefectProfile
  have hden : 12 * ε ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hε)
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden]
  ring

private lemma monotoneOn_profile_diff_div {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    MonotoneOn
      (fun ε : ℝ => (primeDefectProfile (u₂ * ε) - primeDefectProfile (u₁ * ε)) / (12 * ε ^ 2))
      (Set.Ioi 0) := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt
        (fun ε : ℝ => (primeDefectProfile (u₂ * ε) - primeDefectProfile (u₁ * ε)) / (12 * ε ^ 2))
        (((u₂ * t) * primeDefectDeriv (u₂ * t) - 2 * primeDefectProfile (u₂ * t) -
          ((u₁ * t) * primeDefectDeriv (u₁ * t) - 2 * primeDefectProfile (u₁ * t))) /
          (12 * t ^ 3)) t := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hmul2 : HasDerivAt (fun ε : ℝ => u₂ * ε) u₂ t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul u₂
    have hmul1 : HasDerivAt (fun ε : ℝ => u₁ * ε) u₁ t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul u₁
    have hnum := ((hasDerivAt_primeDefectProfile (u₂ * t)).comp t hmul2).fun_sub
      ((hasDerivAt_primeDefectProfile (u₁ * t)).comp t hmul1)
    have hden := (hasDerivAt_pow 2 t).const_mul 12
    have hquot := hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht_pos.ne'))
    refine hquot.congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp [ht_pos.ne']
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
  rw [(hd t ht').deriv]
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht'
  have hle := monotoneOn_primeDefectSlope
    (show 0 ≤ u₁ * t from mul_nonneg hu₁ ht_pos.le)
    (show 0 ≤ u₂ * t from mul_nonneg (hu₁.trans hu) ht_pos.le)
    (mul_le_mul_of_nonneg_right hu ht_pos.le)
  exact div_nonneg (sub_nonneg.mpr hle) (by positivity)

private lemma monotoneOn_dampingDoublingMultiplier (k : ℕ) :
    MonotoneOn (fun ε : ℝ => dampingDoublingMultiplier ε k) (Set.Ioi 0) := by
  unfold dampingDoublingMultiplier
  have hrew : ∀ ε : ℝ,
      ∏ p ∈ k.primeFactors, (2 * Real.cosh (ε * Real.log p / 2)) =
        ∏ p ∈ k.primeFactors, (2 * Real.cosh ((Real.log p / 2) * ε)) := fun ε =>
    prod_congr rfl fun p _ => by
      congr 2
      ring
  simp_rw [hrew]
  refine monotoneOn_finset_prod _ _ (fun p _ ε _ => ?_) (fun p hp => ?_)
  · exact mul_nonneg zero_le_two (Real.cosh_pos _).le
  · exact monotoneOn_two_mul_cosh
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
        zero_le_two)

private lemma monotoneOn_pair_extraction_defect (a b : ℕ) :
    MonotoneOn
      (fun ε : ℝ =>
        primeLogWeight a * primeLogWeight b -
          (16 * (oddDampedSource ε a * oddDampedSource ε b) -
            oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) / (12 * ε ^ 2))
      (Set.Ioi 0) := by
  by_cases hab : a.Prime ∧ b.Prime
  · rcases hab with ⟨ha, hb⟩
    have hla : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha.one_le)
    have hlb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb.one_le)
    have hu_le : |Real.log a - Real.log b| / 2 ≤ (Real.log a + Real.log b) / 2 := by
      have habs : |Real.log a - Real.log b| ≤ Real.log a + Real.log b := by
        rw [abs_le]
        constructor <;> linarith only [hla, hlb]
      linarith only [habs]
    have hm := monotoneOn_profile_diff_div (div_nonneg (abs_nonneg _) zero_le_two) hu_le
    intro x hx y hy hxy
    dsimp only
    rw [prime_pair_defect_eq_profile ha hb (Set.mem_Ioi.mp hx).ne',
      prime_pair_defect_eq_profile ha hb (Set.mem_Ioi.mp hy).ne']
    exact hm hx hy hxy
  · by_cases hmoeb : moebius a = -1 ∧ moebius b = -1
    · rcases hmoeb with ⟨hma, hmb⟩
      have hplw0 : primeLogWeight a * primeLogWeight b = 0 := by
        by_cases hap : a.Prime
        · have hbp : ¬ b.Prime := fun h => hab ⟨hap, h⟩
          simp only [primeLogWeight, if_neg hbp, mul_zero]
        · simp only [primeLogWeight, if_neg hap, zero_mul]
      have hcard4 := (composite_odd_pair_card hab hma hmb).2
      have hD16 : ∀ z : ℝ, 16 ≤ dampingDoublingMultiplier z a * dampingDoublingMultiplier z b := by
        intro z
        have hDa := primeFactorPower_le_dampingDoublingMultiplier z a
        have hDb := primeFactorPower_le_dampingDoublingMultiplier z b
        calc
          (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) :=
              pow_le_pow_right₀ (by norm_num) hcard4
          _ = (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := pow_add _ _ _
          _ ≤ _ := mul_le_mul hDa hDb (by positivity)
              ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a.primeFactors.card).trans hDa)
      have hrew : ∀ ε ∈ Set.Ioi (0 : ℝ),
          primeLogWeight a * primeLogWeight b -
              (16 * (oddDampedSource ε a * oddDampedSource ε b) -
                oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) / (12 * ε ^ 2) =
            (1 / 12 : ℝ) *
              ((dampingDoublingMultiplier ε a * dampingDoublingMultiplier ε b - 16) *
                ((oddDampedSource ε a / ε) * (oddDampedSource ε b / ε))) := by
        intro ε hε
        have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
        rw [hplw0, oddDampedSource_two_mul, oddDampedSource_two_mul]
        field_simp [hε_ne]
        ring
      intro x hx y hy hxy
      dsimp only
      rw [hrew x hx, hrew y hy]
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      have hy_pos : 0 < y := Set.mem_Ioi.mp hy
      have hD_mono : dampingDoublingMultiplier x a * dampingDoublingMultiplier x b - 16 ≤
          dampingDoublingMultiplier y a * dampingDoublingMultiplier y b - 16 := by
        have hmD := mul_le_mul
          (monotoneOn_dampingDoublingMultiplier a hx hy hxy)
          (monotoneOn_dampingDoublingMultiplier b hx hy hxy)
          ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b.primeFactors.card).trans
            (primeFactorPower_le_dampingDoublingMultiplier x b))
          ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a.primeFactors.card).trans
            (primeFactorPower_le_dampingDoublingMultiplier y a))
        linarith only [hmD]
      have hS_mono : (oddDampedSource x a / x) * (oddDampedSource x b / x) ≤
          (oddDampedSource y a / y) * (oddDampedSource y b / y) :=
        mul_le_mul
          (monotoneOn_oddDampedSource_div a hx hy hxy)
          (monotoneOn_oddDampedSource_div b hx hy hxy)
          (div_nonneg (oddDampedSource_nonneg ⟨x, hx_pos.le⟩ b) hx_pos.le)
          (div_nonneg (oddDampedSource_nonneg ⟨y, hy_pos.le⟩ a) hy_pos.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hD_mono hS_mono
          (mul_nonneg (div_nonneg (oddDampedSource_nonneg ⟨x, hx_pos.le⟩ a) hx_pos.le)
            (div_nonneg (oddDampedSource_nonneg ⟨x, hx_pos.le⟩ b) hx_pos.le))
          (sub_nonneg.mpr (hD16 y)))
        (by norm_num)
    · have hzero : ∀ ε : ℝ,
          primeLogWeight a * primeLogWeight b -
            (16 * (oddDampedSource ε a * oddDampedSource ε b) -
              oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) / (12 * ε ^ 2) = 0 := by
        intro ε
        have hplw0 : primeLogWeight a * primeLogWeight b = 0 := by
          by_cases hap : a.Prime
          · have hbp : ¬ b.Prime := fun h => hab ⟨hap, h⟩
            simp only [primeLogWeight, if_neg hbp, mul_zero]
          · simp only [primeLogWeight, if_neg hap, zero_mul]
        have hsrc0 : ∀ t : ℝ, oddDampedSource t a * oddDampedSource t b = 0 := by
          intro t
          by_cases hma : moebius a = -1
          · have hmb : moebius b ≠ -1 := fun h => hmoeb ⟨hma, h⟩
            rw [oddDampedSource_eq_negativeMoebius t b, if_neg hmb, mul_zero]
          · rw [oddDampedSource_eq_negativeMoebius t a, if_neg hma, zero_mul]
        rw [hplw0, hsrc0 ε, hsrc0 (2 * ε)]
        ring
      intro x _ y _ _
      dsimp only
      rw [hzero x, hzero y]

/-- **Two-scale continuous monotonicity:** `ε ↦ L_N(ε) = (16 O_N(ε) - O_N(2ε)) / (12 ε²)` is
monotone nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_oddDampedExtractionMinorant (N : ℕ) :
    AntitoneOn (oddDampedExtractionMinorant N) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsum : ∀ ε : ℝ,
      primePairWeight N - oddDampedExtractionMinorant N ε =
        ∑ p ∈ antidiagonal N,
          (primeLogWeight p.1 * primeLogWeight p.2 -
            (16 * (oddDampedSource ε p.1 * oddDampedSource ε p.2) -
              oddDampedSource (2 * ε) p.1 * oddDampedSource (2 * ε) p.2) / (12 * ε ^ 2)) := by
    intro ε
    simp only [primePairWeight, oddDampedExtractionMinorant, oddDampedDyadicDefect,
      oddDampedReflectionOverlap, additivePairWeight, mul_sum, ← sum_sub_distrib, sum_div]
  have hle : primePairWeight N - oddDampedExtractionMinorant N x ≤
      primePairWeight N - oddDampedExtractionMinorant N y := by
    rw [hsum x, hsum y]
    exact sum_le_sum fun p _ => monotoneOn_pair_extraction_defect p.1 p.2 hx hy hxy
  linarith only [hle]

/-! ## Explicit `N`-uniform bounds on `O_N(ε) / ε² - G(N)` and `G(N) - L_N(ε)` -/

private lemma exp_half_lt : Real.exp (1 / 2) < (33 / 20 : ℝ) := by
  have hsq : Real.exp (1 / 2) ^ 2 < (33 / 20 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith only [hsq, Real.exp_pos (1 / 2)]

private lemma cosh_half_lt : Real.cosh (1 / 2) < (3 / 2 : ℝ) := by
  rw [Real.cosh_eq]
  have h1 := exp_half_lt
  have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith only [h1, h2]

private lemma cosh_one_lt : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith only [h1, h2]

private lemma cosh_two_lt : Real.cosh 2 < (21 / 5 : ℝ) := by
  rw [Real.cosh_eq]
  have he1 := Real.exp_one_lt_d9
  have he1_pos := Real.exp_pos 1
  have he2 : Real.exp 2 < (37 / 5 : ℝ) := by
    have hmul : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hmul]
    nlinarith only [he1, he1_pos]
  have hneg2 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith only [he2, hneg2]

private lemma two_mul_sinh_le_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    2 * Real.sinh x ≤ 3 * x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 3 * u - 2 * Real.sinh u)
      (3 - 2 * Real.cosh t) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul 3).fun_sub ((Real.hasDerivAt_sinh t).const_mul 2)
    exact h.congr_deriv (by ring)
  have hm : MonotoneOn (fun u : ℝ => 3 * u - 2 * Real.sinh u) (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
    rw [(hd t).deriv]
    have hct : Real.cosh t ≤ Real.cosh (1 / 2) := by
      have hmono := monotoneOn_two_mul_cosh (c := 1) zero_le_one
      by_cases ht0 : t = 0
      · rw [ht0, Real.cosh_zero]; exact Real.one_le_cosh _
      · have h2 := hmono (Set.mem_Ioi.mpr (lt_of_le_of_ne htI.1 (Ne.symm ht0)))
          (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) htI.2
        dsimp only at h2
        rw [one_mul, one_mul] at h2
        linarith only [h2]
    have hc := cosh_half_lt
    linarith only [hct, hc]
  have h0 := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx⟩ hx0
  simpa only [mul_zero, Real.sinh_zero, sub_zero, sub_nonneg] using h0

private lemma cosh_le_exp_sq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.cosh x ≤ Real.exp (x ^ 2) := by
  have hd2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 2 * u - Real.sinh u) (2 - Real.cosh t) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul 2).fun_sub (Real.hasDerivAt_sinh t)
    exact h.congr_deriv (by ring)
  have hm1 : MonotoneOn (fun u : ℝ => 2 * u - Real.sinh u) (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
    rw [(hd2 t).deriv]
    have hct : Real.cosh t ≤ Real.cosh (1 / 2) := by
      by_cases ht0 : t = 0
      · rw [ht0, Real.cosh_zero]; exact Real.one_le_cosh _
      · have h2 := monotoneOn_two_mul_cosh (c := 1) zero_le_one
          (Set.mem_Ioi.mpr (lt_of_le_of_ne htI.1 (Ne.symm ht0)))
          (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) htI.2
        dsimp only at h2
        rw [one_mul, one_mul] at h2
        linarith only [h2]
    have hc := cosh_half_lt
    linarith only [hct, hc]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 1 + u ^ 2 - Real.cosh u)
      (2 * t - Real.sinh t) t := by
    intro t
    have h := ((hasDerivAt_pow 2 t).const_add 1).fun_sub (Real.hasDerivAt_cosh t)
    exact h.congr_deriv (by ring)
  have hm0 : MonotoneOn (fun u : ℝ => 1 + u ^ 2 - Real.cosh u) (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop)
      (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
    rw [(hd1 t).deriv]
    have h0 := hm1 (Set.left_mem_Icc.mpr (by norm_num)) htI htI.1
    simpa only [mul_zero, Real.sinh_zero, sub_zero] using h0
  have hle : Real.cosh x ≤ 1 + x ^ 2 := by
    have h0 := hm0 (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx⟩ hx0
    norm_num [Real.cosh_zero] at h0
    linarith only [h0]
  exact hle.trans (by rw [add_comm]; exact Real.add_one_le_exp (x ^ 2))

private lemma exp_sub_one_le_three_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 3 * t := by
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => 3 * v + 1 - Real.exp v) (3 - Real.exp u) u := by
    intro u
    have h := (((hasDerivAt_id u).const_mul 3).add_const 1).fun_sub (Real.hasDerivAt_exp u)
    exact h.congr_deriv (by ring)
  have hm : MonotoneOn (fun v : ℝ => 3 * v + 1 - Real.exp v) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have huI : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
    rw [(hd u).deriv]
    have heu : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr huI.2
    have he1 := Real.exp_one_lt_d9
    linarith only [heu, he1]
  have h0 := hm (Set.left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  norm_num [Real.exp_zero] at h0
  linarith only [h0]

/-- One-scale prime defect `J(v) = 2 cosh(v) - 2 - v²` satisfies `0 ≤ J(v) ≤ v⁴` on `[0, 1]`. -/
private lemma oneScaleDefect_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ 2 * Real.cosh v - 2 - v ^ 2 ∧ 2 * Real.cosh v - 2 - v ^ 2 ≤ v ^ 4 := by
  have hcosh_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh t ≤ 2 := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, Real.cosh_zero]; norm_num
    · have h2 := monotoneOn_two_mul_cosh (c := 1) zero_le_one
        (Set.mem_Ioi.mpr (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
        (Set.mem_Ioi.mpr zero_lt_one) (by linarith only [ht.2])
      dsimp only at h2
      rw [one_mul, one_mul] at h2
      have hc1 := cosh_one_lt
      linarith only [h2, hc1]
  -- Nonnegativity of `2 cosh v - 2 - v²`
  have hnn : 0 ≤ 2 * Real.cosh v - 2 - v ^ 2 := by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 2 * Real.cosh u - 2 - u ^ 2)
        (2 * (Real.sinh t - t)) t := by
      intro t
      have h := (((Real.hasDerivAt_cosh t).const_mul 2).sub_const 2).fun_sub (hasDerivAt_pow 2 t)
      exact h.congr_deriv (by ring)
    have hm1 : MonotoneOn (fun u : ℝ => 2 * Real.cosh u - 2 - u ^ 2) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hd1 t).deriv]
      have hs := HTGeometry.self_le_sinh_of_nonneg (interior_subset ht)
      linarith only [hs]
    have h0 := hm1 Set.self_mem_Ici hv0 hv0
    norm_num [Real.cosh_zero] at h0
    linarith only [h0]
  -- Upper bound `2 cosh v - 2 - v² ≤ v⁴` on `[0, 1]`
  have hup : 2 * Real.cosh v - 2 - v ^ 2 ≤ v ^ 4 := by
    have hd4 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 24 * u - 2 * Real.sinh u)
        (24 - 2 * Real.cosh t) t := by
      intro t
      have h := ((hasDerivAt_id t).const_mul 24).fun_sub ((Real.hasDerivAt_sinh t).const_mul 2)
      exact h.congr_deriv (by ring)
    have hm3 : MonotoneOn (fun u : ℝ => 24 * u - 2 * Real.sinh u) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun t _ => (hd4 t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hd4 t).deriv]
      have hct := hcosh_le t (interior_subset ht)
      linarith only [hct]
    have hd3 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 12 * u ^ 2 - (2 * Real.cosh u - 2))
        (24 * t - 2 * Real.sinh t) t := by
      intro t
      have h := ((hasDerivAt_pow 2 t).const_mul 12).fun_sub
        (((Real.hasDerivAt_cosh t).const_mul 2).sub_const 2)
      exact h.congr_deriv (by ring)
    have hm2 : MonotoneOn (fun u : ℝ => 12 * u ^ 2 - (2 * Real.cosh u - 2)) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun t _ => (hd3 t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htI := interior_subset ht
      rw [(hd3 t).deriv]
      have h0 := hm3 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
      simpa only [mul_zero, Real.sinh_zero, sub_zero] using h0
    have hd2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 4 * u ^ 3 - (2 * Real.sinh u - 2 * u))
        (12 * t ^ 2 - (2 * Real.cosh t - 2)) t := by
      intro t
      have h := ((hasDerivAt_pow 3 t).const_mul 4).fun_sub
        (((Real.hasDerivAt_sinh t).const_mul 2).fun_sub ((hasDerivAt_id t).const_mul 2))
      exact h.congr_deriv (by ring)
    have hm1 : MonotoneOn (fun u : ℝ => 4 * u ^ 3 - (2 * Real.sinh u - 2 * u)) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htI := interior_subset ht
      rw [(hd2 t).deriv]
      have h0 := hm2 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
      norm_num [Real.cosh_zero] at h0
      linarith only [h0]
    have hd1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u ^ 4 - (2 * Real.cosh u - 2 - u ^ 2))
        (4 * t ^ 3 - (2 * Real.sinh t - 2 * t)) t := by
      intro t
      have h := (hasDerivAt_pow 4 t).fun_sub
        ((((Real.hasDerivAt_cosh t).const_mul 2).sub_const 2).fun_sub (hasDerivAt_pow 2 t))
      exact h.congr_deriv (by ring)
    have hm0 : MonotoneOn (fun u : ℝ => u ^ 4 - (2 * Real.cosh u - 2 - u ^ 2)) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htI := interior_subset ht
      rw [(hd1 t).deriv]
      have h0 := hm1 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
      norm_num [Real.sinh_zero] at h0
      linarith only [h0]
    have h0 := hm0 (Set.left_mem_Icc.mpr zero_le_one) ⟨hv0, hv1⟩ hv0
    norm_num [Real.cosh_zero] at h0
    linarith only [h0]
  exact ⟨hnn, hup⟩

/-- Two-scale prime defect `H(v)` satisfies `H(v) ≤ v⁶` on `[0, 1]`. -/
private lemma primeDefectProfile_le_pow_six {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    primeDefectProfile v ≤ v ^ 6 := by
  have hcosh2_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh (2 * t) ≤ (21 / 5 : ℝ) := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero, Real.cosh_zero]; norm_num
    · have h2 := monotoneOn_two_mul_cosh (c := 2) zero_le_two
        (Set.mem_Ioi.mpr (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
        (Set.mem_Ioi.mpr zero_lt_one) (by linarith only [ht.2])
      dsimp only at h2
      rw [mul_one] at h2
      have hc2 := cosh_two_lt
      linarith only [h2, hc2]
  have hd6 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => 720 * u - (64 * Real.sinh (2 * u) - 32 * Real.sinh u))
      (720 - (128 * Real.cosh (2 * t) - 32 * Real.cosh t)) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((hasDerivAt_id t).const_mul 720).fun_sub
      ((((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 64).fun_sub
        ((Real.hasDerivAt_sinh t).const_mul 32))
    exact h.congr_deriv (by ring)
  have hm5 : MonotoneOn
      (fun u : ℝ => 720 * u - (64 * Real.sinh (2 * u) - 32 * Real.sinh u)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun t _ => (hd6 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd6 t).deriv]
    have hc2 := hcosh2_le t (interior_subset ht)
    have hc1 := Real.one_le_cosh t
    linarith only [hc2, hc1]
  have hd5 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => 360 * u ^ 2 - (32 * Real.cosh (2 * u) - 32 * Real.cosh u))
      (720 * t - (64 * Real.sinh (2 * t) - 32 * Real.sinh t)) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((hasDerivAt_pow 2 t).const_mul 360).fun_sub
      ((((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 32).fun_sub
        ((Real.hasDerivAt_cosh t).const_mul 32))
    exact h.congr_deriv (by ring)
  have hm4 : MonotoneOn
      (fun u : ℝ => 360 * u ^ 2 - (32 * Real.cosh (2 * u) - 32 * Real.cosh u)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun t _ => (hd5 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI := interior_subset ht
    rw [(hd5 t).deriv]
    have h0 := hm5 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
    norm_num [Real.sinh_zero] at h0
    linarith only [h0]
  have hd4 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => 120 * u ^ 3 - (16 * Real.sinh (2 * u) - 32 * Real.sinh u))
      (360 * t ^ 2 - (32 * Real.cosh (2 * t) - 32 * Real.cosh t)) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((hasDerivAt_pow 3 t).const_mul 120).fun_sub
      ((((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 16).fun_sub
        ((Real.hasDerivAt_sinh t).const_mul 32))
    exact h.congr_deriv (by ring)
  have hm3 : MonotoneOn
      (fun u : ℝ => 120 * u ^ 3 - (16 * Real.sinh (2 * u) - 32 * Real.sinh u)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun t _ => (hd4 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI := interior_subset ht
    rw [(hd4 t).deriv]
    have h0 := hm4 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
    norm_num [Real.cosh_zero] at h0
    linarith only [h0]
  have hd3 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => 30 * u ^ 4 - (8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24))
      (120 * t ^ 3 - (16 * Real.sinh (2 * t) - 32 * Real.sinh t)) t := by
    intro t
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((hasDerivAt_pow 4 t).const_mul 30).fun_sub
      (((((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 8).fun_sub
        ((Real.hasDerivAt_cosh t).const_mul 32)).add_const 24)
    exact h.congr_deriv (by ring)
  have hm2 : MonotoneOn
      (fun u : ℝ => 30 * u ^ 4 - (8 * Real.cosh (2 * u) - 32 * Real.cosh u + 24)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun t _ => (hd3 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI := interior_subset ht
    rw [(hd3 t).deriv]
    have h0 := hm3 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
    norm_num [Real.sinh_zero] at h0
    linarith only [h0]
  have hd2 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => 6 * u ^ 5 - primeDefectDeriv u)
      (30 * t ^ 4 - (8 * Real.cosh (2 * t) - 32 * Real.cosh t + 24)) t := by
    intro t
    unfold primeDefectDeriv
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((hasDerivAt_pow 5 t).const_mul 6).fun_sub
      (((((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 4).fun_sub
        ((Real.hasDerivAt_sinh t).const_mul 32)).fun_add ((hasDerivAt_id t).const_mul 24))
    exact h.congr_deriv (by ring)
  have hm1 : MonotoneOn (fun u : ℝ => 6 * u ^ 5 - primeDefectDeriv u) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by unfold primeDefectDeriv; fun_prop)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI := interior_subset ht
    rw [(hd2 t).deriv]
    have h0 := hm2 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
    norm_num [Real.cosh_zero] at h0
    linarith only [h0]
  have hd1 : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => u ^ 6 - primeDefectProfile u)
      (6 * t ^ 5 - primeDefectDeriv t) t := by
    intro t
    have h := (hasDerivAt_pow 6 t).fun_sub (hasDerivAt_primeDefectProfile t)
    exact h.congr_deriv (by ring)
  have hm0 : MonotoneOn (fun u : ℝ => u ^ 6 - primeDefectProfile u) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by unfold primeDefectProfile; fun_prop)
      (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI := interior_subset ht
    rw [(hd1 t).deriv]
    have h0 := hm1 (Set.left_mem_Icc.mpr zero_le_one) htI htI.1
    unfold primeDefectDeriv at h0 ⊢
    norm_num [Real.sinh_zero] at h0
    linarith only [h0]
  have h0 := hm0 (Set.left_mem_Icc.mpr zero_le_one) ⟨hv0, hv1⟩ hv0
  unfold primeDefectProfile at h0 ⊢
  norm_num [Real.cosh_zero] at h0
  linarith only [h0]

/-- Factorial product inequality `|s|! · ∏_{i ∈ s} f(i) ≤ (∑_{i ∈ s} f(i))^{|s|}` for `f ≥ 0`. -/
private lemma factorial_mul_prod_le_sum_pow {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (s.card.factorial : ℝ) * ∏ i ∈ s, f i ≤ (∑ i ∈ s, f i) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [card_insert_of_notMem ha, Nat.factorial_succ, prod_insert ha, sum_insert ha]
      have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
      have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
      have hsum_nn : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
      have ih' := ih hfs
      have hbinom : ((s.card + 1 : ℕ) : ℝ) * f a * (∑ i ∈ s, f i) ^ s.card ≤
          (f a + ∑ i ∈ s, f i) ^ (s.card + 1) := by
        rw [add_pow]
        have hmem : 1 ∈ Finset.range (s.card + 1 + 1) := Finset.mem_range.mpr (by omega)
        have hterm : ((s.card + 1 : ℕ) : ℝ) * f a * (∑ i ∈ s, f i) ^ s.card =
            f a ^ 1 * (∑ i ∈ s, f i) ^ (s.card + 1 - 1) *
              ((Nat.choose (s.card + 1) 1 : ℕ) : ℝ) := by
          rw [Nat.add_sub_cancel, pow_one, Nat.choose_one_right]
          ring
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun m : ℕ => f a ^ m * (∑ i ∈ s, f i) ^ (s.card + 1 - m) *
            ((Nat.choose (s.card + 1) m : ℕ) : ℝ))
          (fun _ _ => by positivity) hmem
      push_cast
      calc
        ((s.card : ℝ) + 1) * (s.card.factorial : ℝ) * (f a * ∏ i ∈ s, f i)
          = ((s.card : ℝ) + 1) * f a * ((s.card.factorial : ℝ) * ∏ i ∈ s, f i) := by ring
        _ ≤ ((s.card : ℝ) + 1) * f a * (∑ i ∈ s, f i) ^ s.card :=
            mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = ((s.card + 1 : ℕ) : ℝ) * f a * (∑ i ∈ s, f i) ^ s.card := by push_cast; ring
        _ ≤ (f a + ∑ i ∈ s, f i) ^ (s.card + 1) := hbinom

private lemma sum_log_primeFactors_le {k N : ℕ} (hsq : Squarefree k) (hk : k ≤ N) :
    ∑ p ∈ k.primeFactors, Real.log p ≤ Real.log N := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hsq.ne_zero
  have hprod : ∏ p ∈ k.primeFactors, (p : ℝ) = (k : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hlog : ∑ p ∈ k.primeFactors, Real.log p = Real.log k := by
    rw [← hprod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hlog]
  exact Real.log_le_log (by exact_mod_cast hk_pos) (by exact_mod_cast hk)

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
      have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
      have hsum_nn : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
      have ih' := ih hfs
      nlinarith only [ih', hfa, hsum_nn]

private lemma composite_oddDampedSource_prod_le {a b N : ℕ} (hma : moebius a = -1)
    (hmb : moebius b = -1) (haN : a ≤ N) (hbN : b ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    (hεN : ε * Real.log N ≤ 1) :
    oddDampedSource ε a * oddDampedSource ε b ≤
      (3 * ε * Real.log N) ^ (a.primeFactors.card + b.primeFactors.card) /
        ((a.primeFactors.card + b.primeFactors.card).factorial : ℝ) := by
  rcases moebius_neg_one_primeFactors hma with ⟨hsq_a, hne1_a, _, _, _⟩
  rcases moebius_neg_one_primeFactors hmb with ⟨hsq_b, hne1_b, _, _, _⟩
  rw [oddDampedSource_eq_negativeMoebius, if_pos hma, oddDampedSource_eq_negativeMoebius,
    if_pos hmb, symmetricDampedSource_eq_prod_sinh, if_pos ⟨hsq_a, hne1_a⟩,
    symmetricDampedSource_eq_prod_sinh, if_pos ⟨hsq_b, hne1_b⟩]
  have hlog_a := sum_log_primeFactors_le hsq_a haN
  have hlog_b := sum_log_primeFactors_le hsq_b hbN
  have hpa : ∏ p ∈ a.primeFactors, (2 * Real.sinh (ε * Real.log p / 2)) ≤
      ∏ p ∈ a.primeFactors, ((3 / 2 : ℝ) * ε * Real.log p) := by
    refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      exact mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (by positivity))
    · have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      have hle_sum : Real.log p ≤ Real.log N :=
        (single_le_sum (fun q hq => Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)) hp).trans hlog_a
      have hx_half : ε * Real.log p / 2 ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hle_sum hε0.le
        linarith only [this, hεN]
      calc
        2 * Real.sinh (ε * Real.log p / 2)
          ≤ 3 * (ε * Real.log p / 2) := two_mul_sinh_le_three_mul (by positivity) hx_half
        _ = (3 / 2 : ℝ) * ε * Real.log p := by ring
  have hpb : ∏ p ∈ b.primeFactors, (2 * Real.sinh (ε * Real.log p / 2)) ≤
      ∏ p ∈ b.primeFactors, ((3 / 2 : ℝ) * ε * Real.log p) := by
    refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      exact mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (by positivity))
    · have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      have hle_sum : Real.log p ≤ Real.log N :=
        (single_le_sum (fun q hq => Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)) hp).trans hlog_b
      have hx_half : ε * Real.log p / 2 ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hle_sum hε0.le
        linarith only [this, hεN]
      calc
        2 * Real.sinh (ε * Real.log p / 2)
          ≤ 3 * (ε * Real.log p / 2) := two_mul_sinh_le_three_mul (by positivity) hx_half
        _ = (3 / 2 : ℝ) * ε * Real.log p := by ring
  let U : Finset (ℕ ⊕ ℕ) :=
    (a.primeFactors.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      (b.primeFactors.map ⟨Sum.inr, Sum.inr_injective⟩)
  have hdisj : Disjoint (a.primeFactors.map ⟨Sum.inl, Sum.inl_injective⟩)
      (b.primeFactors.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨p, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨q, _, hEq⟩
    cases hEq
  have hcardU : U.card = a.primeFactors.card + b.primeFactors.card := by
    rw [card_union_of_disjoint hdisj, card_map, card_map]
  let g : ℕ ⊕ ℕ → ℝ := Sum.elim (fun p => (3 / 2 : ℝ) * ε * Real.log p)
    (fun q => (3 / 2 : ℝ) * ε * Real.log q)
  have hg_nn : ∀ x ∈ U, 0 ≤ g x := by
    intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_map.mp hx1 with ⟨p, hp, rfl⟩
      have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      dsimp [g]; positivity
    · rcases Finset.mem_map.mp hx2 with ⟨q, hq, rfl⟩
      have hlq : 0 ≤ Real.log q := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)
      dsimp [g]; positivity
  have hprodU : ∏ x ∈ U, g x =
      (∏ p ∈ a.primeFactors, ((3 / 2 : ℝ) * ε * Real.log p)) *
        (∏ q ∈ b.primeFactors, ((3 / 2 : ℝ) * ε * Real.log q)) := by
    rw [prod_union hdisj, prod_map, prod_map]
    rfl
  have hsumU : ∑ x ∈ U, g x ≤ 3 * ε * Real.log N := by
    rw [sum_union hdisj, sum_map, sum_map]
    dsimp [g]
    simp_rw [← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hlog_a (by positivity : (0 : ℝ) ≤ (3 / 2) * ε)
    have h2 := mul_le_mul_of_nonneg_left hlog_b (by positivity : (0 : ℝ) ≤ (3 / 2) * ε)
    linarith only [h1, h2]
  have hfact := factorial_mul_prod_le_sum_pow U g hg_nn
  rw [hcardU, hprodU] at hfact
  have hpow_le : (∑ x ∈ U, g x) ^ (a.primeFactors.card + b.primeFactors.card) ≤
      (3 * ε * Real.log N) ^ (a.primeFactors.card + b.primeFactors.card) :=
    pow_le_pow_left₀ (sum_nonneg hg_nn) hsumU _
  have hfac_pos : (0 : ℝ) < ((a.primeFactors.card + b.primeFactors.card).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hprod_le :
      (∏ p ∈ a.primeFactors, (2 * Real.sinh (ε * Real.log p / 2))) *
          (∏ p ∈ b.primeFactors, (2 * Real.sinh (ε * Real.log p / 2))) ≤
        (∏ p ∈ a.primeFactors, ((3 / 2 : ℝ) * ε * Real.log p)) *
          (∏ p ∈ b.primeFactors, ((3 / 2 : ℝ) * ε * Real.log p)) :=
    mul_le_mul hpa hpb
      (prod_nonneg fun p hp => mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (div_nonneg
        (mul_nonneg hε0.le (Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))) zero_le_two)))
      (prod_nonneg fun p hp => mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
  exact hprod_le.trans ((le_div_iff₀ hfac_pos).mpr (by rw [mul_comm]; exact hfact.trans hpow_le))

private lemma composite_dampingDoubling_prod_le {a b N : ℕ} (hma : moebius a = -1)
    (hmb : moebius b = -1) (haN : a ≤ N) (hbN : b ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    (hεN : ε * Real.log N ≤ 1) :
    dampingDoublingMultiplier ε a * dampingDoublingMultiplier ε b ≤
      (2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) *
        Real.exp ((ε * Real.log N) ^ 2) := by
  rcases moebius_neg_one_primeFactors hma with ⟨hsq_a, _, _, _, _⟩
  rcases moebius_neg_one_primeFactors hmb with ⟨hsq_b, _, _, _, _⟩
  have hlog_a := sum_log_primeFactors_le hsq_a haN
  have hlog_b := sum_log_primeFactors_le hsq_b hbN
  have hda : dampingDoublingMultiplier ε a ≤
      (2 : ℝ) ^ a.primeFactors.card * Real.exp ((ε * Real.log N / 2) ^ 2) := by
    unfold dampingDoublingMultiplier
    rw [prod_mul_distrib, prod_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpa : ∏ p ∈ a.primeFactors, Real.cosh (ε * Real.log p / 2) ≤
        ∏ p ∈ a.primeFactors, Real.exp ((ε * Real.log p / 2) ^ 2) := by
      refine prod_le_prod (fun _ _ => (Real.cosh_pos _).le) fun p hp => ?_
      have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      have hle_sum : Real.log p ≤ Real.log N :=
        (single_le_sum (fun q hq => Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)) hp).trans hlog_a
      have hx_half : ε * Real.log p / 2 ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hle_sum hε0.le
        linarith only [this, hεN]
      exact cosh_le_exp_sq (by positivity) hx_half
    refine hpa.trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ((sum_sq_le_sq_sum _ _ fun p hp => ?_).trans ?_)
    · have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      positivity
    · have hsum_le : ∑ p ∈ a.primeFactors, (ε * Real.log p / 2) ≤ ε * Real.log N / 2 := by
        have : ∑ p ∈ a.primeFactors, (ε * Real.log p / 2) =
            (ε / 2) * ∑ p ∈ a.primeFactors, Real.log p := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        rw [this]
        have hm := mul_le_mul_of_nonneg_left hlog_a (by positivity : (0 : ℝ) ≤ ε / 2)
        linarith only [hm]
      exact pow_le_pow_left₀ (sum_nonneg fun p hp => div_nonneg (mul_nonneg hε0.le
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
        zero_le_two) hsum_le 2
  have hdb : dampingDoublingMultiplier ε b ≤
      (2 : ℝ) ^ b.primeFactors.card * Real.exp ((ε * Real.log N / 2) ^ 2) := by
    unfold dampingDoublingMultiplier
    rw [prod_mul_distrib, prod_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpb : ∏ p ∈ b.primeFactors, Real.cosh (ε * Real.log p / 2) ≤
        ∏ p ∈ b.primeFactors, Real.exp ((ε * Real.log p / 2) ^ 2) := by
      refine prod_le_prod (fun _ _ => (Real.cosh_pos _).le) fun p hp => ?_
      have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      have hle_sum : Real.log p ≤ Real.log N :=
        (single_le_sum (fun q hq => Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)) hp).trans hlog_b
      have hx_half : ε * Real.log p / 2 ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hle_sum hε0.le
        linarith only [this, hεN]
      exact cosh_le_exp_sq (by positivity) hx_half
    refine hpb.trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ((sum_sq_le_sq_sum _ _ fun p hp => ?_).trans ?_)
    · have hlp : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      positivity
    · have hsum_le : ∑ p ∈ b.primeFactors, (ε * Real.log p / 2) ≤ ε * Real.log N / 2 := by
        have : ∑ p ∈ b.primeFactors, (ε * Real.log p / 2) =
            (ε / 2) * ∑ p ∈ b.primeFactors, Real.log p := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        rw [this]
        have hm := mul_le_mul_of_nonneg_left hlog_b (by positivity : (0 : ℝ) ≤ ε / 2)
        linarith only [hm]
      exact pow_le_pow_left₀ (sum_nonneg fun p hp => div_nonneg (mul_nonneg hε0.le
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
        zero_le_two) hsum_le 2
  have hDb_nn : 0 ≤ dampingDoublingMultiplier ε b :=
    ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b.primeFactors.card).trans
      (primeFactorPower_le_dampingDoublingMultiplier ε b))
  calc
    dampingDoublingMultiplier ε a * dampingDoublingMultiplier ε b
      ≤ ((2 : ℝ) ^ a.primeFactors.card * Real.exp ((ε * Real.log N / 2) ^ 2)) *
          ((2 : ℝ) ^ b.primeFactors.card * Real.exp ((ε * Real.log N / 2) ^ 2)) :=
        mul_le_mul hda hdb hDb_nn (by positivity)
    _ = ((2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) *
          (Real.exp ((ε * Real.log N / 2) ^ 2) * Real.exp ((ε * Real.log N / 2) ^ 2)) := by ring
    _ = (2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) *
          Real.exp (2 * (ε * Real.log N / 2) ^ 2) := by
        rw [← pow_add, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) *
          Real.exp ((ε * Real.log N) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hnn : 0 ≤ (ε * Real.log N) ^ 2 := sq_nonneg _
        linarith only [hnn]

private lemma three_pow_le_four_mul_factorial {m : ℕ} (hm : 4 ≤ m) :
    (3 : ℝ) ^ m ≤ 4 * (m.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (4 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [this]
      calc
        (3 : ℝ) ^ k * 3 ≤ (4 * (k.factorial : ℝ)) * ((k : ℝ) + 1) :=
          mul_le_mul ih hk3 (by norm_num) (by positivity)
        _ = 4 * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring

private lemma six_pow_le_65_mul_factorial {m : ℕ} (hm : 6 ≤ m) :
    (6 : ℝ) ^ m ≤ 65 * (m.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hk6 : (6 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (6 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [this]
      calc
        (6 : ℝ) ^ k * 6 ≤ (65 * (k.factorial : ℝ)) * ((k : ℝ) + 1) :=
          mul_le_mul ih hk6 (by norm_num) (by positivity)
        _ = 65 * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring

private lemma pow_le_pow_of_le_one_local {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {n m : ℕ} (hnm : n ≤ m) :
    x ^ m ≤ x ^ n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hx0 k) hx1).trans ih

/-- **Explicit `N`-uniform one-scale error bound.** For `N ≥ 3` and `0 < ε ≤ 1 / log N`,
`0 ≤ O_N(ε) / ε² - G(N) ≤ 4 N (log N)⁴ ε²`. -/
theorem oddDampedReflectionOverlap_div_sq_sub_le {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ 1 / Real.log N) :
    0 ≤ oddDampedReflectionOverlap N ε / ε ^ 2 - primePairWeight N ∧
      oddDampedReflectionOverlap N ε / ε ^ 2 - primePairWeight N ≤
        4 * (N : ℝ) * Real.log N ^ 4 * ε ^ 2 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log N := Real.log_pos hN1
  have hε_log : ε * Real.log N ≤ 1 := (le_div_iff₀ hlog_pos).mp hεN
  refine ⟨?_, ?_⟩
  · have hmaj := primePairWeight_mul_sq_le_oddDampedReflectionOverlap N ε
    have hmaj' : primePairWeight N * ε ^ 2 ≤ oddDampedReflectionOverlap N ε := by
      linarith only [hmaj]
    have hdiv := (le_div_iff₀ (sq_pos_of_pos hε0)).mpr hmaj'
    linarith only [hdiv]
  · have hsplit :
        oddDampedReflectionOverlap N ε / ε ^ 2 - primePairWeight N =
          ∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
            (oddDampedSource ε p.1 * oddDampedSource ε p.2 / ε ^ 2 -
              primeLogWeight p.1 * primeLogWeight p.2) := by
      simp only [oddDampedReflectionOverlap, primePairWeight, additivePairWeight, sum_div,
        ← sum_sub_distrib]
      rw [← sum_filter_add_sum_filter_not (antidiagonal N)
        (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)]
      have hzero_edge :
          ∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)),
              (oddDampedSource ε p.1 * oddDampedSource ε p.2 / ε ^ 2 -
                primeLogWeight p.1 * primeLogWeight p.2) = 0 := by
        refine sum_eq_zero fun p hp => ?_
        have hnot := (mem_filter.mp hp).2
        have ho0 : oddDampedSource ε 0 = 0 := by
          simp [oddDampedSource_eq_negativeMoebius]
        have hp0 : primeLogWeight 0 = 0 := by simp [primeLogWeight]
        by_cases h1 : p.1 = 0
        · rw [h1, ho0, hp0, zero_mul, zero_div, zero_mul, sub_self]
        · have h2 : p.2 = 0 := by tauto
          rw [h2, ho0, hp0, mul_zero, zero_div, mul_zero, sub_self]
      rw [hzero_edge, add_zero]
    rw [hsplit]
    have hpair : ∀ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
        oddDampedSource ε p.1 * oddDampedSource ε p.2 / ε ^ 2 -
            primeLogWeight p.1 * primeLogWeight p.2 ≤
          4 * Real.log N ^ 4 * ε ^ 2 := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hanti, _hp1_ne, _hp2_ne⟩
      have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hanti
      have hp1_le : p.1 ≤ N := by omega
      have hp2_le : p.2 ≤ N := by omega
      by_cases hab : p.1.Prime ∧ p.2.Prime
      · rcases hab with ⟨ha, hb⟩
        have hsrc : ∀ (q : ℕ), q.Prime →
            oddDampedSource ε q = 2 * Real.sinh (ε * Real.log q / 2) := fun q hq => by
          rw [oddDampedSource_eq_negativeMoebius, if_pos (moebius_apply_prime hq),
            symmetricDampedSource_eq_prod_sinh, if_pos ⟨hq.squarefree, hq.ne_one⟩,
            hq.primeFactors, prod_singleton]
        rw [hsrc p.1 ha, hsrc p.2 hb, primeLogWeight, if_pos ha, primeLogWeight, if_pos hb]
        set u_plus : ℝ := ((Real.log p.1 + Real.log p.2) / 2) * ε
        set u_minus : ℝ := (|Real.log p.1 - Real.log p.2| / 2) * ε
        have hrew :
            (2 * Real.sinh (ε * Real.log p.1 / 2)) *
                (2 * Real.sinh (ε * Real.log p.2 / 2)) / ε ^ 2 -
              Real.log p.1 * Real.log p.2 =
            ((2 * Real.cosh u_plus - 2 - u_plus ^ 2) -
              (2 * Real.cosh u_minus - 2 - u_minus ^ 2)) / ε ^ 2 := by
          have h1 : (2 * Real.sinh (ε * Real.log p.1 / 2)) *
              (2 * Real.sinh (ε * Real.log p.2 / 2)) =
              2 * (Real.cosh u_plus - Real.cosh u_minus) := by
            have habs_cosh : Real.cosh u_minus =
                Real.cosh (((Real.log p.1 - Real.log p.2) / 2) * ε) := by
              dsimp only [u_minus]
              rcases abs_choice (Real.log p.1 - Real.log p.2) with h | h
              · rw [h]
              · rw [h, neg_div, neg_mul, Real.cosh_neg]
            rw [habs_cosh]
            calc
              (2 * Real.sinh (ε * Real.log p.1 / 2)) * (2 * Real.sinh (ε * Real.log p.2 / 2))
                = 2 * (2 * Real.sinh (ε * Real.log p.1 / 2) *
                    Real.sinh (ε * Real.log p.2 / 2)) := by ring
              _ = 2 * (Real.cosh (ε * Real.log p.1 / 2 + ε * Real.log p.2 / 2) -
                    Real.cosh (ε * Real.log p.1 / 2 - ε * Real.log p.2 / 2)) := by
                  rw [two_mul_sinh_mul_sinh]
              _ = _ := by
                  dsimp only [u_plus]
                  congr 2 <;> (congr 1; ring)
          have hsq_abs : u_minus ^ 2 = (((Real.log p.1 - Real.log p.2) / 2) * ε) ^ 2 := by
            dsimp only [u_minus]
            rw [mul_pow, div_pow, sq_abs]
            ring
          rw [h1, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 hε0.ne'),
            add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hε0.ne'), hsq_abs]
          dsimp only [u_plus]
          ring
        rw [hrew]
        have hla : 0 ≤ Real.log p.1 := Real.log_nonneg (by exact_mod_cast ha.one_le)
        have hlb : 0 ≤ Real.log p.2 := Real.log_nonneg (by exact_mod_cast hb.one_le)
        have hlaN : Real.log p.1 ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast ha.pos) (by exact_mod_cast hp1_le)
        have hlbN : Real.log p.2 ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hb.pos) (by exact_mod_cast hp2_le)
        have hup0 : 0 ≤ u_plus := by dsimp only [u_plus]; positivity
        have hup_le : u_plus ≤ ε * Real.log N := by
          dsimp only [u_plus]
          have havg : (Real.log p.1 + Real.log p.2) / 2 ≤ Real.log N := by
            linarith only [hlaN, hlbN]
          calc
            ((Real.log p.1 + Real.log p.2) / 2) * ε
              ≤ Real.log N * ε := mul_le_mul_of_nonneg_right havg hε0.le
            _ = ε * Real.log N := mul_comm _ _
        have hum0 : 0 ≤ u_minus := by dsimp only [u_minus]; positivity
        have hum_le : u_minus ≤ 1 := by
          have habs : |Real.log p.1 - Real.log p.2| ≤ Real.log p.1 + Real.log p.2 := by
            rw [abs_le]; constructor <;> linarith only [hla, hlb]
          have h1 : u_minus ≤ u_plus := by
            dsimp only [u_minus, u_plus]
            exact mul_le_mul_of_nonneg_right (by linarith only [habs]) hε0.le
          exact h1.trans (hup_le.trans hε_log)
        have hb_plus := (oneScaleDefect_bounds hup0 (hup_le.trans hε_log)).2
        have hb_minus := (oneScaleDefect_bounds hum0 hum_le).1
        calc
          ((2 * Real.cosh u_plus - 2 - u_plus ^ 2) -
              (2 * Real.cosh u_minus - 2 - u_minus ^ 2)) / ε ^ 2
            ≤ u_plus ^ 4 / ε ^ 2 :=
              div_le_div_of_nonneg_right (by linarith only [hb_plus, hb_minus]) (sq_nonneg ε)
          _ ≤ (ε * Real.log N) ^ 4 / ε ^ 2 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hup0 hup_le 4) (sq_nonneg ε)
          _ = Real.log N ^ 4 * ε ^ 2 := by
              calc
                (ε * Real.log N) ^ 4 / ε ^ 2
                  = (ε ^ 2 / ε ^ 2) * (Real.log N ^ 4 * ε ^ 2) := by ring
                _ = Real.log N ^ 4 * ε ^ 2 := by rw [div_self (pow_ne_zero 2 hε0.ne'), one_mul]
          _ ≤ 4 * Real.log N ^ 4 * ε ^ 2 := by
              have hnn : 0 ≤ Real.log N ^ 4 * ε ^ 2 := by positivity
              linarith only [hnn]
      · have hplw0 : primeLogWeight p.1 * primeLogWeight p.2 = 0 := by
          by_cases hap : p.1.Prime
          · have hbp : ¬ p.2.Prime := fun h => hab ⟨hap, h⟩
            simp only [primeLogWeight, if_neg hbp, mul_zero]
          · simp only [primeLogWeight, if_neg hap, zero_mul]
        rw [hplw0, sub_zero]
        by_cases hmoeb : moebius p.1 = -1 ∧ moebius p.2 = -1
        · rcases hmoeb with ⟨hma, hmb⟩
          have hm4 := (composite_odd_pair_card hab hma hmb).2
          have hprod := composite_oddDampedSource_prod_le hma hmb hp1_le hp2_le hε0 hε_log
          set m := p.1.primeFactors.card + p.2.primeFactors.card
          have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have hpow_m : (ε * Real.log N) ^ m ≤ (ε * Real.log N) ^ 4 :=
            pow_le_pow_of_le_one_local (by positivity) hε_log hm4
          have h3m := (div_le_iff₀ hfac_pos).mpr (three_pow_le_four_mul_factorial hm4)
          have hnum :
              (3 * ε * Real.log N) ^ m / (m.factorial : ℝ) ≤ 4 * (ε * Real.log N) ^ 4 := by
            calc
              (3 * ε * Real.log N) ^ m / (m.factorial : ℝ)
                = ((3 : ℝ) ^ m / (m.factorial : ℝ)) * (ε * Real.log N) ^ m := by
                  rw [show 3 * ε * Real.log N = 3 * (ε * Real.log N) by ring, mul_pow,
                    mul_div_right_comm]
              _ ≤ 4 * (ε * Real.log N) ^ 4 :=
                  mul_le_mul h3m hpow_m (by positivity) (by norm_num)
          calc
            oddDampedSource ε p.1 * oddDampedSource ε p.2 / ε ^ 2
              ≤ (4 * (ε * Real.log N) ^ 4) / ε ^ 2 :=
                div_le_div_of_nonneg_right (hprod.trans hnum) (sq_nonneg ε)
            _ = 4 * Real.log N ^ 4 * ε ^ 2 := by
                calc
                  (4 * (ε * Real.log N) ^ 4) / ε ^ 2
                    = (ε ^ 2 / ε ^ 2) * (4 * Real.log N ^ 4 * ε ^ 2) := by ring
                  _ = 4 * Real.log N ^ 4 * ε ^ 2 := by rw [div_self (pow_ne_zero 2 hε0.ne'), one_mul]
        · have hsrc0 : oddDampedSource ε p.1 * oddDampedSource ε p.2 = 0 := by
            by_cases hma : moebius p.1 = -1
            · have hmb : moebius p.2 ≠ -1 := fun h => hmoeb ⟨hma, h⟩
              rw [oddDampedSource_eq_negativeMoebius ε p.2, if_neg hmb, mul_zero]
            · rw [oddDampedSource_eq_negativeMoebius ε p.1, if_neg hma, zero_mul]
          rw [hsrc0, zero_div]
          positivity
    have hcard_le : (((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card : ℝ) ≤
        (N : ℝ) := by
      have hinj : ∀ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
          p.1 ∈ Finset.Icc 1 (N - 1) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hanti, hp1, hp2⟩
        have hsum := mem_antidiagonal.mp hanti
        rw [Finset.mem_Icc]
        omega
      have hcard_nat :
          ((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card ≤
            (Finset.Icc 1 (N - 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst hinj ?_
        intro p₁ hp₁ p₂ hp₂ hf
        have hs₁ := mem_antidiagonal.mp (mem_filter.mp hp₁).1
        have hs₂ := mem_antidiagonal.mp (mem_filter.mp hp₂).1
        ext
        · exact hf
        · omega
      rw [Nat.card_Icc] at hcard_nat
      have hnat : ((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card ≤ N :=
        hcard_nat.trans (by omega)
      exact_mod_cast hnat
    calc
      ∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
          (oddDampedSource ε p.1 * oddDampedSource ε p.2 / ε ^ 2 -
            primeLogWeight p.1 * primeLogWeight p.2)
        ≤ ∑ _p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
            (4 * Real.log N ^ 4 * ε ^ 2) := sum_le_sum hpair
      _ = (((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card : ℝ) *
            (4 * Real.log N ^ 4 * ε ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (4 * Real.log N ^ 4 * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (N : ℝ) * Real.log N ^ 4 * ε ^ 2 := by ring

/-- **Explicit `N`-uniform fourth-order two-scale extraction bound.** For `N ≥ 3` and
`0 < ε ≤ 1 / log N`, `0 ≤ G(N) - L_N(ε) ≤ 17 N (log N)⁶ ε⁴`. -/
theorem primePairWeight_sub_oddDampedExtractionMinorant_le {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ 1 / Real.log N) :
    0 ≤ primePairWeight N - oddDampedExtractionMinorant N ε ∧
      primePairWeight N - oddDampedExtractionMinorant N ε ≤
        17 * (N : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log N := Real.log_pos hN1
  have hε_log : ε * Real.log N ≤ 1 := (le_div_iff₀ hlog_pos).mp hεN
  refine ⟨sub_nonneg.mpr (oddDampedExtractionMinorant_le N ε), ?_⟩
  have hsplit :
      primePairWeight N - oddDampedExtractionMinorant N ε =
        ∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
          (primeLogWeight p.1 * primeLogWeight p.2 -
            (16 * (oddDampedSource ε p.1 * oddDampedSource ε p.2) -
              oddDampedSource (2 * ε) p.1 * oddDampedSource (2 * ε) p.2) / (12 * ε ^ 2)) := by
    simp only [primePairWeight, oddDampedExtractionMinorant, oddDampedDyadicDefect,
      oddDampedReflectionOverlap, additivePairWeight, mul_sum, ← sum_sub_distrib, sum_div]
    rw [← sum_filter_add_sum_filter_not (antidiagonal N)
      (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)]
    have hzero_edge :
        ∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)),
            (primeLogWeight p.1 * primeLogWeight p.2 -
              (16 * (oddDampedSource ε p.1 * oddDampedSource ε p.2) -
                oddDampedSource (2 * ε) p.1 * oddDampedSource (2 * ε) p.2) / (12 * ε ^ 2)) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hnot := (mem_filter.mp hp).2
      have ho0 : ∀ t : ℝ, oddDampedSource t 0 = 0 := fun t => by
        simp [oddDampedSource_eq_negativeMoebius]
      have hp0 : primeLogWeight 0 = 0 := by simp [primeLogWeight]
      by_cases h1 : p.1 = 0
      · rw [h1, hp0, ho0 ε, ho0 (2 * ε)]
        ring
      · have h2 : p.2 = 0 := by tauto
        rw [h2, hp0, ho0 ε, ho0 (2 * ε)]
        ring
    rw [hzero_edge, add_zero]
  rw [hsplit]
  have hpair : ∀ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
      primeLogWeight p.1 * primeLogWeight p.2 -
          (16 * (oddDampedSource ε p.1 * oddDampedSource ε p.2) -
            oddDampedSource (2 * ε) p.1 * oddDampedSource (2 * ε) p.2) / (12 * ε ^ 2) ≤
        17 * Real.log N ^ 6 * ε ^ 4 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hanti, _hp1_ne, _hp2_ne⟩
    have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hanti
    have hp1_le : p.1 ≤ N := by omega
    have hp2_le : p.2 ≤ N := by omega
    by_cases hab : p.1.Prime ∧ p.2.Prime
    · rcases hab with ⟨ha, hb⟩
      rw [prime_pair_defect_eq_profile ha hb hε0.ne']
      have hla : 0 ≤ Real.log p.1 := Real.log_nonneg (by exact_mod_cast ha.one_le)
      have hlb : 0 ≤ Real.log p.2 := Real.log_nonneg (by exact_mod_cast hb.one_le)
      have hlaN : Real.log p.1 ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast ha.pos) (by exact_mod_cast hp1_le)
      have hlbN : Real.log p.2 ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast hb.pos) (by exact_mod_cast hp2_le)
      have hup0 : 0 ≤ ((Real.log p.1 + Real.log p.2) / 2) * ε := by positivity
      have hup_le : ((Real.log p.1 + Real.log p.2) / 2) * ε ≤ ε * Real.log N := by
        have havg : (Real.log p.1 + Real.log p.2) / 2 ≤ Real.log N := by
          linarith only [hlaN, hlbN]
        calc
          ((Real.log p.1 + Real.log p.2) / 2) * ε
            ≤ Real.log N * ε := mul_le_mul_of_nonneg_right havg hε0.le
          _ = ε * Real.log N := mul_comm _ _
      have hH_plus := primeDefectProfile_le_pow_six hup0 (hup_le.trans hε_log)
      have hH_minus := primeDefectProfile_nonneg ((|Real.log p.1 - Real.log p.2| / 2) * ε)
      calc
        (primeDefectProfile (((Real.log p.1 + Real.log p.2) / 2) * ε) -
            primeDefectProfile ((|Real.log p.1 - Real.log p.2| / 2) * ε)) / (12 * ε ^ 2)
          ≤ (((Real.log p.1 + Real.log p.2) / 2) * ε) ^ 6 / (12 * ε ^ 2) :=
            div_le_div_of_nonneg_right (by linarith only [hH_plus, hH_minus]) (by positivity)
        _ ≤ (ε * Real.log N) ^ 6 / (12 * ε ^ 2) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hup0 hup_le 6) (by positivity)
        _ = (1 / 12 : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
            calc
              (ε * Real.log N) ^ 6 / (12 * ε ^ 2)
                = ((12 * ε ^ 2) / (12 * ε ^ 2)) * ((1 / 12 : ℝ) * Real.log N ^ 6 * ε ^ 4) := by
                  ring
              _ = (1 / 12 : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
                  rw [div_self (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε0.ne')), one_mul]
        _ ≤ 17 * Real.log N ^ 6 * ε ^ 4 := by
            have hnn : 0 ≤ Real.log N ^ 6 * ε ^ 4 := by positivity
            linarith only [hnn]
    · have hplw0 : primeLogWeight p.1 * primeLogWeight p.2 = 0 := by
        by_cases hap : p.1.Prime
        · have hbp : ¬ p.2.Prime := fun h => hab ⟨hap, h⟩
          simp only [primeLogWeight, if_neg hbp, mul_zero]
        · simp only [primeLogWeight, if_neg hap, zero_mul]
      by_cases hmoeb : moebius p.1 = -1 ∧ moebius p.2 = -1
      · rcases hmoeb with ⟨hma, hmb⟩
        have hrew :
            primeLogWeight p.1 * primeLogWeight p.2 -
                (16 * (oddDampedSource ε p.1 * oddDampedSource ε p.2) -
                  oddDampedSource (2 * ε) p.1 * oddDampedSource (2 * ε) p.2) / (12 * ε ^ 2) =
              ((dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                (oddDampedSource ε p.1 * oddDampedSource ε p.2)) / (12 * ε ^ 2) := by
          rw [hplw0, oddDampedSource_two_mul, oddDampedSource_two_mul]
          ring
        rw [hrew]
        have hprod := composite_oddDampedSource_prod_le hma hmb hp1_le hp2_le hε0 hε_log
        have hdoub := composite_dampingDoubling_prod_le hma hmb hp1_le hp2_le hε0 hε_log
        have hsrc_nn : 0 ≤ oddDampedSource ε p.1 * oddDampedSource ε p.2 :=
          mul_nonneg (oddDampedSource_nonneg ⟨ε, hε0.le⟩ p.1)
            (oddDampedSource_nonneg ⟨ε, hε0.le⟩ p.2)
        set m := p.1.primeFactors.card + p.2.primeFactors.card
        rcases (composite_odd_pair_card hab hma hmb).1 with hm4 | hm6
        · have hD_sub :
              dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16 ≤
                48 * (ε * Real.log N) ^ 2 := by
            have hd4 : dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 ≤
                16 * Real.exp ((ε * Real.log N) ^ 2) := by
              simpa only [m, hm4, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] using hdoub
            have hexp_le := exp_sub_one_le_three_mul (sq_nonneg (ε * Real.log N))
              (by nlinarith only [hε_log, mul_nonneg hε0.le hlog_pos.le])
            linarith only [hd4, hexp_le]
          have hS4 : oddDampedSource ε p.1 * oddDampedSource ε p.2 ≤
              (27 / 8 : ℝ) * (ε * Real.log N) ^ 4 := by
            have hp4 : (3 * ε * Real.log N) ^ 4 / ((4 : ℕ).factorial : ℝ) =
                (27 / 8 : ℝ) * (ε * Real.log N) ^ 4 := by
              norm_num [Nat.factorial]
              ring
            have hprod4 : oddDampedSource ε p.1 * oddDampedSource ε p.2 ≤
                (3 * ε * Real.log N) ^ 4 / ((4 : ℕ).factorial : ℝ) := by
              simpa only [m, hm4] using hprod
            exact hprod4.trans_eq hp4
          have hnum :
              (dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                  (oddDampedSource ε p.1 * oddDampedSource ε p.2) ≤
                162 * (ε * Real.log N) ^ 6 := by
            calc
              (dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                  (oddDampedSource ε p.1 * oddDampedSource ε p.2)
                ≤ (48 * (ε * Real.log N) ^ 2) * ((27 / 8 : ℝ) * (ε * Real.log N) ^ 4) :=
                  mul_le_mul hD_sub hS4 hsrc_nn (by positivity)
              _ = 162 * (ε * Real.log N) ^ 6 := by ring
          calc
            ((dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                (oddDampedSource ε p.1 * oddDampedSource ε p.2)) / (12 * ε ^ 2)
              ≤ (162 * (ε * Real.log N) ^ 6) / (12 * ε ^ 2) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = (27 / 2 : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
                calc
                  (162 * (ε * Real.log N) ^ 6) / (12 * ε ^ 2)
                    = ((12 * ε ^ 2) / (12 * ε ^ 2)) * ((27 / 2 : ℝ) * Real.log N ^ 6 * ε ^ 4) := by
                      ring
                  _ = (27 / 2 : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
                      rw [div_self (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε0.ne')), one_mul]
            _ ≤ 17 * Real.log N ^ 6 * ε ^ 4 := by
                have hnn : 0 ≤ Real.log N ^ 6 * ε ^ 4 := by positivity
                linarith only [hnn]
        · have hD_sub :
              dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16 ≤
                3 * (2 : ℝ) ^ m := by
            have hexp1 : Real.exp ((ε * Real.log N) ^ 2) ≤ 3 := by
              have hle1 : (ε * Real.log N) ^ 2 ≤ 1 := by
                nlinarith only [hε_log, mul_nonneg hε0.le hlog_pos.le]
              exact (Real.exp_le_exp.mpr hle1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
            have hd_le : dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 ≤
                (2 : ℝ) ^ m * 3 :=
              hdoub.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
            linarith only [hd_le]
          have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have h6m := (div_le_iff₀ hfac_pos).mpr (six_pow_le_65_mul_factorial hm6)
          have hpow6 : (ε * Real.log N) ^ m ≤ (ε * Real.log N) ^ 6 :=
            pow_le_pow_of_le_one_local (by positivity) hε_log hm6
          have hnum :
              (dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                  (oddDampedSource ε p.1 * oddDampedSource ε p.2) ≤
                195 * (ε * Real.log N) ^ 6 := by
            calc
              (dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                  (oddDampedSource ε p.1 * oddDampedSource ε p.2)
                ≤ (3 * (2 : ℝ) ^ m) * ((3 * ε * Real.log N) ^ m / (m.factorial : ℝ)) :=
                  mul_le_mul hD_sub hprod hsrc_nn (by positivity)
              _ = 3 * ((6 : ℝ) ^ m / (m.factorial : ℝ)) * (ε * Real.log N) ^ m := by
                  rw [show 3 * ε * Real.log N = 3 * (ε * Real.log N) by ring, mul_pow,
                    show (3 * (2 : ℝ) ^ m) * ((3 : ℝ) ^ m * (ε * Real.log N) ^ m / (m.factorial : ℝ)) =
                      3 * (((2 : ℝ) ^ m * (3 : ℝ) ^ m) / (m.factorial : ℝ)) * (ε * Real.log N) ^ m by
                      ring,
                    ← mul_pow]
                  norm_num
              _ ≤ 3 * 65 * (ε * Real.log N) ^ 6 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h6m (by norm_num)) hpow6
                    (by positivity) (by norm_num)
              _ = 195 * (ε * Real.log N) ^ 6 := by ring
          calc
            ((dampingDoublingMultiplier ε p.1 * dampingDoublingMultiplier ε p.2 - 16) *
                (oddDampedSource ε p.1 * oddDampedSource ε p.2)) / (12 * ε ^ 2)
              ≤ (195 * (ε * Real.log N) ^ 6) / (12 * ε ^ 2) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = (65 / 4 : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
                calc
                  (195 * (ε * Real.log N) ^ 6) / (12 * ε ^ 2)
                    = ((12 * ε ^ 2) / (12 * ε ^ 2)) * ((65 / 4 : ℝ) * Real.log N ^ 6 * ε ^ 4) := by
                      ring
                  _ = (65 / 4 : ℝ) * Real.log N ^ 6 * ε ^ 4 := by
                      rw [div_self (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε0.ne')), one_mul]
            _ ≤ 17 * Real.log N ^ 6 * ε ^ 4 := by
                have hnn : 0 ≤ Real.log N ^ 6 * ε ^ 4 := by positivity
                linarith only [hnn]
      · have hsrc0 : ∀ t : ℝ, oddDampedSource t p.1 * oddDampedSource t p.2 = 0 := by
          intro t
          by_cases hma : moebius p.1 = -1
          · have hmb : moebius p.2 ≠ -1 := fun h => hmoeb ⟨hma, h⟩
            rw [oddDampedSource_eq_negativeMoebius t p.2, if_neg hmb, mul_zero]
          · rw [oddDampedSource_eq_negativeMoebius t p.1, if_neg hma, zero_mul]
        rw [hplw0, hsrc0 ε, hsrc0 (2 * ε)]
        have hzero_lhs : (0 : ℝ) - (16 * 0 - 0) / (12 * ε ^ 2) = 0 := by ring
        rw [hzero_lhs]
        positivity
  have hcard_le : (((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card : ℝ) ≤
      (N : ℝ) := by
    have hinj : ∀ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
        p.1 ∈ Finset.Icc 1 (N - 1) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hanti, hp1, hp2⟩
      have hsum := mem_antidiagonal.mp hanti
      rw [Finset.mem_Icc]
      omega
    have hcard_nat :
        ((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card ≤
          (Finset.Icc 1 (N - 1)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst hinj ?_
      intro p₁ hp₁ p₂ hp₂ hf
      have hs₁ := mem_antidiagonal.mp (mem_filter.mp hp₁).1
      have hs₂ := mem_antidiagonal.mp (mem_filter.mp hp₂).1
      ext
      · exact hf
      · omega
    rw [Nat.card_Icc] at hcard_nat
    have hnat : ((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card ≤ N :=
      hcard_nat.trans (by omega)
    exact_mod_cast hnat
  calc
    ∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
        (primeLogWeight p.1 * primeLogWeight p.2 -
          (16 * (oddDampedSource ε p.1 * oddDampedSource ε p.2) -
            oddDampedSource (2 * ε) p.1 * oddDampedSource (2 * ε) p.2) / (12 * ε ^ 2))
      ≤ ∑ _p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0),
          (17 * Real.log N ^ 6 * ε ^ 4) := sum_le_sum hpair
    _ = (((antidiagonal N).filter (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0)).card : ℝ) *
          (17 * Real.log N ^ 6 * ε ^ 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (17 * Real.log N ^ 6 * ε ^ 4) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 17 * (N : ℝ) * Real.log N ^ 6 * ε ^ 4 := by ring

/-- **Macroscopic polynomial-logarithmic damping window.** At the explicit scale
`ε = c * (log N)^{-3/2}` (`0 < c ≤ 1`, `N ≥ 3`), composite odd-Möbius errors cancel all powers of
`log N`, leaving `0 ≤ G(N) - L_N(c (log N)^{-3/2}) ≤ 17 c⁴ N`. -/
theorem primePairWeight_sub_oddDampedExtractionMinorant_logScale_le {N : ℕ} (hN : 3 ≤ N)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ primePairWeight N -
          oddDampedExtractionMinorant N (c * Real.log N ^ (-(3 / 2 : ℝ))) ∧
      primePairWeight N -
          oddDampedExtractionMinorant N (c * Real.log N ^ (-(3 / 2 : ℝ))) ≤
        17 * c ^ 4 * (N : ℝ) := by
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have he1 := Real.exp_one_lt_d9
    linarith only [he1, hN3r]
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
  have hε0 : 0 < c * Real.log N ^ (-(3 / 2 : ℝ)) :=
    mul_pos hc0 (Real.rpow_pos_of_pos hlog_pos _)
  have hεN : c * Real.log N ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.log N := by
    have hrpow : Real.log N ^ (-(3 / 2 : ℝ)) ≤ Real.log N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
    rw [Real.rpow_neg_one, ← one_div] at hrpow
    calc
      c * Real.log N ^ (-(3 / 2 : ℝ))
        ≤ 1 * (1 / Real.log N) :=
          mul_le_mul hc1 hrpow (Real.rpow_nonneg hlog_pos.le _) zero_le_one
      _ = 1 / Real.log N := one_mul _
  have hmain := primePairWeight_sub_oddDampedExtractionMinorant_le hN hε0 hεN
  refine ⟨hmain.1, hmain.2.trans_eq ?_⟩
  have hpow4 : (c * Real.log N ^ (-(3 / 2 : ℝ))) ^ (4 : ℕ) =
      c ^ 4 * Real.log N ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (Real.log N ^ (-(3 / 2 : ℝ))) 4,
      ← Real.rpow_mul hlog_pos.le]
    congr 2
    norm_num
  have hcancel : Real.log N ^ (6 : ℕ) * Real.log N ^ (-6 : ℝ) = 1 := by
    rw [← Real.rpow_natCast (Real.log N) 6, ← Real.rpow_add hlog_pos]
    norm_num
  rw [hpow4]
  calc
    17 * (N : ℝ) * Real.log N ^ (6 : ℕ) * (c ^ 4 * Real.log N ^ (-6 : ℝ))
      = 17 * c ^ 4 * (N : ℝ) * (Real.log N ^ (6 : ℕ) * Real.log N ^ (-6 : ℝ)) := by ring
    _ = 17 * c ^ 4 * (N : ℝ) := by rw [hcancel, mul_one]

/-- **Explicit finite-scale Goldbach positivity criterion.** Whenever `N ≥ 3`,
`0 < ε ≤ 1 / log N`, and `17 N (log N)⁶ ε⁴ < G(N)`, the finite two-scale odd-sector defect
`16 O_N(ε) - O_N(2ε)` is strictly positive at that exact `ε`. -/
theorem oddDampedDyadicDefect_pos_of_primePairWeight_gt {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ 1 / Real.log N)
    (hgt : 17 * (N : ℝ) * Real.log N ^ 6 * ε ^ 4 < primePairWeight N) :
    0 < oddDampedDyadicDefect N ε := by
  have hle := (primePairWeight_sub_oddDampedExtractionMinorant_le hN hε0 hεN).2
  have hL_pos : 0 < oddDampedExtractionMinorant N ε := by linarith only [hle, hgt]
  unfold oddDampedExtractionMinorant at hL_pos
  have hpos := mul_pos hL_pos (by positivity : 0 < 12 * ε ^ 2)
  rwa [div_mul_cancel₀ _ (by positivity : (12 * ε ^ 2 : ℝ) ≠ 0)] at hpos

end

end GaloisForLFunctions.Goldbach.Damping

#print axioms GaloisForLFunctions.Goldbach.Damping.monotoneOn_oddDampedReflectionOverlap_div_sq
#print axioms GaloisForLFunctions.Goldbach.Damping.antitoneOn_oddDampedExtractionMinorant
#print axioms GaloisForLFunctions.Goldbach.Damping.oddDampedReflectionOverlap_div_sq_sub_le
#print axioms GaloisForLFunctions.Goldbach.Damping.primePairWeight_sub_oddDampedExtractionMinorant_le
#print axioms GaloisForLFunctions.Goldbach.Damping.primePairWeight_sub_oddDampedExtractionMinorant_logScale_le
#print axioms GaloisForLFunctions.Goldbach.Damping.oddDampedDyadicDefect_pos_of_primePairWeight_gt
