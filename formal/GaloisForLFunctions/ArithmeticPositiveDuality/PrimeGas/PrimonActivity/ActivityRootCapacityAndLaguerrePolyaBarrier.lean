import GaloisForLFunctions.SelbergClass.Primon.SquarefreeCardinality.TheColdRealActivityRoots
import GaloisForLFunctions.RHTower.XiIntervalLaguerrePolyaRH
import GaloisForLFunctions.RHTower.XiZeroSumDivergence
import GaloisForLFunctions.RHTower.XiRealDivisorSampling
import GaloisForLFunctions.RHTower.XiOrdinateEndpointObstruction
import GaloisForLFunctions.RHTower.WindingXiCircle
import GaloisForLFunctions.RHTower.WindingHomotopy

/-!
# One-Sided Activity Barrier, Doubly Exponential Primon Root Capacity, and Logarithmic vs. Exponential Primon Lee–Yang Classification

This module classifies the real-rooted low-frequency approximation boundary in Candidate Route
`W1C` (`XiIntervalLaguerrePolyaRH.lean`, `TheColdRealActivityRoots.lean`,
`TheFirstCollisionOfTheActivityZeros.lean`):

1. **One-sided real-root barrier to low-frequency `Ξ` approximation
   (`no_oneSided_realRooted_tendstoUniformlyOn_Icc_XiC`,
   `no_nonnegShift_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC`)**:
   no sequence of real-rooted polynomials `p_n ∈ ℝ[X]` whose real roots lie on one side of `0`
   (`(∀ x ∈ (p n).roots, x ≤ 0) ∨ (∀ x ∈ (p n).roots, 0 ≤ x)`) can converge uniformly on
   `[−ε, ε]` (`0 < ε`, `ε² ≤ 32`) to `Ξ / Ξ(0)`.

2. **Doubly exponential population-slope separation and bounded-ratio window root capacity
   (`populationSlope_diff_ge_two_pow`, `card_roots_squarefreeCardinality_ratio_window_le`,
   `card_roots_squarefreeCardinality_cold_ratio_window_le`)**:
   for every finite prime set `P` and `1 ≤ j < P.card`,
   `populationSlope P (j + 1) - populationSlope P j ≥ 2^(j - 1)`. Consequently, for every
   temperature floor `β₀ > 0` and ratio `K ≥ 1`, there exists an explicit uniform cap
   `N_cap(β₀, K)` independent of `P`, `P.card`, and `β ≥ β₀` (equal to
   `Nat.log 2 ⌊Real.log K / (2 * Real.log 3)⌋₊ + 3` across the cold regime `β ≥ 2 log 3`)
   bounding the root multiplicity count of `squarefreeCardinalityPolynomial P β` in every
   negative activity window `[−Y₂, −Y₁]` with `0 < Y₁ ≤ Y₂ ≤ K * Y₁`.

3. **Unbounded dyadic-annulus `XiC` multiplicity and full affine / symmetrized `W1C` obstruction
   (`xiAnnulusMultiplicity`, `exists_xiAnnulusMultiplicity_gt`,
   `no_affine_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC`,
   `no_symmetrized_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC`)**:
   divergent reciprocal spectral sum `¬ Summable (fun q : XiZeroCopy => 1 / ‖xiSpectralPoint q‖)`
   forces arbitrarily large zero-multiplicity counts of `XiC` across infinitely many dyadic annuli
   `2^n ≤ ‖w‖ < 2^(n + 1)`. Comparing two separated dyadic annuli via winding numbers proves that
   for every `β₀ > 0`, neither any affine rescaling `c_n F_{P_n}(β_n)(a_n t + b_n)` nor any even
   symmetrization `c_n F_{P_n}(β_n)(a_n t + b_n) F_{P_n}(β_n)(−a_n t + b_n)` (`β_n ≥ β₀`,
   `(F_{P_n}(β_n)).Splits`) can converge uniformly on `[−ε, ε]` (`0 < ε`, `ε² ≤ 32`) to
   `Ξ / Ξ(0)`.

4. **Positive survivor — logarithmic Primon Lee–Yang factorization, all-temperature real-rootedness,
   and linear-in-`log K` window root capacity
   (`logarithmicPrimonActivityPolynomial`, `logarithmicPrimonActivity_eq_prod`,
   `logarithmicPrimonActivity_splits_and_roots_neg`, `logarithmicPrimonActivity_nodup_iff`,
   `exists_logarithmicPrimonActivity_ratio_window_roots_ge`)**:
   replacing multiplicative integer energy `∏_{p ∈ S} p` by additive logarithmic energy
   `∑_{p ∈ S} log p` yields `∑_{S ⊆ P} (∏_{p ∈ S} p)^{-β} X^{|S|} = ∏_{p ∈ P} (1 + p^{-β} X)`,
   which splits over `ℝ` with strictly negative roots at **every** `β ∈ ℝ`, has simple roots iff
   `β ≠ 0` (when `2 ≤ P.card`), and attains `≥ d` simple negative roots inside a window of ratio
   `2^(d β)` at every fixed `β > 0` via iterated Bertrand primes (growing linearly in `log K`,
   strictly exceeding the doubly logarithmic `O_β(log log K)` capacity of
   `squarefreeCardinalityPolynomial`).
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimonActivity

open Complex Filter Topology Set Polynomial Finset
open GaloisForLFunctions.HTGeometry
open GaloisForLFunctions.SelbergClass.Primon
open _root_.RHTower
open scoped BigOperators

/-! ### Part 1: One-Sided Real-Root Barrier to Low-Frequency `Ξ` Approximation -/

private lemma multiset_one_add_sum_le_prod (s : Multiset ℝ) (hs : ∀ u ∈ s, 0 ≤ u) :
    1 + s.sum ≤ (s.map fun u => 1 + u).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons u t ih =>
    have hu : 0 ≤ u := hs u (Multiset.mem_cons_self u t)
    have ht : ∀ v ∈ t, 0 ≤ v := fun v hv => hs v (Multiset.mem_cons_of_mem hv)
    have htsum : 0 ≤ t.sum := Multiset.sum_nonneg ht
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
    nlinarith [ih ht]

private lemma multiset_one_sub_prod_le_one (s : Multiset ℝ)
    (hs : ∀ u ∈ s, 0 ≤ u ∧ u < 1) :
    0 < (s.map fun u => 1 - u).prod ∧ (s.map fun u => 1 - u).prod ≤ 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons u t ih =>
    obtain ⟨hu0, hu1⟩ := hs u (Multiset.mem_cons_self u t)
    obtain ⟨ih_pos, ih_le⟩ := ih fun v hv => hs v (Multiset.mem_cons_of_mem hv)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_pos (by linarith) ih_pos,
      mul_le_one₀ (by linarith) ih_pos.le ih_le⟩

private lemma multiset_sum_sq_le_sq_sum (s : Multiset ℝ) (hs : ∀ u ∈ s, 0 ≤ u) :
    (s.map fun u => u ^ (2 : ℕ)).sum ≤ s.sum ^ (2 : ℕ) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons u t ih =>
    have hu : 0 ≤ u := hs u (Multiset.mem_cons_self u t)
    have ht : ∀ v ∈ t, 0 ≤ v := fun v hv => hs v (Multiset.mem_cons_of_mem hv)
    have htsum : 0 ≤ t.sum := Multiset.sum_nonneg ht
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    nlinarith [ih ht]

private lemma prod_eval_div_eval_zero_eq (s : Multiset ℝ) (hs : ∀ a ∈ s, a ≠ 0) (t : ℝ) :
    ((s.map fun a => X - C a).prod).eval t / ((s.map fun a => X - C a).prod).eval 0 =
      (s.map fun a => 1 - t / a).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a u ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a u)
    have hu : ∀ b ∈ u, b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    set P := (u.map fun b => X - C b).prod
    have hP0 : P.eval 0 ≠ 0 := by
      rw [eval_multiset_prod, Multiset.map_map]
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.mp h0
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hb0
      exact hu b hb hb0
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C, zero_sub,
      mul_div_mul_comm, ih hu]
    congr 1
    field_simp [ha]
    ring

private lemma lagAtZero_prod_div_sq (s : Multiset ℝ) (hs : ∀ a ∈ s, a ≠ 0) :
    lagAtZero ((s.map fun a => X - C a).prod) /
        (((s.map fun a => X - C a).prod).eval 0) ^ (2 : ℕ) =
      (s.map fun a => 1 / a ^ (2 : ℕ)).sum := by
  induction s using Multiset.induction with
  | empty => simp [lagAtZero]
  | cons a u ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a u)
    have hu : ∀ b ∈ u, b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    set P := (u.map fun b => X - C b).prod
    have hP0 : P.eval 0 ≠ 0 := by
      rw [eval_multiset_prod, Multiset.map_map]
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.mp h0
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hb0
      exact hu b hb hb0
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      lagAtZero_X_sub_C_mul, eval_mul, eval_sub, eval_X, eval_C, zero_sub, ← ih hu]
    field_simp [ha, hP0]
    ring

private lemma lagAtZero_reflect_div_sq {p : ℝ[X]} (hp : p.Splits) (hp0 : p.eval 0 ≠ 0) :
    lagAtZero (p * p.comp (-X)) / ((p * p.comp (-X)).eval 0) ^ (2 : ℕ) =
      2 * (p.roots.map fun a => 1 / a ^ (2 : ℕ)).sum := by
  have hfac := hp.eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := fun h => by
    rw [hfac, h, map_zero, zero_mul, eval_zero] at hp0; exact hp0 rfl
  have hroots_ne : ∀ a ∈ p.roots, a ≠ 0 := fun a ha h0 => by
    have hp_ne : p ≠ 0 := fun h => hp0 (by simp [h])
    have hr := (mem_roots hp_ne).mp ha
    rw [h0] at hr; exact hp0 hr
  have hcomp_prod : ∀ s : Multiset ℝ,
      ((s.map fun a => X - C a).prod).comp (-X) =
        C ((-1 : ℝ) ^ s.card) * ((s.map fun a => X - C (-a)).prod) := fun s => by
    induction s using Multiset.induction with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
        Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp, ih]
      have hlin : (-X - C a : ℝ[X]) = C (-1 : ℝ) * (X - C (-a)) := by
        simp only [map_neg, map_one]; ring
      rw [hlin, map_mul, map_neg, map_one]
      ring
  set Q := p * p.comp (-X)
  have hQ_eq : Q = C (p.leadingCoeff ^ (2 : ℕ) * (-1 : ℝ) ^ p.roots.card) *
      (((p.roots + p.roots.map Neg.neg).map fun a => X - C a).prod) := by
    dsimp only [Q]
    conv_lhs => rw [hfac]
    rw [mul_comp, C_comp, hcomp_prod, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
    simp only [Function.comp_def, map_mul, map_pow]
    ring
  have hcomb_ne : ∀ a ∈ p.roots + p.roots.map Neg.neg, a ≠ 0 := by
    intro a ha
    rcases Multiset.mem_add.mp ha with h1 | h2
    · exact hroots_ne a h1
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h2
      exact neg_ne_zero.mpr (hroots_ne b hb)
  set P2 := ((p.roots + p.roots.map Neg.neg).map fun a => X - C a).prod
  have hP2_0 : P2.eval 0 ≠ 0 := by
    dsimp only [P2]
    rw [eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.mp h0
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hb0
    exact hcomb_ne b hb hb0
  have hc_ne : p.leadingCoeff ^ (2 : ℕ) * (-1 : ℝ) ^ p.roots.card ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hlc) (pow_ne_zero _ (by norm_num))
  have hdiv : lagAtZero Q / (Q.eval 0) ^ (2 : ℕ) =
      lagAtZero P2 / (P2.eval 0) ^ (2 : ℕ) := by
    rw [hQ_eq, lagAtZero_C_mul, eval_mul, eval_C, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hc_ne)
  rw [hdiv, lagAtZero_prod_div_sq _ hcomb_ne, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map]
  have hneg_sq : (fun x : ℝ => 1 / (-x) ^ (2 : ℕ)) = (fun x : ℝ => 1 / x ^ (2 : ℕ)) := by
    funext x; ring
  rw [Function.comp_def, hneg_sq, two_mul]

private lemma sum_inv_sq_le_of_oneSided_roots {p : ℝ[X]} (hp : p.Splits)
    {ε : ℝ} (hε : 0 < ε) (hno : ∀ s ∈ Icc (-ε) ε, p.eval s ≠ 0)
    (hside : (∀ x ∈ p.roots, x ≤ 0) ∨ (∀ x ∈ p.roots, 0 ≤ x)) :
    (p.roots.map fun a => 1 / a ^ (2 : ℕ)).sum ≤
      (|p.eval ε - p.eval (-ε)| / (ε * |p.eval 0|)) ^ (2 : ℕ) := by
  have hp0 : p.eval 0 ≠ 0 := hno 0 ⟨by linarith, hε.le⟩
  have hp_ne : p ≠ 0 := fun h => hp0 (by simp [h])
  have hfac := hp.eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := fun h => by
    rw [hfac, h, map_zero, zero_mul, eval_zero] at hp0; exact hp0 rfl
  have hroots_out : ∀ a ∈ p.roots, ε < |a| := fun a ha => by
    by_contra hle
    push Not at hle
    exact hno a (abs_le.mp hle) ((mem_roots hp_ne).mp ha)
  have hroots_ne : ∀ a ∈ p.roots, a ≠ 0 := fun a ha h0 => by
    have := hroots_out a ha; rw [h0, abs_zero] at this; linarith
  have hratio : ∀ t : ℝ, p.eval t / p.eval 0 = (p.roots.map fun a => 1 - t / a).prod := fun t => by
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_mul, eval_C, mul_div_mul_left _ _ hlc]
    exact prod_eval_div_eval_zero_eq p.roots hroots_ne t
  have hsum_inv : (p.roots.map fun a => 1 / |a|).sum ≤
      |p.eval ε - p.eval (-ε)| / (ε * |p.eval 0|) := by
    rcases hside with hneg | hpos
    · have hu_mem : ∀ u ∈ p.roots.map (fun a => ε / (-a)), 0 ≤ u ∧ u < 1 := by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu
        have ha_le : a ≤ 0 := hneg a ha
        have ha_abs : ε < -a := by have := hroots_out a ha; rwa [abs_of_nonpos ha_le] at this
        exact ⟨div_nonneg hε.le (by linarith), (div_lt_one (by linarith)).mpr ha_abs⟩
      have h1 := multiset_one_add_sum_le_prod (p.roots.map fun a => ε / (-a))
        (fun u hu => (hu_mem u hu).1)
      have h2 := (multiset_one_sub_prod_le_one (p.roots.map fun a => ε / (-a)) hu_mem).2
      have hp_eps : p.eval ε / p.eval 0 =
          ((p.roots.map fun a => ε / (-a)).map fun u => 1 + u).prod := by
        rw [hratio ε, Multiset.map_map]
        congr 1; funext a; ring
      have hp_neps : p.eval (-ε) / p.eval 0 =
          ((p.roots.map fun a => ε / (-a)).map fun u => 1 - u).prod := by
        rw [hratio (-ε), Multiset.map_map]
        congr 1; funext a; ring
      have hsum_u : (p.roots.map fun a => ε / (-a)).sum =
          ε * (p.roots.map fun a => 1 / |a|).sum := by
        have hmap_eq : p.roots.map (fun a => ε / (-a)) =
            (p.roots.map fun a => 1 / |a|).map (fun v => ε * v) := by
          rw [Multiset.map_map]
          refine Multiset.map_congr rfl fun a ha => ?_
          rw [abs_of_nonpos (hneg a ha)]; ring
        rw [hmap_eq, Multiset.sum_map_mul_left]
      have hdiff : ε * (p.roots.map fun a => 1 / |a|).sum ≤
          (p.eval ε - p.eval (-ε)) / p.eval 0 := by
        rw [sub_div, hp_eps, hp_neps, ← hsum_u]
        linarith
      have hle_abs : (p.eval ε - p.eval (-ε)) / p.eval 0 ≤
          |p.eval ε - p.eval (-ε)| / |p.eval 0| := by
        rw [← abs_div]; exact le_abs_self _
      rw [le_div_iff₀ (mul_pos hε (abs_pos.mpr hp0)), mul_comm _ (ε * |p.eval 0|), mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hdiff.trans hle_abs) (abs_nonneg _)).trans_eq
        (div_mul_cancel₀ _ (abs_pos.mpr hp0).ne')
    · have hu_mem : ∀ u ∈ p.roots.map (fun a => ε / a), 0 ≤ u ∧ u < 1 := by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu
        have ha_ge : 0 ≤ a := hpos a ha
        have ha_abs : ε < a := by have := hroots_out a ha; rwa [abs_of_nonneg ha_ge] at this
        exact ⟨div_nonneg hε.le ha_ge, (div_lt_one (by linarith)).mpr ha_abs⟩
      have h1 := multiset_one_add_sum_le_prod (p.roots.map fun a => ε / a)
        (fun u hu => (hu_mem u hu).1)
      have h2 := (multiset_one_sub_prod_le_one (p.roots.map fun a => ε / a) hu_mem).2
      have hp_neps : p.eval (-ε) / p.eval 0 =
          ((p.roots.map fun a => ε / a).map fun u => 1 + u).prod := by
        rw [hratio (-ε), Multiset.map_map]
        congr 1; funext a; ring
      have hp_eps : p.eval ε / p.eval 0 =
          ((p.roots.map fun a => ε / a).map fun u => 1 - u).prod := by
        rw [hratio ε, Multiset.map_map]
        congr 1; funext a; ring
      have hsum_u : (p.roots.map fun a => ε / a).sum =
          ε * (p.roots.map fun a => 1 / |a|).sum := by
        have hmap_eq : p.roots.map (fun a => ε / a) =
            (p.roots.map fun a => 1 / |a|).map (fun v => ε * v) := by
          rw [Multiset.map_map]
          refine Multiset.map_congr rfl fun a ha => ?_
          rw [abs_of_nonneg (hpos a ha)]; ring
        rw [hmap_eq, Multiset.sum_map_mul_left]
      have hdiff : ε * (p.roots.map fun a => 1 / |a|).sum ≤
          (p.eval (-ε) - p.eval ε) / p.eval 0 := by
        rw [sub_div, hp_neps, hp_eps, ← hsum_u]
        linarith
      have hle_abs : (p.eval (-ε) - p.eval ε) / p.eval 0 ≤
          |p.eval ε - p.eval (-ε)| / |p.eval 0| := by
        rw [abs_sub_comm, ← abs_div]; exact le_abs_self _
      rw [le_div_iff₀ (mul_pos hε (abs_pos.mpr hp0)), mul_comm _ (ε * |p.eval 0|), mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hdiff.trans hle_abs) (abs_nonneg _)).trans_eq
        (div_mul_cancel₀ _ (abs_pos.mpr hp0).ne')
  have hsq := multiset_sum_sq_le_sq_sum (p.roots.map fun a => 1 / |a|) (fun u hu => by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hu; positivity)
  rw [Multiset.map_map] at hsq
  have hfun_eq : ((fun u : ℝ => u ^ (2 : ℕ)) ∘ fun a : ℝ => 1 / |a|) =
      (fun a : ℝ => 1 / a ^ (2 : ℕ)) := by
    funext a; simp [Function.comp_apply, div_pow, sq_abs]
  rw [hfun_eq] at hsq
  have hsum_nn : 0 ≤ (p.roots.map fun a => 1 / |a|).sum :=
    Multiset.sum_nonneg fun u hu => by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hu; positivity
  exact hsq.trans (pow_le_pow_left₀ hsum_nn hsum_inv 2)

/-- **One-sided real-root barrier to low-frequency `Ξ` approximation:**
no sequence of real-rooted polynomials `p_n ∈ ℝ[X]` whose real roots lie on one side of `0`
can converge uniformly on `[−ε, ε]` (`0 < ε`, `ε² ≤ 32`) to `Ξ / Ξ(0)`. -/
theorem no_oneSided_realRooted_tendstoUniformlyOn_Icc_XiC
    {p : ℕ → ℝ[X]} (hsplit : ∀ n, (p n).Splits)
    (hside : ∀ n, (∀ x ∈ (p n).roots, x ≤ 0) ∨ (∀ x ∈ (p n).roots, 0 ≤ x))
    {ε : ℝ} (hε : 0 < ε) (hε32 : ε ^ (2 : ℕ) ≤ 32) :
    ¬ TendstoUniformlyOn (fun n (t : ℝ) => polyEvalC (p n) t)
        (fun t : ℝ => XiC t / XiC 0) atTop (Icc (-ε) ε) := by
  intro hconv
  set G : ℂ → ℂ := fun z => XiC z / XiC 0
  have hX0 : XiC 0 ≠ 0 := XiC_zero_ne
  have hG0 : G 0 = 1 := div_self hX0
  have hGdiff : Differentiable ℂ G := fun z =>
    ((XiC_analytic z (mem_univ z)).div_const _).differentiableAt
  have hGne : ∀ s : ℝ, |s| ≤ ε → G s ≠ 0 := fun s hs =>
    RHTower.IntervalLaguerrePolya.xiRatio_ne_zero_of_sq_le
      ((by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2 : s ^ (2 : ℕ) ≤ ε ^ (2 : ℕ)).trans hε32)
  have hLP : ∀ n, LaguerrePolya (polyEvalC (p n)) := fun n =>
    ⟨fun _ => p n, fun _ => hsplit n, Metric.tendstoLocallyUniformly_iff.mpr
      fun δ hδ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => by simpa using hδ⟩⟩
  obtain ⟨σ, hσ, hloc⟩ :=
    RHTower.IntervalLaguerrePolya.exists_subseq_reflectProduct_tendstoLocallyUniformly
      hLP hGdiff hε hGne hconv
  set Q : ℕ → ℝ[X] := fun k => p (σ k) * (p (σ k)).comp (-X)
  have hQ_split : ∀ k, (Q k).Splits := fun k =>
    (hsplit (σ k)).mul (RHTower.IntervalLaguerrePolya.splits_comp_neg_X _ (hsplit (σ k)))
  have hQ_even : ∀ k z, polyEvalC (Q k) (-z) = polyEvalC (Q k) z := fun k z => by
    dsimp only [Q]
    simp only [polyEvalC_mul, RHTower.IntervalLaguerrePolya.polyEvalC_comp_neg_X, neg_neg]
    ring
  have hQ_conv : TendstoLocallyUniformly (fun k => polyEvalC (Q k))
      (fun z => G z * G (-z)) atTop := by
    refine hloc.congr fun k z => ?_
    dsimp only [Q]
    rw [polyEvalC_mul, RHTower.IntervalLaguerrePolya.polyEvalC_comp_neg_X]
  have hGG0 : G 0 * G (-0) ≠ 0 := by rw [neg_zero, hG0, one_mul]; exact one_ne_zero
  -- Uniform nonvanishing of `p n` on `[-ε, ε]` and convergence at `0, ε, -ε`:
  have hGc : ContinuousOn (fun s : ℝ => G s) (Icc (-ε) ε) :=
    (hGdiff.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀ > 0, ∀ s ∈ Icc (-ε) ε, c₀ ≤ ‖G s‖ := by
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith)) hGc.norm
    exact ⟨‖G s₀‖, norm_pos_iff.mpr (hGne s₀ (abs_le.mpr ⟨hs₀.1, hs₀.2⟩)), fun s hs => hmin hs⟩
  have hev_nz : ∀ᶠ n in atTop, ∀ s ∈ Icc (-ε) ε, (p n).eval s ≠ 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (c₀ / 2) (half_pos hc₀)] with n hn s hs
    intro h0
    have h1 := hn s hs
    have h2 := hc₀le s hs
    rw [dist_eq_norm, polyEvalC_ofReal, h0, Complex.ofReal_zero, sub_zero] at h1
    linarith
  have hpt_real : ∀ s ∈ Icc (-ε) ε, Tendsto (fun n => (p n).eval s) atTop (𝓝 (G s).re) := by
    intro s hs
    have h := (Complex.continuous_re.tendsto _).comp (hconv.tendsto_at hs)
    refine h.congr fun n => ?_
    simp [Function.comp_apply, polyEvalC_ofReal]
  have h0_mem : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hε_mem : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  have hnε_mem : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
  have hG_even_eps : (G ε).re = (G (-ε : ℝ)).re := by
    dsimp only [G]
    rw [Complex.ofReal_neg, XiC_even]
  have hdiff_zero : Tendsto (fun n =>
      (|(p n).eval ε - (p n).eval (-ε)| / (ε * |(p n).eval 0|)) ^ (2 : ℕ)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n => |(p n).eval ε - (p n).eval (-ε)|) atTop (𝓝 0) := by
      have hsub := (hpt_real ε hε_mem).sub (hpt_real (-ε) hnε_mem)
      rw [hG_even_eps, sub_self] at hsub
      simpa only [abs_zero] using hsub.abs
    have hden : Tendsto (fun n => ε * |(p n).eval 0|) atTop (𝓝 ε) := by
      have hp0_lim := (hpt_real 0 h0_mem).abs
      rw [Complex.ofReal_zero, hG0, Complex.one_re, abs_one] at hp0_lim
      simpa only [mul_one] using hp0_lim.const_mul ε
    simpa only [zero_div, zero_pow (by decide : 2 ≠ 0)] using (hnum.div hden hε.ne').pow 2
  have hlag_zero : Tendsto (fun k => lagAtZero (Q k) / (Q k).eval 0 ^ (2 : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((hdiff_zero.const_mul 2).comp hσ)
    · filter_upwards [hev_nz.comp hσ] with k hk
      rw [lagAtZero_reflect_div_sq (hsplit (σ k)) (hk 0 h0_mem)]
      exact mul_nonneg zero_le_two (Multiset.sum_nonneg fun u hu => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hu; positivity)
    · filter_upwards [hev_nz.comp hσ] with k hk
      dsimp only [Function.comp_apply]
      rw [lagAtZero_reflect_div_sq (hsplit (σ k)) (hk 0 h0_mem)]
      exact mul_le_mul_of_nonneg_left
        (sum_inv_sq_le_of_oneSided_roots (hsplit (σ k)) hε hk (hside (σ k))) zero_le_two
  have hlag_lim : Tendsto (fun k => lagAtZero (Q k) / (Q k).eval 0 ^ (2 : ℕ)) atTop
      (𝓝 (lagRatio (fun z => G z * G (-z))).re) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_lagRatio hQ_conv hGG0)
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  have hlag_eq0 : (lagRatio (fun z => G z * G (-z))).re = 0 :=
    tendsto_nhds_unique hlag_lim hlag_zero
  -- Hence `‖G z * G (-z)‖ ≤ 1` everywhere on `ℂ`, contradicting `xi` growth along even integers:
  have hbdd_xi : ∀ m : ℕ,
      Real.log ‖xi (2 * ((m : ℂ) + 1))‖ / (2 * ((m : ℝ) + 1)) ≤ |Real.log ‖XiC 0‖| := by
    intro m
    have hplane := norm_sq_le_of_tendsto_even hQ_split hQ_even hQ_conv hGG0 (xiEvenRotation m)
    rw [hlag_eq0, mul_zero, Real.exp_zero, mul_one] at hplane
    have h0_norm : ‖G 0 * G (-0)‖ = 1 := by rw [neg_zero, hG0, one_mul, norm_one]
    rw [h0_norm, one_pow] at hplane
    have hGm : G (xiEvenRotation m) * G (-xiEvenRotation m) =
        (xi (2 * ((m : ℂ) + 1)) / XiC 0) ^ (2 : ℕ) := by
      dsimp only [G]
      rw [XiC_even, XiC_xiEvenRotation, sq]
    rw [hGm, norm_pow, norm_div, ← pow_mul] at hplane
    have hpos_xi : 0 < ‖xi (2 * ((m : ℂ) + 1))‖ := by
      have hlow := factorial_mul_rpow_le_norm_xi m
      have : (0 : ℝ) < (m.factorial : ℝ) * Real.pi ^ (-((m : ℝ) + 1)) := by
        have := Real.rpow_pos_of_pos Real.pi_pos (-((m : ℝ) + 1))
        positivity
      linarith
    have hpos_X0 : 0 < ‖XiC 0‖ := norm_pos_iff.mpr hX0
    have hdiv_le1 : ‖xi (2 * ((m : ℂ) + 1))‖ / ‖XiC 0‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : 1 < (‖xi (2 * ((m : ℂ) + 1))‖ / ‖XiC 0‖) ^ (4 : ℕ) := one_lt_pow₀ hgt (by decide)
      linarith
    have hle_X0 : ‖xi (2 * ((m : ℂ) + 1))‖ ≤ ‖XiC 0‖ := (div_le_one hpos_X0).mp hdiv_le1
    have hlog_le : Real.log ‖xi (2 * ((m : ℂ) + 1))‖ ≤ |Real.log ‖XiC 0‖| :=
      (Real.log_le_log hpos_xi hle_X0).trans (le_abs_self _)
    have hden_ge1 : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [div_le_iff₀ (by positivity)]
    calc Real.log ‖xi (2 * ((m : ℂ) + 1))‖
        ≤ |Real.log ‖XiC 0‖| * 1 := by rw [mul_one]; exact hlog_le
      _ ≤ |Real.log ‖XiC 0‖| * (2 * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hden_ge1 (abs_nonneg _)
  obtain ⟨m, hm⟩ :=
    (tendsto_log_norm_xi_div_atTop.eventually_gt_atTop |Real.log ‖XiC 0‖|).exists
  exact (not_le.mpr hm) (hbdd_xi m)

/-- Non-negative shift corollary for `squarefreeCardinalityPolynomial`: for any prime sets `P_n`,
any real temperatures `β_n`, any scales `a_n, c_n`, and any non-negative shifts `b_n ≥ 0`,
`c_n F_{P_n}(β_n)(a_n t + b_n)` cannot converge uniformly on `[−ε, ε]` to `Ξ / Ξ(0)` when split. -/
theorem no_nonnegShift_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC
    (P : ℕ → Finset ℕ) (β a b c : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hsplit : ∀ n,
      (C (c n) * (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n))).Splits)
    {ε : ℝ} (hε : 0 < ε) (hε32 : ε ^ (2 : ℕ) ≤ 32) :
    ¬ TendstoUniformlyOn
        (fun n (t : ℝ) =>
          polyEvalC (C (c n) *
            (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n))) t)
        (fun t : ℝ => XiC t / XiC 0) atTop (Icc (-ε) ε) := by
  refine no_oneSided_realRooted_tendstoUniformlyOn_Icc_XiC hsplit (fun n => ?_) hε hε32
  rcases le_or_gt 0 (a n) with ha_nn | ha_neg
  · left
    intro x hx
    have hp_ne : C (c n) *
        (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n)) ≠ 0 :=
      fun h => by simp [h] at hx
    have hev := (mem_roots hp_ne).mp hx
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_eq_zero] at hev
    have hc_ne : c n ≠ 0 := fun hc0 => hp_ne (by simp [hc0])
    have hroot : (squarefreeCardinalityPolynomial (P n) (β n)).IsRoot (a n * x + b n) :=
      hev.resolve_left hc_ne
    have hlt0 : a n * x + b n < 0 := squarefree_real_root_neg (P n) (β n) _ hroot
    have hax_lt : a n * x < 0 := by linarith [hb n]
    by_contra hx_pos
    push Not at hx_pos
    have : 0 ≤ a n * x := mul_nonneg ha_nn hx_pos.le
    linarith
  · right
    intro x hx
    have hp_ne : C (c n) *
        (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n)) ≠ 0 :=
      fun h => by simp [h] at hx
    have hev := (mem_roots hp_ne).mp hx
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_eq_zero] at hev
    have hc_ne : c n ≠ 0 := fun hc0 => hp_ne (by simp [hc0])
    have hroot : (squarefreeCardinalityPolynomial (P n) (β n)).IsRoot (a n * x + b n) :=
      hev.resolve_left hc_ne
    have hlt0 : a n * x + b n < 0 := squarefree_real_root_neg (P n) (β n) _ hroot
    have hax_lt : a n * x < 0 := by linarith [hb n]
    by_contra hx_neg
    push Not at hx_neg
    have : 0 ≤ a n * x := mul_nonneg_of_nonpos_of_nonpos ha_neg.le hx_neg.le
    linarith

/-! ### Part 2: Doubly Exponential Slope Separation and Bounded-Ratio Window Root Capacity -/

private lemma slope_strict_mono {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ P.card → populationSlope P i ≤ populationSlope P j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hstep : populationSlope P k < populationSlope P (k + 1) := by
      have hx : 2 * (leastPopulationEnergy P k : ℝ) ≤ leastPopulationEnergy P (k + 1) := by
        exact_mod_cast leastPopulationEnergy_double hp (Nat.lt_of_succ_le hj)
      have hy : 0 < (leastPopulationEnergy P k : ℝ) :=
        Nat.cast_pos.mpr (leastPopulationEnergy_pos hp (Nat.lt_of_succ_le hj).le)
      unfold populationSlope populationHalfGap
      rw [Nat.add_sub_cancel]
      linarith only [hx, hy, Nat.cast_nonneg (α := ℝ) (leastPopulationEnergy P (k - 1))]
    exact (ih (Nat.lt_of_succ_le hj).le).trans hstep.le

/-- **Doubly exponential separation of consecutive population slopes:**
for every finite prime set `P` and every `1 ≤ j < P.card`,
`2^(j - 1) ≤ populationSlope P (j + 1) - populationSlope P j`. -/
theorem populationSlope_diff_ge_two_pow {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < P.card) :
    (2 : ℝ) ^ (j - 1) ≤ populationSlope P (j + 1) - populationSlope P j := by
  have hdbl : 2 * (leastPopulationEnergy P j : ℝ) ≤ leastPopulationEnergy P (j + 1) := by
    exact_mod_cast leastPopulationEnergy_double hp hj
  have hpow : (2 : ℝ) ^ j ≤ (leastPopulationEnergy P j : ℝ) := by
    exact_mod_cast population_ground_ge_two_pow hp hj.le
  have hpow_half : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j / 2 := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    ring
  unfold populationSlope populationHalfGap
  rw [Nat.add_sub_cancel, hpow_half]
  linarith only [hdbl, hpow, Nat.cast_nonneg (α := ℝ) (leastPopulationEnergy P (j - 1))]

private lemma squarefreeCardinality_ne_zero (P : Finset ℕ) (β : ℝ) :
    squarefreeCardinalityPolynomial P β ≠ 0 := by
  intro he
  exact lt_irrefl 0 (squarefree_real_root_neg P β 0 (by rw [he]; simp))

private lemma exists_root_in_open_interval_of_opp_sign (F : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hsign : F.eval a * F.eval b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ F.IsRoot x := by
  have hcont : ContinuousOn (fun x : ℝ => F.eval x) (Icc a b) := F.continuous.continuousOn
  rcases lt_trichotomy (F.eval a) 0 with ha_neg | ha0 | ha_pos
  · have hb_pos : 0 < F.eval b := by nlinarith
    have h0_mem : (0 : ℝ) ∈ Icc (F.eval a) (F.eval b) := ⟨ha_neg.le, hb_pos.le⟩
    obtain ⟨x, hxI, hx0⟩ := intermediate_value_Icc hab.le hcont h0_mem
    have hxa : a ≠ x := fun h => ha_neg.ne (h ▸ hx0)
    have hxb : x ≠ b := fun h => hb_pos.ne' (h ▸ hx0)
    exact ⟨x, lt_of_le_of_ne hxI.1 hxa, lt_of_le_of_ne hxI.2 hxb, hx0⟩
  · rw [ha0, zero_mul] at hsign; exact absurd hsign (lt_irrefl 0)
  · have hb_neg : F.eval b < 0 := by nlinarith
    have h0_mem : (0 : ℝ) ∈ Icc (F.eval b) (F.eval a) := ⟨hb_neg.le, ha_pos.le⟩
    obtain ⟨x, hxI, hx0⟩ := intermediate_value_Icc' hab.le hcont h0_mem
    have hxa : a ≠ x := fun h => ha_pos.ne' (h ▸ hx0)
    have hxb : x ≠ b := fun h => hb_neg.ne (h ▸ hx0)
    exact ⟨x, lt_of_le_of_ne hxI.1 hxa, lt_of_le_of_ne hxI.2 hxb, hx0⟩

private lemma card_roots_in_ratio_window_le_of_threshold
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {β₀ β : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (J₀ : ℕ)
    (hsign_all : ∀ j : ℕ, J₀ ≤ j → j ≤ P.card →
      0 < (-1 : ℝ) ^ j *
        (squarefreeCardinalityPolynomial P β).eval (-Real.exp (β * populationSlope P j)))
    {K Y₁ Y₂ : ℝ} (hK : 1 ≤ K) (hY₁ : 0 < Y₁) (hY₁₂ : Y₁ ≤ Y₂) (hratio : Y₂ ≤ K * Y₁) :
    (((squarefreeCardinalityPolynomial P β).roots.filter
        (fun x : ℝ => -Y₂ ≤ x ∧ x ≤ -Y₁)).card) ≤
      J₀ + Nat.log 2 ⌊Real.log K / β₀⌋₊ + 3 := by
  classical
  set F := squarefreeCardinalityPolynomial P β
  set m := P.card
  have hβ_pos : 0 < β := hβ₀.trans_le hβ
  have hF_ne : F ≠ 0 := squarefreeCardinality_ne_zero P β
  have hF_cards : F.roots.card ≤ m :=
    (Polynomial.card_roots' F).trans_eq (squarefreeCardinality_degree P β)
  by_cases hmJ : m < J₀
  · exact ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hF_cards).trans (by omega)
  push Not at hmJ
  set y : ℕ → ℝ := fun j => Real.exp (β * populationSlope P j)
  have hy_strict : ∀ {i j : ℕ}, i < j → j ≤ m → y i < y j := by
    intro i j hij hjm
    have hstep : populationSlope P i < populationSlope P (i + 1) := by
      have hx : 2 * (leastPopulationEnergy P i : ℝ) ≤ leastPopulationEnergy P (i + 1) := by
        exact_mod_cast leastPopulationEnergy_double hp (lt_of_lt_of_le hij hjm)
      have hy0 : 0 < (leastPopulationEnergy P i : ℝ) :=
        Nat.cast_pos.mpr (leastPopulationEnergy_pos hp (lt_of_lt_of_le hij hjm).le)
      unfold populationSlope populationHalfGap
      rw [Nat.add_sub_cancel]
      linarith only [hx, hy0, Nat.cast_nonneg (α := ℝ) (leastPopulationEnergy P (i - 1))]
    have hmono := slope_strict_mono hp (Nat.succ_le_of_lt hij) hjm
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (hstep.trans_le hmono) hβ_pos)
  -- In each interval `(-y (j + 1), -y j)` for `J₀ ≤ j < m`, `F` has at least one root:
  have hex_root : ∀ j ∈ Finset.Ico J₀ m,
      ∃ x : ℝ, -y (j + 1) < x ∧ x < -y j ∧ F.IsRoot x := by
    intro j hj
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hj
    have hs0 := hsign_all j hj_lo hj_hi.le
    have hs1 := hsign_all (j + 1) (by omega) (by omega)
    have hprod_pos : 0 < ((-1 : ℝ) ^ j * F.eval (-y j)) *
        ((-1 : ℝ) ^ (j + 1) * F.eval (-y (j + 1))) := mul_pos hs0 hs1
    have hpow_neg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have hopp : F.eval (-y (j + 1)) * F.eval (-y j) < 0 := by
      have : ((-1 : ℝ) ^ j * F.eval (-y j)) * ((-1 : ℝ) ^ (j + 1) * F.eval (-y (j + 1))) =
          -(F.eval (-y (j + 1)) * F.eval (-y j)) := by
        calc ((-1 : ℝ) ^ j * F.eval (-y j)) * ((-1 : ℝ) ^ (j + 1) * F.eval (-y (j + 1)))
            = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1)) * (F.eval (-y (j + 1)) * F.eval (-y j)) := by ring
          _ = -(F.eval (-y (j + 1)) * F.eval (-y j)) := by rw [hpow_neg]; ring
      linarith
    exact exists_root_in_open_interval_of_opp_sign F
      (neg_lt_neg (hy_strict (Nat.lt_succ_self j) hj_hi)) hopp
  let P_win : ℝ → Prop := fun x => -Y₂ ≤ x ∧ x ≤ -Y₁
  let Q_out : ℕ → Prop := fun j => y (j + 1) ≤ Y₁ ∨ Y₂ ≤ y j
  set S_out := (Finset.Ico J₀ m).filter Q_out
  set S_in := (Finset.Ico J₀ m).filter (fun j => ¬ Q_out j)
  have hpart : S_in.card + S_out.card = m - J₀ := by
    rw [add_comm, Finset.filter_card_add_filter_neg_card_eq_card, Nat.card_Ico]
  -- Select a witness root `w j` for each `j ∈ S_out`:
  let w : ℕ → ℝ := fun j =>
    if h : j ∈ Finset.Ico J₀ m then Classical.choose (hex_root j h) else 0
  have hw_spec : ∀ j ∈ Finset.Ico J₀ m,
      -y (j + 1) < w j ∧ w j < -y j ∧ F.IsRoot (w j) := by
    intro j hj
    dsimp only [w]
    rw [dif_pos hj]
    exact Classical.choose_spec (hex_root j hj)
  have hw_inj : Set.InjOn w (S_out : Set ℕ) := by
    intro i hi j hj hij
    have hiI : i ∈ Finset.Ico J₀ m := (Finset.mem_filter.mp hi).1
    have hjI : j ∈ Finset.Ico J₀ m := (Finset.mem_filter.mp hj).1
    obtain ⟨hi1, hi2, _⟩ := hw_spec i hiI
    obtain ⟨hj1, hj2, _⟩ := hw_spec j hjI
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle : y (i + 1) ≤ y j := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · rw [heq]
        · exact (hy_strict hlt' (Finset.mem_Ico.mp hjI).2.le).le
      linarith
    · rfl
    · have hle : y (j + 1) ≤ y i := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · rw [heq]
        · exact (hy_strict hlt' (Finset.mem_Ico.mp hiI).2.le).le
      linarith
  have hw_img : S_out.image w ⊆ (F.roots.filter (fun x => ¬ P_win x)).toFinset := by
    intro x hx
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjI, hjQ⟩ := Finset.mem_filter.mp hjS
    obtain ⟨hj1, hj2, hjr⟩ := hw_spec j hjI
    rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hF_ne]
    refine ⟨hjr, fun hwin => ?_⟩
    rcases hjQ with hle1 | hge2
    · linarith [hwin.1, hwin.2]
    · linarith [hwin.1, hwin.2]
  have hcard_out : S_out.card ≤ (F.roots.filter (fun x => ¬ P_win x)).card :=
    (Finset.card_image_of_injOn hw_inj).symm.le.trans
      ((Finset.card_le_card hw_img).trans (Multiset.toFinset_card_le _))
  have hroots_split :
      (F.roots.filter P_win).card + (F.roots.filter (fun x => ¬ P_win x)).card = F.roots.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hwin_le_Sin : (F.roots.filter P_win).card ≤ J₀ + S_in.card := by
    omega
  -- Bound `S_in.card` by `Nat.log 2 ⌊Real.log K / β₀⌋₊ + 3`:
  by_cases hSin3 : S_in.card ≤ 2
  · omega
  push Not at hSin3
  have hSin_ne : S_in.Nonempty := Finset.card_pos.mp (by omega)
  set j_min := S_in.min' hSin_ne
  set j_max := S_in.max' hSin_ne
  have hsub_Icc : S_in ⊆ Finset.Icc j_min j_max := fun j hj =>
    Finset.mem_Icc.mpr ⟨S_in.min'_le j hj, S_in.le_max' j hj⟩
  have hcard_Sin_le : S_in.card ≤ j_max + 1 - j_min := by
    simpa only [Nat.card_Icc] using Finset.card_le_card hsub_Icc
  have hj_gap : j_min + 2 ≤ j_max := by omega
  have hj_min_mem : j_min ∈ S_in := S_in.min'_mem hSin_ne
  have hj_max_mem : j_max ∈ S_in := S_in.max'_mem hSin_ne
  obtain ⟨hj_min_I, hj_min_in⟩ := Finset.mem_filter.mp hj_min_mem
  obtain ⟨hj_max_I, hj_max_in⟩ := Finset.mem_filter.mp hj_max_mem
  push Not at hj_min_in hj_max_in
  have hj_max_lt_m : j_max < m := (Finset.mem_Ico.mp hj_max_I).2
  have hY1_lt : Y₁ < y (j_max - 1) := by
    refine hj_min_in.1.trans_le ?_
    rcases eq_or_lt_of_le (show j_min + 1 ≤ j_max - 1 by omega) with heq | hlt
    · rw [heq]
    · exact (hy_strict hlt (by omega)).le
  have hy_lt_Y2 : y j_max < Y₂ := hj_max_in.2
  have hexp_diff : Real.exp (β * (populationSlope P j_max - populationSlope P (j_max - 1))) <
      K := by
    have hquot : y j_max / y (j_max - 1) < Y₂ / Y₁ := by
      have hy_prev_pos : 0 < y (j_max - 1) := Real.exp_pos _
      rw [div_lt_div_iff₀ hy_prev_pos hY₁]
      exact mul_lt_mul'' hy_lt_Y2 hY1_lt (Real.exp_pos _).le hY₁.le
    have hexp_eq : y j_max / y (j_max - 1) =
        Real.exp (β * (populationSlope P j_max - populationSlope P (j_max - 1))) := by
      dsimp only [y]; rw [← Real.exp_sub]; congr 1; ring
    rw [← hexp_eq]
    exact hquot.trans_le ((div_le_iff₀ hY₁).mpr hratio)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hlog_lt : β * (populationSlope P j_max - populationSlope P (j_max - 1)) < Real.log K := by
    rw [← Real.log_exp (β * (populationSlope P j_max - populationSlope P (j_max - 1)))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_diff
  have hsl_ge : (2 : ℝ) ^ (j_max - 2) ≤
      populationSlope P j_max - populationSlope P (j_max - 1) := by
    have h1 := populationSlope_diff_ge_two_pow hp (j := j_max - 1) (by omega) (by omega)
    simpa only [show j_max - 1 + 1 = j_max by omega,
      show j_max - 1 - 1 = j_max - 2 by omega] using h1
  have hpow_le_div : (2 : ℝ) ^ (j_max - 2) ≤ Real.log K / β₀ := by
    rw [le_div_iff₀ hβ₀]
    calc (2 : ℝ) ^ (j_max - 2) * β₀
        ≤ (populationSlope P j_max - populationSlope P (j_max - 1)) * β :=
          mul_le_mul hsl_ge hβ hβ₀.le
            ((pow_nonneg zero_le_two _).trans hsl_ge)
      _ = β * (populationSlope P j_max - populationSlope P (j_max - 1)) := mul_comm _ _
      _ ≤ Real.log K := hlog_lt.le
  have hnat_pow : 2 ^ (j_max - 2) ≤ ⌊Real.log K / β₀⌋₊ :=
    Nat.le_floor (by
      exact (show ((2 ^ (j_max - 2) : ℕ) : ℝ) = (2 : ℝ) ^ (j_max - 2) by push_cast; rfl).trans_le
        hpow_le_div)
  have hj_log : j_max - 2 ≤ Nat.log 2 ⌊Real.log K / β₀⌋₊ :=
    Nat.le_log_of_pow_le one_lt_two hnat_pow
  omega

/-- **Uniform bounded-ratio window root capacity above any positive inverse-temperature floor:**
for every `β₀ > 0` and every ratio `K ≥ 1`, there exists an explicit `J₀ : ℕ` (depending only on
`β₀`) such that for every finite prime set `P`, every `β ≥ β₀`, and every `0 < Y₁ ≤ Y₂ ≤ K * Y₁`,
`squarefreeCardinalityPolynomial P β` has at most `J₀ + Nat.log 2 ⌊Real.log K / β₀⌋₊ + 3` roots
(counted with multiplicity) in `[−Y₂, −Y₁]`. -/
theorem card_roots_squarefreeCardinality_ratio_window_le
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ J₀ : ℕ, ∀ {P : Finset ℕ}, (∀ p ∈ P, Nat.Prime p) →
      ∀ {β K Y₁ Y₂ : ℝ}, β₀ ≤ β → 1 ≤ K → 0 < Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ K * Y₁ →
        (((squarefreeCardinalityPolynomial P β).roots.filter
            (fun x : ℝ => -Y₂ ≤ x ∧ x ≤ -Y₁)).card) ≤
          J₀ + Nat.log 2 ⌊Real.log K / β₀⌋₊ + 3 := by
  let u := (1 - Real.exp (-β₀)) / 2
  have hu : 0 < u := half_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ₀)))
  obtain ⟨n, hn⟩ := exists_nat_gt ((-Real.log u) * 2 / β₀)
  have hpow : ∀ k : ℕ, k ≤ 2 ^ k := fun k => (Nat.lt_two_pow_self (n := k)).le
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow n
  have hlog := (div_lt_iff₀ hβ₀).mp (hn.trans_le hle)
  have he := Real.exp_lt_exp.mpr (show -β₀ * ((2 : ℝ) ^ n / 2) < Real.log u by linarith only [hlog])
  rw [Real.exp_log hu] at he
  refine ⟨n + 1, fun {P} hp {β K Y₁ Y₂} hβ hK hY₁ hY₁₂ hratio =>
    card_roots_in_ratio_window_le_of_threshold hp hβ₀ hβ (n + 1) (fun j hj1 hj2 => ?_)
      hK hY₁ hY₁₂ hratio⟩
  have hβ_pos : 0 < β := hβ₀.trans_le hβ
  refine squarefree_negative_activity_sign hp hj2 hβ_pos ?_
  have he_pop : (2 : ℝ) ^ n ≤ leastPopulationEnergy P (j - 1) := by
    exact_mod_cast (Nat.pow_le_pow_right zero_lt_two (by omega : n ≤ j - 1)).trans
      (population_ground_ge_two_pow hp (j := j - 1) (by omega))
  have hd : (2 : ℝ) ^ n / 2 ≤ populationHalfGap P j :=
    div_le_div_of_nonneg_right he_pop zero_le_two
  have hexp_le : Real.exp (-β * populationHalfGap P j) ≤ Real.exp (-β₀ * ((2 : ℝ) ^ n / 2)) :=
    Real.exp_le_exp.mpr (by
      have h1 : β₀ * ((2 : ℝ) ^ n / 2) ≤ β * populationHalfGap P j :=
        mul_le_mul hβ hd (by positivity) hβ_pos.le
      linarith)
  have h1_exp : 1 - Real.exp (-β₀) ≤ 1 - Real.exp (-β) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  dsimp only [u] at he
  linarith

/-- **Explicit cold-regime (`β ≥ 2 log 3`) doubly logarithmic window root capacity:**
for every finite prime set `P`, every `β ≥ 2 log 3`, and every `0 < Y₁ ≤ Y₂ ≤ K * Y₁` (`K ≥ 1`),
`squarefreeCardinalityPolynomial P β` has at most
`Nat.log 2 ⌊Real.log K / (2 * Real.log 3)⌋₊ + 3` roots in `[−Y₂, −Y₁]`. -/
theorem card_roots_squarefreeCardinality_cold_ratio_window_le
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {β K Y₁ Y₂ : ℝ} (hβ : 2 * Real.log 3 ≤ β)
    (hK : 1 ≤ K) (hY₁ : 0 < Y₁) (hY₁₂ : Y₁ ≤ Y₂) (hratio : Y₂ ≤ K * Y₁) :
    (((squarefreeCardinalityPolynomial P β).roots.filter
        (fun x : ℝ => -Y₂ ≤ x ∧ x ≤ -Y₁)).card) ≤
      Nat.log 2 ⌊Real.log K / (2 * Real.log 3)⌋₊ + 3 := by
  have hβ₀ : 0 < 2 * Real.log 3 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  have hβ_pos : 0 < β := hβ₀.trans_le hβ
  have h0 := card_roots_in_ratio_window_le_of_threshold hp hβ₀ hβ 0 (fun j _ hj2 => by
    refine squarefree_negative_activity_sign hp hj2 hβ_pos ?_
    have he_pop : (1 : ℝ) ≤ leastPopulationEnergy P (j - 1) := by
      exact_mod_cast leastPopulationEnergy_pos hp (j := j - 1) (by omega)
    have hd : (1 : ℝ) / 2 ≤ populationHalfGap P j :=
      div_le_div_of_nonneg_right he_pop zero_le_two
    have hexp1 : Real.exp (-β * populationHalfGap P j) ≤ Real.exp (-β / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (-β / 2) ≤ (3 : ℝ)⁻¹ := by
      have h := Real.exp_le_exp.mpr (show -β / 2 ≤ -Real.log 3 by linarith)
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h
    have hexp3 : Real.exp (-β) < Real.exp (-β / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith) hK hY₁ hY₁₂ hratio
  simpa only [zero_add] using h0

/-! ### Part 3: Unbounded Dyadic-Annulus `XiC` Multiplicity and Full Affine / Symmetrized `W1C` Obstruction -/

/-- Finite set of `XiC` zero locations in the dyadic annulus `2^n ≤ ‖w‖ < 2^(n + 1)`. -/
def xiAnnulusSupport (n : ℕ) : Finset ℂ :=
  ((xiC_zeros_closedBall_finite 0 ((2 : ℝ) ^ (n + 1))).toFinset).filter
    (fun w : ℂ => (2 : ℝ) ^ n ≤ ‖w‖ ∧ ‖w‖ < (2 : ℝ) ^ (n + 1))

/-- Total analytic zero multiplicity of `XiC` in the dyadic annulus `2^n ≤ ‖w‖ < 2^(n + 1)`. -/
def xiAnnulusMultiplicity (n : ℕ) : ℕ :=
  ∑ w ∈ xiAnnulusSupport n, (analyticOrderAt XiC w).toNat

private lemma mem_xiAnnulusSupport_iff (n : ℕ) (w : ℂ) :
    w ∈ xiAnnulusSupport n ↔ XiC w = 0 ∧ (2 : ℝ) ^ n ≤ ‖w‖ ∧ ‖w‖ < (2 : ℝ) ^ (n + 1) := by
  unfold xiAnnulusSupport
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sep_iff,
    Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨⟨_, hz⟩, hlo, hhi⟩ => ⟨hz, hlo, hhi⟩,
    fun ⟨hz, hlo, hhi⟩ => ⟨⟨hhi.le, hz⟩, hlo, hhi⟩⟩

/-- **Unbounded dyadic-annulus zero multiplicity of `XiC`:**
because `∑_{q : XiZeroCopy} 1 / ‖xiSpectralPoint q‖ = ∞`, for every `N₀, M : ℕ` there exists
`n ≥ N₀` whose dyadic annulus `2^n ≤ ‖w‖ < 2^(n + 1)` carries `xiAnnulusMultiplicity n > M`. -/
theorem exists_xiAnnulusMultiplicity_gt (N₀ M : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ M < xiAnnulusMultiplicity n := by
  classical
  by_contra! hle
  set N₁ : ℕ := max N₀ 1
  have hN₀_le : N₀ ≤ N₁ := le_max_left _ _
  have hN₁_ge1 : 1 ≤ N₁ := le_max_right _ _
  have hcore_fin : {q : XiZeroCopy | ‖xiSpectralPoint q‖ < (2 : ℝ) ^ N₁}.Finite := by
    have hev := (tendsto_atTop.mp tendsto_norm_xiSpectralPoint_cofinite) ((2 : ℝ) ^ N₁)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun q hq hge => not_lt.mpr hge hq
  set S_core : Finset XiZeroCopy := hcore_fin.toFinset
  set B_core : ℝ := ∑ q ∈ S_core, 1 / ‖xiSpectralPoint q‖
  -- Bound the cardinality of any finite subset of `XiZeroCopy` in dyadic shell `n`:
  have hshell_card : ∀ (s : Finset XiZeroCopy) (n : ℕ), N₁ ≤ n →
      (s.filter (fun q => (2 : ℝ) ^ n ≤ ‖xiSpectralPoint q‖ ∧
        ‖xiSpectralPoint q‖ < (2 : ℝ) ^ (n + 1))).card ≤ M := by
    intro s n hn1
    set sf := s.filter (fun q => (2 : ℝ) ^ n ≤ ‖xiSpectralPoint q‖ ∧
      ‖xiSpectralPoint q‖ < (2 : ℝ) ^ (n + 1))
    let Target := Σ w : {w : ℂ // w ∈ xiAnnulusSupport n}, Fin ((analyticOrderAt XiC w.1).toNat)
    have hmem_ann : ∀ q ∈ sf, xiSpectralPoint q ∈ xiAnnulusSupport n := by
      intro q hq
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hq
      exact (mem_xiAnnulusSupport_iff n _).mpr ⟨XiC_xiSpectralPoint_eq_zero q, hlo, hhi⟩
    have hord_eq : ∀ q : XiZeroCopy,
        Int.toNat ((MeromorphicOn.divisor xi Set.univ) (q.1 : ℂ)) =
          (analyticOrderAt XiC (xiSpectralPoint q)).toNat := by
      intro q
      have h1 := XiC_analyticOrderAt_support q.1
      rw [← xiSpectralPoint_eq_support] at h1
      rw [h1]; rfl
    let φ : {q : XiZeroCopy // q ∈ sf} → Target := fun q =>
      ⟨⟨xiSpectralPoint q.1, hmem_ann q.1 q.2⟩,
        ⟨q.1.2.val, (hord_eq q.1) ▸ q.1.2.isLt⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ h
      have hw : xiSpectralPoint q₁.1 = xiSpectralPoint q₂.1 :=
        congrArg (fun x : Target => x.1.1) h
      have hρ_val : (q₁.1.1 : ℂ) = (q₂.1.1 : ℂ) := by
        unfold xiSpectralPoint at hw
        have hsub := mul_right_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hw
        exact sub_left_injective hsub
      have hρ : q₁.1.1 = q₂.1.1 := Subtype.ext hρ_val
      have hidx : q₁.1.2.val = q₂.1.2.val := by
        have := (Sigma.mk.inj_iff.mp h).2
        have hval := congrArg Fin.val (eq_of_heq this)
        exact hval
      apply Subtype.ext
      rcases q₁ with ⟨⟨ρ₁, i₁⟩, _⟩
      rcases q₂ with ⟨⟨ρ₂, i₂⟩, _⟩
      dsimp only at hρ hidx
      subst hρ
      exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext hidx)⟩
    have hcard_le := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe] at hcard_le
    have hT_card : Fintype.card Target = xiAnnulusMultiplicity n := by
      dsimp only [Target, xiAnnulusMultiplicity]
      rw [Fintype.card_sigma, Finset.univ_eq_attach]
      simp only [Fintype.card_fin]
      exact Finset.sum_attach (xiAnnulusSupport n) (fun w => (analyticOrderAt XiC w).toNat)
    rw [hT_card] at hcard_le
    exact hcard_le.trans (hle n (hN₀_le.trans hn1))
  -- Deduce `Summable (fun q : XiZeroCopy => 1 / ‖xiSpectralPoint q‖)` via `summable_of_sum_le`:
  have hsum : Summable (fun q : XiZeroCopy => 1 / ‖xiSpectralPoint q‖) := by
    refine summable_of_sum_le (c := B_core + 2 * (M : ℝ))
      (fun q => by have := norm_pos_iff.mpr (xiSpectralPoint_ne_zero q); positivity) (fun s => ?_)
    set s_lo := s.filter (fun q => ‖xiSpectralPoint q‖ < (2 : ℝ) ^ N₁)
    set s_hi := s.filter (fun q => ¬ ‖xiSpectralPoint q‖ < (2 : ℝ) ^ N₁)
    have hsplit : (∑ q ∈ s, 1 / ‖xiSpectralPoint q‖) =
        (∑ q ∈ s_lo, 1 / ‖xiSpectralPoint q‖) + (∑ q ∈ s_hi, 1 / ‖xiSpectralPoint q‖) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hlo_le : (∑ q ∈ s_lo, 1 / ‖xiSpectralPoint q‖) ≤ B_core := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
      exact hcore_fin.mem_toFinset.mpr (Finset.mem_filter.mp hq).2
    have hhi_le : (∑ q ∈ s_hi, 1 / ‖xiSpectralPoint q‖) ≤ 2 * (M : ℝ) := by
      let sh : XiZeroCopy → ℕ := fun q => Nat.log 2 ⌊‖xiSpectralPoint q‖⌋₊
      set K_hi : ℕ := s_hi.sup sh + N₁
      have hmaps : ∀ q ∈ s_hi, sh q ∈ Finset.Icc N₁ K_hi := by
        intro q hq
        have hge : (2 : ℝ) ^ N₁ ≤ ‖xiSpectralPoint q‖ := not_lt.mp (Finset.mem_filter.mp hq).2
        have hnat_pow : 2 ^ N₁ ≤ ⌊‖xiSpectralPoint q‖⌋₊ :=
          Nat.le_floor (by exact (show ((2 ^ N₁ : ℕ) : ℝ) = (2 : ℝ) ^ N₁ by push_cast; rfl).trans_le hge)
        have hlo_sh : N₁ ≤ sh q := Nat.le_log_of_pow_le one_lt_two hnat_pow
        have hhi_sh : sh q ≤ K_hi := (Finset.le_sup hq).trans (Nat.le_add_right _ _)
        exact Finset.mem_Icc.mpr ⟨hlo_sh, hhi_sh⟩
      have hbounds : ∀ q ∈ s_hi,
          (2 : ℝ) ^ (sh q) ≤ ‖xiSpectralPoint q‖ ∧ ‖xiSpectralPoint q‖ < (2 : ℝ) ^ (sh q + 1) := by
        intro q hq
        have hge : (2 : ℝ) ^ N₁ ≤ ‖xiSpectralPoint q‖ := not_lt.mp (Finset.mem_filter.mp hq).2
        have hge2 : (2 : ℝ) ≤ ‖xiSpectralPoint q‖ :=
          (pow_le_pow_right₀ one_le_two hN₁_ge1).trans (by simpa using hge)
        have hfl_pos : 0 < ⌊‖xiSpectralPoint q‖⌋₊ := Nat.floor_pos.mpr (by linarith)
        have h1 : (2 : ℝ) ^ (sh q) ≤ (⌊‖xiSpectralPoint q‖⌋₊ : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hfl_pos.ne'
        have h2 : (⌊‖xiSpectralPoint q‖⌋₊ : ℝ) ≤ ‖xiSpectralPoint q‖ :=
          Nat.floor_le (by linarith)
        have h3 : ‖xiSpectralPoint q‖ < (⌊‖xiSpectralPoint q‖⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h4 : (⌊‖xiSpectralPoint q‖⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (sh q + 1) := by
          have hn : ⌊‖xiSpectralPoint q‖⌋₊ + 1 ≤ 2 ^ (sh q + 1) :=
            Nat.lt_pow_succ_log_self one_lt_two _
          exact_mod_cast hn
        exact ⟨h1.trans h2, h3.trans_le h4⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ n ∈ Finset.Icc N₁ K_hi,
              ∑ q ∈ s_hi.filter (fun q => sh q = n), 1 / ‖xiSpectralPoint q‖
          ≤ ∑ n ∈ Finset.Icc N₁ K_hi, (M : ℝ) * ((1 / 2 : ℝ) ^ n) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : N₁ ≤ n := (Finset.mem_Icc.mp hn).1
            have hsub_f : s_hi.filter (fun q => sh q = n) ⊆
                s.filter (fun q => (2 : ℝ) ^ n ≤ ‖xiSpectralPoint q‖ ∧
                  ‖xiSpectralPoint q‖ < (2 : ℝ) ^ (n + 1)) := by
              intro q hq
              obtain ⟨hq_hi, hqn⟩ := Finset.mem_filter.mp hq
              obtain ⟨hb1, hb2⟩ := hbounds q hq_hi
              rw [hqn] at hb1 hb2
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq_hi).1, hb1, hb2⟩
            calc ∑ q ∈ s_hi.filter (fun q => sh q = n), 1 / ‖xiSpectralPoint q‖
                ≤ ∑ _q ∈ s_hi.filter (fun q => sh q = n), ((1 / 2 : ℝ) ^ n) := by
                  refine Finset.sum_le_sum fun q hq => ?_
                  obtain ⟨hq_hi, rfl⟩ := Finset.mem_filter.mp hq
                  rw [one_div_pow]
                  exact one_div_le_one_div_of_le (by positivity) (hbounds q hq_hi).1
              _ = ((s_hi.filter (fun q => sh q = n)).card : ℝ) * ((1 / 2 : ℝ) ^ n) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (M : ℝ) * ((1 / 2 : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_right
                    (Nat.cast_le.mpr ((Finset.card_le_card hsub_f).trans (hshell_card s n hn1)))
                    (by positivity)
        _ ≤ ∑ n ∈ Finset.range (K_hi + 1), (M : ℝ) * ((1 / 2 : ℝ) ^ n) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
        _ = (M : ℝ) * ∑ n ∈ Finset.range (K_hi + 1), ((1 / 2 : ℝ) ^ n) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (M : ℝ) := by
            have hgeom : (∑ n ∈ Finset.range (K_hi + 1), ((1 / 2 : ℝ) ^ n)) ≤ 2 := by
              have hsum_g := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) < 1))
              have hle_t := hsum_g.summable.sum_le_tsum (Finset.range (K_hi + 1))
                (fun _ _ => by positivity)
              rw [hsum_g.tsum_eq] at hle_t
              norm_num at hle_t
              exact hle_t
            nlinarith [Nat.cast_nonneg (α := ℝ) M]
    exact add_le_add hlo_le hhi_le
  exact not_summable_inv_norm_xiSpectralPoint hsum

private lemma exists_XiC_zeroFree_radius_in_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ ∀ z : ℂ, ‖z‖ = r → XiC z ≠ 0 := by
  classical
  set Z := (xiC_zeros_closedBall_finite 0 b).toFinset
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have hfin : ((Z.image fun z : ℂ => ‖z‖) : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨r, hrI, hr_not⟩ := (hinf.diff hfin).nonempty
  refine ⟨r, hrI.1, hrI.2, fun z hzr hz0 => hr_not ?_⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨z, ?_, hzr⟩
  rw [Set.Finite.mem_toFinset, Set.mem_sep_iff, Metric.mem_closedBall, dist_zero_right, hzr]
  exact ⟨hrI.2.le, hz0⟩

private lemma XiC_orderAt_ne_top (w : ℂ) : analyticOrderAt XiC w ≠ ⊤ := by
  intro htop
  have hev := analyticOrderAt_eq_top.mp htop
  have h0 := XiC_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ w) hev (Set.mem_univ 0)
  exact XiC_zero_ne h0

private lemma windingNumber_XiC_ratio_sq_circle {r : ℝ} (hr : 0 < r)
    (havoid : ∀ z : ℂ, ‖z‖ = r → XiC z ≠ 0) :
    ∃ t : Finset ℂ, (∀ w : ℂ, w ∈ t ↔ ‖w‖ < r ∧ XiC w = 0) ∧
      windingNumber (fun θ : ℝ =>
          (XiC (↑r * Complex.exp (Complex.I * ↑θ)) / XiC 0) *
            (XiC (-(↑r * Complex.exp (Complex.I * ↑θ))) / XiC 0))
        0 (2 * Real.pi) =
      2 * ∑ w ∈ t, ((analyticOrderAt XiC w).toNat : ℤ) := by
  classical
  set Z₀ : Finset ℂ := (xiC_zeros_closedBall_finite 0 (r + 1)).toFinset
  have hmemZ₀ : ∀ z : ℂ, z ∈ Z₀ ↔ z ∈ Metric.closedBall (0 : ℂ) (r + 1) ∧ XiC z = 0 := by
    intro z; rw [Set.Finite.mem_toFinset, Set.mem_sep_iff]
  set t : Finset ℂ := Z₀.filter (fun z : ℂ => ‖z‖ < r)
  have hmemt : ∀ w : ℂ, w ∈ t ↔ ‖w‖ < r ∧ XiC w = 0 := by
    intro w; rw [Finset.mem_filter, hmemZ₀, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨⟨_, hz⟩, hlt⟩ => ⟨hlt, hz⟩, fun ⟨hlt, hz⟩ => ⟨⟨by linarith, hz⟩, hlt⟩⟩
  set Zpos : Finset ℂ := Z₀.filter (fun z : ℂ => r < ‖z‖)
  obtain ⟨R, hrR, hRle, hgap⟩ : ∃ R : ℝ, r < R ∧ R ≤ r + 1 ∧ ∀ z ∈ Zpos, R ≤ ‖z‖ := by
    rcases Zpos.eq_empty_or_nonempty with he | hne
    · exact ⟨r + 1, by linarith, le_rfl, fun z hz => absurd (he ▸ hz) (by simp)⟩
    · have hlt : r < Zpos.inf' hne (fun z => ‖z‖) := by
        rw [Finset.lt_inf'_iff]; intro z hz; exact (Finset.mem_filter.mp hz).2
      have hle : Zpos.inf' hne (fun z => ‖z‖) ≤ r + 1 := by
        obtain ⟨z₀, hz₀⟩ := hne
        refine (Finset.inf'_le _ hz₀).trans ?_
        have h1 := (Finset.mem_filter.mp hz₀).1
        rw [hmemZ₀, Metric.mem_closedBall, dist_zero_right] at h1
        exact h1.1
      refine ⟨(r + Zpos.inf' hne (fun z => ‖z‖)) / 2, by linarith, by linarith, fun z hz => ?_⟩
      have := Finset.inf'_le (fun z => ‖z‖) hz; linarith
  have htU : ∀ w ∈ t, w ∈ Metric.ball (0 : ℂ) R := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right]; linarith [(hmemt w).mp hw |>.1]
  have hzeros : ∀ z ∈ Metric.ball (0 : ℂ) R, XiC z = 0 → z ∈ t := by
    intro z hz hxi
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [hmemt]; refine ⟨?_, hxi⟩
    by_contra hge
    push Not at hge
    have hgt : r < ‖z‖ := lt_of_le_of_ne hge (fun heq => havoid z heq.symm hxi)
    have hzZ : z ∈ Zpos := by
      rw [Finset.mem_filter, hmemZ₀, Metric.mem_closedBall, dist_zero_right]
      exact ⟨⟨by linarith, hxi⟩, hgt⟩
    linarith [hgap z hzZ]
  obtain ⟨h, hha, hh0, hfact⟩ := exists_multi_peel_orders (f := XiC) isOpen_ball
    (XiC_analytic.mono (Set.subset_univ _)) t htU hzeros (fun w _ => XiC_orderAt_ne_top w)
  have hap := windingNumber_argument_principle t (fun w => w)
    (fun w => (analyticOrderAt XiC w).toNat) (f := XiC) (g := h) (c := 0) (r := r) (R := R)
    hrR hr (fun w hw => by simpa only [sub_zero] using ((hmemt w).mp hw).1)
    hha.continuousOn hh0 hfact
  simp only [zero_add] at hap
  have hX0 : XiC 0 ≠ 0 := XiC_zero_ne
  have hnorm_circ : ∀ θ : ℝ, ‖(↑r : ℂ) * Complex.exp (Complex.I * ↑θ)‖ = r := fun θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
    simp [Complex.mul_re]
  have hccl : (↑r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) =
      (↑r : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) * Real.pi : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show (Complex.I * (((2 : ℝ) * Real.pi : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have hL_xi : IsLoop (fun θ : ℝ => XiC (↑r * Complex.exp (Complex.I * ↑θ))) 0 (2 * Real.pi) :=
    ⟨XiC_differentiable.continuous.comp (by fun_prop),
      fun θ => havoid _ (hnorm_circ θ), by dsimp only; rw [hccl]⟩
  have hL_c : IsLoop (fun _ : ℝ => (XiC 0)⁻¹) 0 (2 * Real.pi) :=
    ⟨continuous_const, fun _ => inv_ne_zero hX0, rfl⟩
  have hL_G : IsLoop (fun θ : ℝ => XiC (↑r * Complex.exp (Complex.I * ↑θ)) / XiC 0)
      0 (2 * Real.pi) := by
    simpa only [div_eq_mul_inv] using
      (⟨hL_xi.continuous.mul continuous_const,
        fun θ => mul_ne_zero (hL_xi.nonzero θ) (inv_ne_zero hX0),
        by dsimp only; rw [hccl]⟩ :
        IsLoop (fun θ : ℝ => XiC (↑r * Complex.exp (Complex.I * ↑θ)) * (XiC 0)⁻¹)
          0 (2 * Real.pi))
  have hw_G : windingNumber (fun θ : ℝ => XiC (↑r * Complex.exp (Complex.I * ↑θ)) / XiC 0)
      0 (2 * Real.pi) = ∑ w ∈ t, ((analyticOrderAt XiC w).toNat : ℤ) := by
    have hfun : (fun θ : ℝ => XiC (↑r * Complex.exp (Complex.I * ↑θ)) / XiC 0) =
        (fun θ : ℝ => XiC (↑r * Complex.exp (Complex.I * ↑θ)) * (XiC 0)⁻¹) := by
      funext θ; rw [div_eq_mul_inv]
    rw [hfun, windingNumber_mul hL_xi hL_c, hap, windingNumber_const (inv_ne_zero hX0), add_zero]
  refine ⟨t, hmemt, ?_⟩
  have hsq_eq : (fun θ : ℝ =>
      (XiC (↑r * Complex.exp (Complex.I * ↑θ)) / XiC 0) *
        (XiC (-(↑r * Complex.exp (Complex.I * ↑θ))) / XiC 0)) =
      (fun θ : ℝ => (XiC (↑r * Complex.exp (Complex.I * ↑θ)) / XiC 0) ^ (2 : ℕ)) := by
    funext θ; rw [XiC_even, sq]
  rw [hsq_eq, windingNumber_pow hL_G 2, hw_G]
  ring

private lemma windingNumber_monic_prod_circle (s : Multiset ℝ) {r : ℝ} (hr : 0 < r)
    (havoid : ∀ a ∈ s, |a| ≠ r) :
    IsLoop (fun θ : ℝ =>
      polyEvalC ((s.map fun a => X - C a).prod) (↑r * Complex.exp (Complex.I * ↑θ)))
      0 (2 * Real.pi) ∧
    windingNumber (fun θ : ℝ =>
      polyEvalC ((s.map fun a => X - C a).prod) (↑r * Complex.exp (Complex.I * ↑θ)))
      0 (2 * Real.pi) =
      (((s.filter (fun a : ℝ => |a| < r)).card : ℕ) : ℤ) := by
  classical
  have hnorm_circ : ∀ θ : ℝ, ‖(↑r : ℂ) * Complex.exp (Complex.I * ↑θ)‖ = r := fun θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
    simp [Complex.mul_re]
  have hccl : (↑r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) =
      (↑r : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) * Real.pi : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show (Complex.I * (((2 : ℝ) * Real.pi : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  induction s using Multiset.induction with
  | empty =>
    refine ⟨⟨by simp [polyEvalC]; fun_prop, fun _ => by simp [polyEvalC], by simp [polyEvalC]⟩, ?_⟩
    simpa [polyEvalC] using windingNumber_const one_ne_zero 0 (2 * Real.pi)
  | cons a u ih =>
    have ha_ne : |a| ≠ r := havoid a (Multiset.mem_cons_self a u)
    obtain ⟨hLu, hw_u⟩ := ih fun b hb => havoid b (Multiset.mem_cons_of_mem hb)
    have hLa : IsLoop (fun θ : ℝ => (↑r * Complex.exp (Complex.I * ↑θ)) - (a : ℂ))
        0 (2 * Real.pi) := by
      refine ⟨by fun_prop, fun θ h0 => ?_, by dsimp only; rw [hccl]⟩
      have heq : (↑r : ℂ) * Complex.exp (Complex.I * ↑θ) = (a : ℂ) := sub_eq_zero.mp h0
      have hn := hnorm_circ θ
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at hn
      exact ha_ne hn
    have hfun : (fun θ : ℝ =>
        polyEvalC (((a ::ₘ u).map fun b => X - C b).prod) (↑r * Complex.exp (Complex.I * ↑θ))) =
      (fun θ : ℝ => ((↑r * Complex.exp (Complex.I * ↑θ)) - (a : ℂ)) *
        polyEvalC ((u.map fun b => X - C b).prod) (↑r * Complex.exp (Complex.I * ↑θ))) := by
      funext θ
      rw [Multiset.map_cons, Multiset.prod_cons, polyEvalC_mul, polyEvalC_X_sub_C]
    have hL_prod : IsLoop (fun θ : ℝ =>
        polyEvalC (((a ::ₘ u).map fun b => X - C b).prod) (↑r * Complex.exp (Complex.I * ↑θ)))
        0 (2 * Real.pi) := by
      rw [hfun]
      exact ⟨hLa.continuous.mul hLu.continuous,
        fun θ => mul_ne_zero (hLa.nonzero θ) (hLu.nonzero θ),
        by dsimp only; rw [hLa.closed, hLu.closed]⟩
    refine ⟨hL_prod, ?_⟩
    rw [hfun, windingNumber_mul hLa hLu, hw_u, Multiset.filter_cons]
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · rw [if_pos hlt, Multiset.card_cons, Nat.cast_succ]
      have h1 : windingNumber (fun θ : ℝ => (↑r * Complex.exp (Complex.I * ↑θ)) - (a : ℂ))
          0 (2 * Real.pi) = 1 := by
        simpa only [zero_add] using windingNumber_linear_enclosing (c := 0) (ρ := (a : ℂ)) hr
          (by simpa only [sub_zero, Complex.norm_real, Real.norm_eq_abs] using hlt)
      rw [h1]; ring
    · rw [if_neg (not_lt.mpr hgt.le)]
      have h0 : windingNumber (fun θ : ℝ => (↑r * Complex.exp (Complex.I * ↑θ)) - (a : ℂ))
          0 (2 * Real.pi) = 0 := by
        simpa only [zero_add] using windingNumber_nonvanishing_disc
          (g := fun z : ℂ => z - (a : ℂ)) (c := 0) (r := r) (R := |a|) hgt hr.le
          (by fun_prop) (fun z hz hsub => by
            rw [Metric.mem_ball, dist_zero_right] at hz
            have heq : z = (a : ℂ) := sub_eq_zero.mp hsub
            rw [heq, Complex.norm_real, Real.norm_eq_abs] at hz
            exact lt_irrefl |a| hz)
      rw [h0, zero_add]

private lemma windingNumber_split_poly_circle {q : ℝ[X]} (hq : q.Splits) {r : ℝ} (hr : 0 < r)
    (havoid : ∀ z : ℂ, ‖z‖ = r → polyEvalC q z ≠ 0) :
    windingNumber (fun θ : ℝ => polyEvalC q (↑r * Complex.exp (Complex.I * ↑θ)))
      0 (2 * Real.pi) =
    (((q.roots.filter (fun a : ℝ => |a| < r)).card : ℕ) : ℤ) := by
  have hnorm_circ : ∀ θ : ℝ, ‖(↑r : ℂ) * Complex.exp (Complex.I * ↑θ)‖ = r := fun θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
    simp [Complex.mul_re]
  have hq_ne : q ≠ 0 := fun h => havoid (↑r * Complex.exp (Complex.I * (0 : ℝ))) (hnorm_circ 0)
    (by simp [h, polyEvalC])
  have hfac := hq.eq_prod_roots
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hroots_avoid : ∀ a ∈ q.roots, |a| ≠ r := fun a ha heq => by
    have hroot : q.eval a = 0 := (mem_roots hq_ne).mp ha
    have hz0 : polyEvalC q (a : ℂ) = 0 := by rw [polyEvalC_ofReal, hroot, Complex.ofReal_zero]
    exact havoid (a : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, heq]) hz0
  obtain ⟨hLP, hwP⟩ := windingNumber_monic_prod_circle q.roots hr hroots_avoid
  have hLc : IsLoop (fun _ : ℝ => (q.leadingCoeff : ℂ)) 0 (2 * Real.pi) :=
    ⟨continuous_const, fun _ => Complex.ofReal_ne_zero.mpr hlc, rfl⟩
  have hfun : (fun θ : ℝ => polyEvalC q (↑r * Complex.exp (Complex.I * ↑θ))) =
      (fun θ : ℝ => (q.leadingCoeff : ℂ) *
        polyEvalC ((q.roots.map fun a => X - C a).prod) (↑r * Complex.exp (Complex.I * ↑θ))) := by
    funext θ
    conv_lhs => rw [hfac]
    rw [polyEvalC_mul, polyEvalC_C]
  rw [hfun, windingNumber_mul hLc hLP,
    windingNumber_const (Complex.ofReal_ne_zero.mpr hlc), zero_add, hwP]

private lemma eventually_card_roots_annulus_ge_of_tendsto_XiC_sq
    {Q : ℕ → ℝ[X]} (hQ_split : ∀ k, (Q k).Splits)
    (hconv : TendstoLocallyUniformly (fun k => polyEvalC (Q k))
      (fun z => (XiC z / XiC 0) * (XiC (-z) / XiC 0)) atTop)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ r₁ r₂ : ℝ, (2 : ℝ) ^ (n - 1) < r₁ ∧ r₁ < (2 : ℝ) ^ n ∧
      (2 : ℝ) ^ (n + 1) < r₂ ∧ r₂ < (2 : ℝ) ^ (n + 2) ∧
      ∀ᶠ k in atTop,
        2 * xiAnnulusMultiplicity n ≤
          ((Q k).roots.filter (fun a : ℝ => r₁ < |a| ∧ |a| < r₂)).card := by
  have hlo1 : (2 : ℝ) ^ (n - 1) < (2 : ℝ) ^ n :=
    pow_lt_pow_right₀ one_lt_two (by omega)
  have hlo2 : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ (n + 2) :=
    pow_lt_pow_right₀ one_lt_two (by omega)
  obtain ⟨r₁, hr₁_lo, hr₁_hi, hav₁⟩ :=
    exists_XiC_zeroFree_radius_in_Ioo (pow_pos zero_lt_two _) hlo1
  obtain ⟨r₂, hr₂_lo, hr₂_hi, hav₂⟩ :=
    exists_XiC_zeroFree_radius_in_Ioo (pow_pos zero_lt_two _) hlo2
  have hr₁_pos : 0 < r₁ := (pow_pos zero_lt_two _).trans hr₁_lo
  have hr₂_pos : 0 < r₂ := (pow_pos zero_lt_two _).trans hr₂_lo
  set F_lim : ℂ → ℂ := fun z => (XiC z / XiC 0) * (XiC (-z) / XiC 0)
  have hF_cont : Continuous F_lim := by
    dsimp only [F_lim]
    exact ((XiC_differentiable.continuous.div_const _).mul
      ((XiC_differentiable.continuous.comp continuous_neg).div_const _))
  have hw_eq : ∀ {r : ℝ} (hr : 0 < r) (hav : ∀ z : ℂ, ‖z‖ = r → XiC z ≠ 0),
      ∀ᶠ k in atTop,
        (∀ a ∈ (Q k).roots, |a| ≠ r) ∧
        (((Q k).roots.filter (fun a : ℝ => |a| < r)).card : ℤ) =
          windingNumber (fun θ : ℝ => F_lim (↑r * Complex.exp (Complex.I * ↑θ)))
            0 (2 * Real.pi) := by
    intro r hr hav
    have hF_sph : ∀ z ∈ Metric.sphere (0 : ℂ) r, F_lim z ≠ 0 := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      dsimp only [F_lim]
      rw [XiC_even]
      exact mul_ne_zero (div_ne_zero (hav z hz) XiC_zero_ne) (div_ne_zero (hav z hz) XiC_zero_ne)
    obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hr.le) hF_cont.continuousOn.norm
    have hm_pos : 0 < ‖F_lim z₀‖ := norm_pos_iff.mpr (hF_sph z₀ hz₀)
    have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere (0 : ℂ) r)).mp hconv.tendstoLocallyUniformlyOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (‖F_lim z₀‖ / 2) (half_pos hm_pos)]
      with k hk
    have hQ_sph : ∀ z : ℂ, ‖z‖ = r → polyEvalC (Q k) z ≠ 0 := by
      intro z hzr h0
      have hzs : z ∈ Metric.sphere (0 : ℂ) r := by rwa [Metric.mem_sphere, dist_zero_right]
      have h1 := hk z hzs
      have h2 : ‖F_lim z₀‖ ≤ ‖F_lim z‖ := hmin hzs
      rw [dist_eq_norm, h0, sub_zero] at h1
      linarith
    have hroots_av : ∀ a ∈ (Q k).roots, |a| ≠ r := by
      intro a ha heq
      have hq_ne : Q k ≠ 0 := fun h => hQ_sph (r : ℂ)
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]) (by simp [h, polyEvalC])
      have hz0 : polyEvalC (Q k) (a : ℂ) = 0 := by
        rw [polyEvalC_ofReal, (mem_roots hq_ne).mp ha, Complex.ofReal_zero]
      exact hQ_sph (a : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, heq]) hz0
    -- Clamped straight-line homotopy across all `σ : ℝ`:
    let cl : ℝ → ℝ := fun σ => max 0 (min 1 σ)
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcl_01 : ∀ σ : ℝ, 0 ≤ cl σ ∧ cl σ ≤ 1 := fun σ =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let H : ℝ → ℝ → ℂ := fun σ θ =>
      ((1 - cl σ : ℝ) : ℂ) * F_lim (↑r * Complex.exp (Complex.I * ↑θ)) +
        (cl σ : ℂ) * polyEvalC (Q k) (↑r * Complex.exp (Complex.I * ↑θ))
    have hnorm_circ : ∀ θ : ℝ, (↑r * Complex.exp (Complex.I * ↑θ)) ∈ Metric.sphere (0 : ℂ) r := by
      intro θ
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, Complex.norm_exp]
      simp [Complex.mul_re]
    have hccl : (↑r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) =
        (↑r : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) * Real.pi : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        show (Complex.I * (((2 : ℝ) * Real.pi : ℝ) : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    have hHc : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by
      have hQ_cont : Continuous (polyEvalC (Q k)) := (differentiable_polyEvalC (Q k)).continuous
      dsimp only [H]
      fun_prop
    have hH0 : ∀ σ θ : ℝ, H σ θ ≠ 0 := by
      intro σ θ
      set z := (↑r : ℂ) * Complex.exp (Complex.I * ↑θ)
      have hzs : z ∈ Metric.sphere (0 : ℂ) r := hnorm_circ θ
      have hsub : H σ θ - F_lim z = (cl σ : ℂ) * (polyEvalC (Q k) z - F_lim z) := by
        dsimp only [H, z]; push_cast; ring
      have hlt : ‖H σ θ - F_lim z‖ < ‖F_lim z‖ := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcl_01 σ).1]
        have h1 := hk z hzs
        rw [dist_eq_norm, norm_sub_rev] at h1
        have h2 : ‖F_lim z₀‖ ≤ ‖F_lim z‖ := hmin hzs
        calc cl σ * ‖polyEvalC (Q k) z - F_lim z‖
            ≤ 1 * ‖polyEvalC (Q k) z - F_lim z‖ :=
              mul_le_mul_of_nonneg_right (hcl_01 σ).2 (norm_nonneg _)
          _ < ‖F_lim z₀‖ / 2 := by rw [one_mul]; exact h1
          _ < ‖F_lim z‖ := by linarith
      intro hzero
      rw [hzero, zero_sub, norm_neg] at hlt
      exact lt_irrefl _ hlt
    have hhom := windingNumber_of_homotopic
      (γ₀ := fun θ : ℝ => F_lim (↑r * Complex.exp (Complex.I * ↑θ)))
      (γ₁ := fun θ : ℝ => polyEvalC (Q k) (↑r * Complex.exp (Complex.I * ↑θ)))
      (a := 0) (b := 2 * Real.pi) H hHc hH0
      (fun σ => by dsimp only [H]; rw [hccl])
      (fun θ => by dsimp only [H, cl]; norm_num)
      (fun θ => by dsimp only [H, cl]; norm_num)
    rw [← windingNumber_split_poly_circle (hQ_split k) hr hQ_sph, ← hhom]
    exact ⟨hroots_av, rfl⟩
  obtain ⟨t₁, ht₁, hw₁⟩ := windingNumber_XiC_ratio_sq_circle hr₁_pos hav₁
  obtain ⟨t₂, ht₂, hw₂⟩ := windingNumber_XiC_ratio_sq_circle hr₂_pos hav₂
  have ht_sub : t₁ ⊆ t₂ := fun w hw => by
    rw [ht₁] at hw; rw [ht₂]
    exact ⟨hw.1.trans ((hr₁_hi.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n))).trans hr₂_lo),
      hw.2⟩
  have hann_sub : xiAnnulusSupport n ⊆ t₂ \ t₁ := by
    intro w hw
    rw [mem_xiAnnulusSupport_iff] at hw
    rw [Finset.mem_sdiff, ht₂, ht₁]
    refine ⟨⟨hw.2.2.trans hr₂_lo, hw.1⟩, fun h1 => not_lt.mpr (hr₁_hi.le.trans hw.2.1) h1.1⟩
  have hdiff_ge : (2 * xiAnnulusMultiplicity n : ℤ) ≤
      2 * (∑ w ∈ t₂, ((analyticOrderAt XiC w).toNat : ℤ)) -
        2 * (∑ w ∈ t₁, ((analyticOrderAt XiC w).toNat : ℤ)) := by
    have hsdiff : (∑ w ∈ t₂, ((analyticOrderAt XiC w).toNat : ℤ)) -
        (∑ w ∈ t₁, ((analyticOrderAt XiC w).toNat : ℤ)) =
        ∑ w ∈ t₂ \ t₁, ((analyticOrderAt XiC w).toNat : ℤ) := by
      rw [← Finset.sum_sdiff ht_sub]; ring
    have hle_sum : (xiAnnulusMultiplicity n : ℤ) ≤
        ∑ w ∈ t₂ \ t₁, ((analyticOrderAt XiC w).toNat : ℤ) := by
      unfold xiAnnulusMultiplicity
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg hann_sub (fun _ _ _ => Nat.cast_nonneg _)
    linarith
  refine ⟨r₁, r₂, hr₁_lo, hr₁_hi, hr₂_lo, hr₂_hi, ?_⟩
  filter_upwards [hw_eq hr₁_pos hav₁, hw_eq hr₂_pos hav₂] with k ⟨hav_k1, hwk1⟩ ⟨_, hwk2⟩
  have hr₁_lt_r₂ : r₁ < r₂ :=
    (hr₁_hi.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n))).trans hr₂_lo
  have hcard_split :
      ((Q k).roots.filter (fun a : ℝ => |a| < r₂)).card =
        ((Q k).roots.filter (fun a : ℝ => |a| < r₁)).card +
          ((Q k).roots.filter (fun a : ℝ => r₁ < |a| ∧ |a| < r₂)).card := by
    have h1 : (Q k).roots.filter (fun a : ℝ => |a| < r₂) =
        ((Q k).roots.filter (fun a : ℝ => |a| < r₂)).filter (fun a : ℝ => |a| < r₁) +
          ((Q k).roots.filter (fun a : ℝ => |a| < r₂)).filter (fun a : ℝ => ¬ |a| < r₁) :=
      (Multiset.filter_add_not _ _).symm
    have h2 : ((Q k).roots.filter (fun a : ℝ => |a| < r₂)).filter (fun a : ℝ => |a| < r₁) =
        (Q k).roots.filter (fun a : ℝ => |a| < r₁) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun a _ =>
        ⟨fun h => h.2, fun h => ⟨h.trans hr₁_lt_r₂, h⟩⟩
    have h3 : ((Q k).roots.filter (fun a : ℝ => |a| < r₂)).filter (fun a : ℝ => ¬ |a| < r₁) =
        (Q k).roots.filter (fun a : ℝ => r₁ < |a| ∧ |a| < r₂) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun a ha => ⟨fun ⟨h2', h1'⟩ => ?_, fun ⟨h1', h2'⟩ => ⟨h2', not_lt.mpr h1'.le⟩⟩
      exact ⟨lt_of_le_of_ne (not_lt.mp h1') (hav_k1 a ha).symm, h2'⟩
    rw [h1, Multiset.card_add, h2, h3]
  have hint : (2 * xiAnnulusMultiplicity n : ℤ) ≤
      (((Q k).roots.filter (fun a : ℝ => r₁ < |a| ∧ |a| < r₂)).card : ℤ) := by
    dsimp only [F_lim] at hwk1 hwk2
    rw [hw₁] at hwk1
    rw [hw₂] at hwk2
    have hcs : (((Q k).roots.filter (fun a : ℝ => r₁ < |a| ∧ |a| < r₂)).card : ℤ) =
        (((Q k).roots.filter (fun a : ℝ => |a| < r₂)).card : ℤ) -
          (((Q k).roots.filter (fun a : ℝ => |a| < r₁)).card : ℤ) := by
      omega
    linarith
  exact_mod_cast hint

private lemma card_roots_comp_affine_annulus_le (F : ℝ[X]) {a b r₁ r₂ : ℝ} (ha : a ≠ 0) :
    ((F.comp (C a * X + C b)).roots.filter (fun z : ℝ => r₁ < |z| ∧ |z| < r₂)).card ≤
      (F.roots.filter (fun x : ℝ => r₁ * |a| < |x - b| ∧ |x - b| < r₂ * |a|)).card := by
  classical
  set g := C a * X + C b
  by_cases hFg : F.comp g = 0
  · simp [hFg]
  have hF_ne : F ≠ 0 := fun h => hFg (by simp [h])
  set M_z := (F.comp g).roots.filter (fun z : ℝ => r₁ < |z| ∧ |z| < r₂)
  set M_x := F.roots.filter (fun x : ℝ => r₁ * |a| < |x - b| ∧ |x - b| < r₂ * |a|)
  have hmap_le : M_z.map (fun z : ℝ => a * z + b) ≤ M_x := by
    rw [Multiset.le_iff_count]
    intro x
    have hinj : Function.Injective (fun z : ℝ => a * z + b) := fun z₁ z₂ h =>
      mul_left_cancel₀ ha (add_right_cancel h)
    by_cases hx_im : ∃ z : ℝ, a * z + b = x
    · obtain ⟨z, rfl⟩ := hx_im
      rw [Multiset.count_map_eq_count' _ _ hinj, Multiset.count_filter, Multiset.count_filter]
      split_ifs with hz_ann hx_ann
      · rw [count_roots, count_roots]
        set m := rootMultiplicity z (F.comp g)
        obtain ⟨Q, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (F.comp g) hFg z
        have hcomp_inv : ((F.comp g).comp (C a⁻¹ * (X - C b))) = F := by
          rw [comp_assoc]
          have hid : g.comp (C a⁻¹ * (X - C b)) = X := by
            dsimp only [g]
            simp only [add_comp, mul_comp, C_comp, X_comp, sub_comp]
            rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
            ring
          rw [hid, comp_X]
        have hdvd_F : (X - C (a * z + b)) ^ m ∣ F := by
          have h1 : ((X - C z) ^ m).comp (C a⁻¹ * (X - C b)) ∣ F := by
            rw [← hcomp_inv]
            exact ⟨Q.comp (C a⁻¹ * (X - C b)), by rw [hQ, mul_comp]⟩
          have hlin : (X - C z : ℝ[X]).comp (C a⁻¹ * (X - C b)) =
              C a⁻¹ * (X - C (a * z + b)) := by
            simp only [sub_comp, X_comp, C_comp, map_add, map_mul]
            rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
            ring
          rw [pow_comp, hlin, mul_pow, ← C_pow] at h1
          obtain ⟨R, hR⟩ := h1
          refine ⟨C (a⁻¹ ^ m) * R, ?_⟩
          rw [hR]; ring
        exact (le_rootMultiplicity_iff hF_ne).mpr hdvd_F
      · exfalso
        apply hx_ann
        have heq : |(a * z + b) - b| = |a| * |z| := by rw [add_sub_cancel_right, abs_mul]
        rw [heq]
        have ha_pos : 0 < |a| := abs_pos.mpr ha
        exact ⟨by nlinarith [hz_ann.1], by nlinarith [hz_ann.2]⟩
      · exact Nat.zero_le _
      · exact le_rfl
    · have h0 : Multiset.count x (M_z.map fun z : ℝ => a * z + b) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem => hx_im (Multiset.mem_map.mp hmem)
      rw [h0]; exact Nat.zero_le _
  simpa only [Multiset.card_map] using Multiset.card_le_card hmap_le

private lemma no_even_squarefreeCardinality_product_tendsto_XiC_sq
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (P : ℕ → Finset ℕ) (hP : ∀ k, ∀ p ∈ P k, Nat.Prime p)
    (β : ℕ → ℝ) (hβ : ∀ k, β₀ ≤ β k)
    (a b : ℕ → ℝ)
    (Q : ℕ → ℝ[X]) (hQ_split : ∀ k, (Q k).Splits)
    (hQ_roots : ∀ (k : ℕ) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → a k ≠ 0 →
      ((Q k).roots.filter (fun z : ℝ => r₁ < |z| ∧ |z| < r₂)).card ≤
        4 * (((squarefreeCardinalityPolynomial (P k) (β k)).roots.filter
          (fun x : ℝ => r₁ * |a k| < |x - b k| ∧ |x - b k| < r₂ * |a k|)).card))
    (hQ_const_of_a0 : ∀ k, a k = 0 → ∀ z : ℂ, polyEvalC (Q k) z = polyEvalC (Q k) 0) :
    ¬ TendstoLocallyUniformly (fun k => polyEvalC (Q k))
        (fun z => (XiC z / XiC 0) * (XiC (-z) / XiC 0)) atTop := by
  intro hconv
  obtain ⟨J₀, hcap⟩ := card_roots_squarefreeCardinality_ratio_window_le hβ₀
  set C₂₄ : ℕ := J₀ + Nat.log 2 ⌊Real.log 24 / β₀⌋₊ + 3
  obtain ⟨n₁, hn₁, hmult₁⟩ := exists_xiAnnulusMultiplicity_gt 1 (2 * C₂₄)
  obtain ⟨n₂, hn₂, hmult₂⟩ := exists_xiAnnulusMultiplicity_gt (n₁ + 5) (2 * C₂₄)
  obtain ⟨r₁, r₂, hr₁_lo, hr₁_hi, hr₂_lo, hr₂_hi, hev₁⟩ :=
    eventually_card_roots_annulus_ge_of_tendsto_XiC_sq hQ_split hconv hn₁
  obtain ⟨s₁, s₂, hs₁_lo, hs₁_hi, hs₂_lo, hs₂_hi, hev₂⟩ :=
    eventually_card_roots_annulus_ge_of_tendsto_XiC_sq hQ_split hconv (by omega : 1 ≤ n₂)
  obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
  have hr₁_pos : 0 < r₁ := (pow_pos zero_lt_two _).trans hr₁_lo
  have hs₁_pos : 0 < s₁ := (pow_pos zero_lt_two _).trans hs₁_lo
  have hr₁₂ : r₁ < r₂ :=
    (hr₁_hi.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n₁))).trans hr₂_lo
  have hs₁₂ : s₁ < s₂ :=
    (hs₁_hi.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n₂))).trans hs₂_lo
  have hr_rat : r₂ < 8 * r₁ := by
    have hpow : (2 : ℝ) ^ (n₁ + 2) = 8 * (2 : ℝ) ^ (n₁ - 1) := by
      rw [show n₁ + 2 = (n₁ - 1) + 3 by omega, pow_add]; norm_num; ring
    linarith
  have hs_rat : s₂ < 8 * s₁ := by
    have hpow : (2 : ℝ) ^ (n₂ + 2) = 8 * (2 : ℝ) ^ (n₂ - 1) := by
      rw [show n₂ + 2 = (n₂ - 1) + 3 by omega, pow_add]; norm_num; ring
    linarith
  have hs₁_gt_4r₂ : 4 * r₂ < s₁ := by
    have hpow : 4 * (2 : ℝ) ^ (n₁ + 2) ≤ (2 : ℝ) ^ (n₂ - 1) := by
      rw [show (4 : ℝ) * (2 : ℝ) ^ (n₁ + 2) = (2 : ℝ) ^ (n₁ + 4) by
        rw [show n₁ + 4 = (n₁ + 2) + 2 by omega, pow_add]; norm_num; ring]
      exact pow_le_pow_right₀ one_le_two (by omega)
    linarith
  have hk₁_gt : 4 * C₂₄ < ((Q k).roots.filter (fun z : ℝ => r₁ < |z| ∧ |z| < r₂)).card :=
    (by omega : 4 * C₂₄ < 2 * xiAnnulusMultiplicity n₁).trans_le hk₁
  have hk₂_gt : 4 * C₂₄ < ((Q k).roots.filter (fun z : ℝ => s₁ < |z| ∧ |z| < s₂)).card :=
    (by omega : 4 * C₂₄ < 2 * xiAnnulusMultiplicity n₂).trans_le hk₂
  have hak_ne : a k ≠ 0 := by
    intro ha0
    have hconst : ∀ x : ℝ, (Q k).eval x = (Q k).eval 0 := fun x => by
      have h := congrArg Complex.re (hQ_const_of_a0 k ha0 (x : ℂ))
      simpa only [polyEvalC_ofReal, polyEvalC_zero_eq, Complex.ofReal_re] using h
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (lt_of_le_of_lt (Nat.zero_le _) hk₁_gt)
    obtain ⟨hz_root, hz_r1, _⟩ := Multiset.mem_filter.mp hz
    have hQ_ne : Q k ≠ 0 := fun h => by simp [h] at hz_root
    have hev_z : (Q k).eval z = 0 := (mem_roots hQ_ne).mp hz_root
    have hev_0 : (Q k).eval 0 = 0 := (hconst z).symm.trans hev_z
    have hall0 : ∀ x : ℝ, (Q k).eval x = 0 := fun x => (hconst x).trans hev_0
    exact hQ_ne (Polynomial.funext hall0)
  have ha_pos : 0 < |a k| := abs_pos.mpr hak_ne
  set F_k := squarefreeCardinalityPolynomial (P k) (β k)
  have hF_ne : F_k ≠ 0 := squarefreeCardinality_ne_zero (P k) (β k)
  have hF₁_gt : C₂₄ < (F_k.roots.filter
      (fun x : ℝ => r₁ * |a k| < |x - b k| ∧ |x - b k| < r₂ * |a k|)).card := by
    have := hk₁_gt.trans_le (hQ_roots k hr₁_pos hr₁₂ hak_ne); omega
  have hF₂_gt : C₂₄ < (F_k.roots.filter
      (fun x : ℝ => s₁ * |a k| < |x - b k| ∧ |x - b k| < s₂ * |a k|)).card := by
    have := hk₂_gt.trans_le (hQ_roots k hs₁_pos hs₁₂ hak_ne); omega
  set B_k : ℝ := -b k
  rcases le_or_gt |B_k| (2 * r₂ * |a k|) with hB_small | hB_large
  · -- Second annulus `s₁ < |z| < s₂` maps into `[-(3/2) s₂ |a k|, -(1/2) s₁ |a k|]` of ratio `< 24`:
    set Y₁ : ℝ := (1 / 2 : ℝ) * s₁ * |a k|
    set Y₂ : ℝ := (3 / 2 : ℝ) * s₂ * |a k|
    have hY₁_pos : 0 < Y₁ := by dsimp only [Y₁]; positivity
    have hY₁₂ : Y₁ ≤ Y₂ := by dsimp only [Y₁, Y₂]; nlinarith
    have hY_rat : Y₂ ≤ 24 * Y₁ := by dsimp only [Y₁, Y₂]; nlinarith
    have hB_lt : |B_k| < (1 / 2 : ℝ) * s₁ * |a k| :=
      hB_small.trans_lt (by nlinarith [hs₁_gt_4r₂, ha_pos])
    have hsub : F_k.roots.filter (fun x : ℝ => s₁ * |a k| < |x - b k| ∧ |x - b k| < s₂ * |a k|) ≤
        F_k.roots.filter (fun x : ℝ => -Y₂ ≤ x ∧ x ≤ -Y₁) := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_filter, Multiset.count_filter]
      by_cases hx_mem : x ∈ F_k.roots
      · have hx_neg : x < 0 := squarefree_real_root_neg (P k) (β k) x ((mem_roots hF_ne).mp hx_mem)
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          have heq : x - b k = x + B_k := by dsimp only [B_k]; ring
          rw [heq] at h1
          have hB_abs := abs_lt.mp hB_lt
          have hxB_hi := (abs_lt.mp h1.2).1
          have htri : s₁ * |a k| ≤ (-x) + |B_k| := by
            have := h1.1.le.trans (abs_add_le x B_k)
            rwa [abs_of_neg hx_neg] at this
          refine ⟨?_, ?_⟩
          · dsimp only [Y₂]; nlinarith [hB_abs.1, hB_abs.2, hxB_hi, hs₁₂]
          · dsimp only [Y₁]; linarith
        · exact Nat.zero_le _
        · exact le_rfl
      · have hc0 : Multiset.count x F_k.roots = 0 := Multiset.count_eq_zero.mpr hx_mem
        simp [hc0]
    have hle_cap : (F_k.roots.filter
        (fun x : ℝ => s₁ * |a k| < |x - b k| ∧ |x - b k| < s₂ * |a k|)).card ≤ C₂₄ :=
      (Multiset.card_le_card hsub).trans
        (hcap (hP k) (hβ k) (by norm_num : (1 : ℝ) ≤ 24) hY₁_pos hY₁₂ hY_rat)
    exact lt_irrefl C₂₄ (hF₂_gt.trans_le hle_cap)
  · -- First annulus `r₁ < |z| < r₂`: if `B_k < 0` it is empty; if `B_k > 2 r₂ |a k|` it has ratio `3`:
    rcases lt_or_gt_of_ne (fun h0 => by rw [h0, abs_zero] at hB_large; nlinarith [hr₁₂, hr₁_pos, ha_pos])
      with hB_neg | hB_pos
    · have hB_lt : B_k < -2 * r₂ * |a k| := by
        rw [abs_of_neg hB_neg] at hB_large; linarith
      have hemp : F_k.roots.filter
          (fun x : ℝ => r₁ * |a k| < |x - b k| ∧ |x - b k| < r₂ * |a k|) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx_mem h1
        have hx_neg : x < 0 := squarefree_real_root_neg (P k) (β k) x ((mem_roots hF_ne).mp hx_mem)
        have heq : x - b k = x + B_k := by dsimp only [B_k]; ring
        rw [heq] at h1
        have hlt_neg : x + B_k < -2 * r₂ * |a k| := by linarith
        have := (abs_lt.mp h1.2).1
        nlinarith [hr₁_pos, hr₁₂, ha_pos]
      rw [hemp, Multiset.card_zero] at hF₁_gt
      exact Nat.not_lt_zero _ hF₁_gt
    · have hB_gt : 2 * r₂ * |a k| < B_k := by
        rwa [abs_of_pos hB_pos] at hB_large
      set Y₁ : ℝ := (1 / 2 : ℝ) * B_k
      set Y₂ : ℝ := (3 / 2 : ℝ) * B_k
      have hY₁_pos : 0 < Y₁ := by dsimp only [Y₁]; linarith
      have hY₁₂ : Y₁ ≤ Y₂ := by dsimp only [Y₁, Y₂]; linarith
      have hY_rat : Y₂ ≤ 24 * Y₁ := by dsimp only [Y₁, Y₂]; linarith
      have hsub : F_k.roots.filter (fun x : ℝ => r₁ * |a k| < |x - b k| ∧ |x - b k| < r₂ * |a k|) ≤
          F_k.roots.filter (fun x : ℝ => -Y₂ ≤ x ∧ x ≤ -Y₁) := by
        rw [Multiset.le_iff_count]
        intro x
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          have heq : x - b k = x + B_k := by dsimp only [B_k]; ring
          rw [heq] at h1
          have hxB := abs_lt.mp h1.2
          dsimp only [Y₁, Y₂]
          exact ⟨by linarith, by linarith⟩
        · exact Nat.zero_le _
        · exact le_rfl
      have hle_cap : (F_k.roots.filter
          (fun x : ℝ => r₁ * |a k| < |x - b k| ∧ |x - b k| < r₂ * |a k|)).card ≤ C₂₄ :=
        (Multiset.card_le_card hsub).trans
          (hcap (hP k) (hβ k) (by norm_num : (1 : ℝ) ≤ 24) hY₁_pos hY₁₂ hY_rat)
      exact lt_irrefl C₂₄ (hF₁_gt.trans_le hle_cap)

private lemma splits_affine_of_splits {F : ℝ[X]} (hF : F.Splits) (a b c : ℝ) :
    (C c * F.comp (C a * X + C b)).Splits := by
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul]; exact Polynomial.Splits.zero
  refine (Polynomial.Splits.C c).mul ?_
  have hdeg : (C a * X + C b : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  exact hF.comp_of_natDegree_le_one hdeg

/-- **Full affine-rescaled exponential Primon Lee–Yang no-go (`β_n ≥ β₀ > 0`):**
for every inverse-temperature floor `β₀ > 0` (including the cold threshold `2 log 3`), no sequence
of real-rooted affine rescalings `c_n F_{P_n}(β_n)(a_n t + b_n)` of `squarefreeCardinalityPolynomial`
with `β_n ≥ β₀` can converge uniformly on `[−ε, ε]` (`0 < ε`, `ε² ≤ 32`) to `Ξ / Ξ(0)`. -/
theorem no_affine_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (P : ℕ → Finset ℕ) (hP : ∀ n, ∀ p ∈ P n, Nat.Prime p)
    (β : ℕ → ℝ) (hβ : ∀ n, β₀ ≤ β n)
    (a b c : ℕ → ℝ)
    (hsplit_F : ∀ n, (squarefreeCardinalityPolynomial (P n) (β n)).Splits)
    {ε : ℝ} (hε : 0 < ε) (hε32 : ε ^ (2 : ℕ) ≤ 32) :
    ¬ TendstoUniformlyOn
        (fun n (t : ℝ) =>
          polyEvalC (C (c n) *
            (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n))) t)
        (fun t : ℝ => XiC t / XiC 0) atTop (Icc (-ε) ε) := by
  intro hconv
  set p : ℕ → ℝ[X] := fun n =>
    C (c n) * (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n))
  have hp_split : ∀ n, (p n).Splits := fun n =>
    splits_affine_of_splits (hsplit_F n) (a n) (b n) (c n)
  have hLP : ∀ n, LaguerrePolya (polyEvalC (p n)) := fun n =>
    ⟨fun _ => p n, fun _ => hp_split n, Metric.tendstoLocallyUniformly_iff.mpr
      fun δ hδ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => by simpa using hδ⟩⟩
  set G : ℂ → ℂ := fun z => XiC z / XiC 0
  have hGdiff : Differentiable ℂ G := fun z =>
    ((XiC_analytic z (mem_univ z)).div_const _).differentiableAt
  have hGne : ∀ s : ℝ, |s| ≤ ε → G s ≠ 0 := fun s hs =>
    RHTower.IntervalLaguerrePolya.xiRatio_ne_zero_of_sq_le
      ((by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2 : s ^ (2 : ℕ) ≤ ε ^ (2 : ℕ)).trans hε32)
  obtain ⟨σ, _, hloc⟩ :=
    RHTower.IntervalLaguerrePolya.exists_subseq_reflectProduct_tendstoLocallyUniformly
      hLP hGdiff hε hGne hconv
  set Q : ℕ → ℝ[X] := fun k => p (σ k) * (p (σ k)).comp (-X)
  have hQ_split : ∀ k, (Q k).Splits := fun k =>
    (hp_split (σ k)).mul (RHTower.IntervalLaguerrePolya.splits_comp_neg_X _ (hp_split (σ k)))
  have hQ_conv : TendstoLocallyUniformly (fun k => polyEvalC (Q k))
      (fun z => (XiC z / XiC 0) * (XiC (-z) / XiC 0)) atTop := by
    refine hloc.congr fun k z => ?_
    dsimp only [Q, G]
    rw [polyEvalC_mul, RHTower.IntervalLaguerrePolya.polyEvalC_comp_neg_X]
  refine no_even_squarefreeCardinality_product_tendsto_XiC_sq hβ₀
    (fun k => P (σ k)) (fun k => hP (σ k)) (fun k => β (σ k)) (fun k => hβ (σ k))
    (fun k => a (σ k)) (fun k => b (σ k)) Q hQ_split (fun k {r₁ r₂} _ _ hak => ?_)
    (fun k ha0 z => ?_) hQ_conv
  · dsimp only [Q, p]
    by_cases hck : c (σ k) = 0
    · simp [hck]
    set Fk := squarefreeCardinalityPolynomial (P (σ k)) (β (σ k))
    have hcomp_neg : (C (c (σ k)) * Fk.comp (C (a (σ k)) * X + C (b (σ k)))).comp (-X) =
        C (c (σ k)) * Fk.comp (C (-a (σ k)) * X + C (b (σ k))) := by
      simp only [mul_comp, C_comp, comp_assoc, add_comp, X_comp, map_neg]
      congr 2; ring
    rw [hcomp_neg]
    have hmul_eq : (C (c (σ k)) * Fk.comp (C (a (σ k)) * X + C (b (σ k)))) *
          (C (c (σ k)) * Fk.comp (C (-a (σ k)) * X + C (b (σ k)))) =
        C (c (σ k) ^ (2 : ℕ)) *
          (Fk.comp (C (a (σ k)) * X + C (b (σ k))) *
            Fk.comp (C (-a (σ k)) * X + C (b (σ k)))) := by
      rw [map_pow]; ring
    rw [hmul_eq, roots_C_mul _ (pow_ne_zero 2 hck)]
    by_cases hprod0 : Fk.comp (C (a (σ k)) * X + C (b (σ k))) *
        Fk.comp (C (-a (σ k)) * X + C (b (σ k))) = 0
    · simp [hprod0]
    rw [Polynomial.roots_mul hprod0, Multiset.filter_add, Multiset.card_add]
    have hb1 := card_roots_comp_affine_annulus_le Fk (r₁ := r₁) (r₂ := r₂) (b := b (σ k)) hak
    have hb2 := card_roots_comp_affine_annulus_le Fk (r₁ := r₁) (r₂ := r₂) (b := b (σ k))
      (neg_ne_zero.mpr hak)
    rw [abs_neg] at hb2
    omega
  · dsimp only [Q, p]
    rw [ha0, map_zero, zero_mul, zero_add]
    simp [polyEvalC_mul, RHTower.IntervalLaguerrePolya.polyEvalC_comp_neg_X, polyEvalC]

/-- **Full even-symmetrized exponential Primon Lee–Yang no-go (`β_n ≥ β₀ > 0`):**
even after symmetrizing `H_n(t) = c_n F_{P_n}(β_n)(a_n t + b_n) F_{P_n}(β_n)(−a_n t + b_n)`
(which forces evenness and `H_n'(0) = 0`), no sequence with `β_n ≥ β₀ > 0` and
`(F_{P_n}(β_n)).Splits` can converge uniformly on `[−ε, ε]` (`0 < ε`, `ε² ≤ 32`) to `Ξ / Ξ(0)`. -/
theorem no_symmetrized_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (P : ℕ → Finset ℕ) (hP : ∀ n, ∀ p ∈ P n, Nat.Prime p)
    (β : ℕ → ℝ) (hβ : ∀ n, β₀ ≤ β n)
    (a b c : ℕ → ℝ)
    (hsplit_F : ∀ n, (squarefreeCardinalityPolynomial (P n) (β n)).Splits)
    {ε : ℝ} (hε : 0 < ε) (hε32 : ε ^ (2 : ℕ) ≤ 32) :
    ¬ TendstoUniformlyOn
        (fun n (t : ℝ) =>
          polyEvalC (C (c n) *
            ((squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n)) *
              (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (-a n) * X + C (b n)))) t)
        (fun t : ℝ => XiC t / XiC 0) atTop (Icc (-ε) ε) := by
  intro hconv
  set H : ℕ → ℝ[X] := fun n =>
    C (c n) *
      ((squarefreeCardinalityPolynomial (P n) (β n)).comp (C (a n) * X + C (b n)) *
        (squarefreeCardinalityPolynomial (P n) (β n)).comp (C (-a n) * X + C (b n)))
  have hH_split : ∀ n, (H n).Splits := fun n => by
    dsimp only [H]
    by_cases hc : c n = 0
    · rw [hc, map_zero, zero_mul]; exact Polynomial.Splits.zero
    have h1 := splits_affine_of_splits (hsplit_F n) (a n) (b n) 1
    have h2 := splits_affine_of_splits (hsplit_F n) (-a n) (b n) 1
    rw [map_one, one_mul] at h1 h2
    exact (Polynomial.Splits.C (c n)).mul (h1.mul h2)
  have hLP : ∀ n, LaguerrePolya (polyEvalC (H n)) := fun n =>
    ⟨fun _ => H n, fun _ => hH_split n, Metric.tendstoLocallyUniformly_iff.mpr
      fun δ hδ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => by simpa using hδ⟩⟩
  set G : ℂ → ℂ := fun z => XiC z / XiC 0
  have hGdiff : Differentiable ℂ G := fun z =>
    ((XiC_analytic z (mem_univ z)).div_const _).differentiableAt
  have hGne : ∀ s : ℝ, |s| ≤ ε → G s ≠ 0 := fun s hs =>
    RHTower.IntervalLaguerrePolya.xiRatio_ne_zero_of_sq_le
      ((by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2 : s ^ (2 : ℕ) ≤ ε ^ (2 : ℕ)).trans hε32)
  obtain ⟨σ, _, hloc⟩ :=
    RHTower.IntervalLaguerrePolya.exists_subseq_reflectProduct_tendstoLocallyUniformly
      hLP hGdiff hε hGne hconv
  set Q : ℕ → ℝ[X] := fun k => H (σ k) * (H (σ k)).comp (-X)
  have hQ_split : ∀ k, (Q k).Splits := fun k =>
    (hH_split (σ k)).mul (RHTower.IntervalLaguerrePolya.splits_comp_neg_X _ (hH_split (σ k)))
  have hQ_conv : TendstoLocallyUniformly (fun k => polyEvalC (Q k))
      (fun z => (XiC z / XiC 0) * (XiC (-z) / XiC 0)) atTop := by
    refine hloc.congr fun k z => ?_
    dsimp only [Q, G]
    rw [polyEvalC_mul, RHTower.IntervalLaguerrePolya.polyEvalC_comp_neg_X]
  refine no_even_squarefreeCardinality_product_tendsto_XiC_sq hβ₀
    (fun k => P (σ k)) (fun k => hP (σ k)) (fun k => β (σ k)) (fun k => hβ (σ k))
    (fun k => a (σ k)) (fun k => b (σ k)) Q hQ_split (fun k {r₁ r₂} _ _ hak => ?_)
    (fun k ha0 z => ?_) hQ_conv
  · dsimp only [Q, H]
    by_cases hck : c (σ k) = 0
    · simp [hck]
    set Fk := squarefreeCardinalityPolynomial (P (σ k)) (β (σ k))
    set A₁ := Fk.comp (C (a (σ k)) * X + C (b (σ k)))
    set A₂ := Fk.comp (C (-a (σ k)) * X + C (b (σ k)))
    have hH_comp_neg : (C (c (σ k)) * (A₁ * A₂)).comp (-X) = C (c (σ k)) * (A₂ * A₁) := by
      dsimp only [A₁, A₂]
      simp only [mul_comp, C_comp, comp_assoc, add_comp, X_comp, map_neg]
      congr 2 <;> ring
    rw [hH_comp_neg]
    have hmul_eq : (C (c (σ k)) * (A₁ * A₂)) * (C (c (σ k)) * (A₂ * A₁)) =
        C (c (σ k) ^ (2 : ℕ)) * ((A₁ * A₂) * (A₂ * A₁)) := by
      rw [map_pow]; ring
    rw [hmul_eq, roots_C_mul _ (pow_ne_zero 2 hck)]
    by_cases hp0 : (A₁ * A₂) * (A₂ * A₁) = 0
    · simp [hp0]
    have hp12 : A₁ * A₂ ≠ 0 := left_ne_zero_of_mul hp0
    have hp21 : A₂ * A₁ ≠ 0 := right_ne_zero_of_mul hp0
    rw [Polynomial.roots_mul hp0, Polynomial.roots_mul hp12, Polynomial.roots_mul hp21,
      Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, Multiset.card_add]
    have hb1 := card_roots_comp_affine_annulus_le Fk (r₁ := r₁) (r₂ := r₂) (b := b (σ k)) hak
    have hb2 := card_roots_comp_affine_annulus_le Fk (r₁ := r₁) (r₂ := r₂) (b := b (σ k))
      (neg_ne_zero.mpr hak)
    rw [abs_neg] at hb2
    omega
  · dsimp only [Q, H]
    rw [ha0, neg_zero, map_zero, zero_mul, zero_add]
    simp [polyEvalC_mul, RHTower.IntervalLaguerrePolya.polyEvalC_comp_neg_X, polyEvalC]

/-! ### Part 4: Positive Survivor — Logarithmic Primon Lee–Yang Factorization and Unbounded Window Capacity -/

/-- Fermionic Primon grand-canonical activity polynomial with additive logarithmic energy
`E(S) = log (∏_{p ∈ S} p) = ∑_{p ∈ S} log p` (`exp(-β E(S)) = (∏_{p ∈ S} p)^{-β}`). -/
def logarithmicPrimonActivityPolynomial (P : Finset ℕ) (β : ℝ) : ℝ[X] :=
  ∑ S ∈ P.powerset, C ((finitePrimeSubsetProduct S : ℝ) ^ (-β)) * X ^ S.card

/-- **Exact Euler factorization of the logarithmic Primon activity polynomial:**
for every finite set `P` and every real inverse temperature `β ∈ ℝ`,
`logarithmicPrimonActivityPolynomial P β = ∏_{p ∈ P} (1 + p^{-β} X)`. -/
theorem logarithmicPrimonActivity_eq_prod (P : Finset ℕ) (β : ℝ) :
    logarithmicPrimonActivityPolynomial P β =
      ∏ p ∈ P, (1 + C ((p : ℝ) ^ (-β)) * X) := by
  classical
  have hprod := Finset.prod_add (fun p : ℕ => C ((p : ℝ) ^ (-β)) * X) (fun _ : ℕ => (1 : ℝ[X])) P
  have hcomm : (∏ p ∈ P, (C ((p : ℝ) ^ (-β)) * X + 1)) =
      ∏ p ∈ P, (1 + C ((p : ℝ) ^ (-β)) * X) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [← hcomm, hprod]
  simp only [Finset.prod_const, one_pow, mul_one]
  unfold logarithmicPrimonActivityPolynomial
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∏ p ∈ S, (C ((p : ℝ) ^ (-β)) * X)) =
      C ((finitePrimeSubsetProduct S : ℝ) ^ (-β)) * X ^ S.card := by
    induction S using Finset.induction_on with
    | empty =>
      simp [finitePrimeSubsetProduct]
    | insert q T hqT ih =>
      rw [Finset.prod_insert hqT, ih, Finset.card_insert_of_notMem hqT, pow_succ]
      have hprod_ins : (finitePrimeSubsetProduct (insert q T) : ℝ) =
          (q : ℝ) * (finitePrimeSubsetProduct T : ℝ) := by
        unfold finitePrimeSubsetProduct
        rw [Finset.prod_insert hqT, Nat.cast_mul]; rfl
      rw [hprod_ins, Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg _), map_mul]
      ring
  exact hS.symm

private lemma logarithmicPrimonActivity_eq_C_mul_linear_prod
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (β : ℝ) :
    logarithmicPrimonActivityPolynomial P β =
      C (∏ p ∈ P, (p : ℝ) ^ (-β)) * ∏ p ∈ P, (X - C (-((p : ℝ) ^ β))) := by
  classical
  rw [logarithmicPrimonActivity_eq_prod, ← Finset.prod_mul_distrib]
  have hmap : C (∏ p ∈ P, (p : ℝ) ^ (-β)) = ∏ p ∈ P, C ((p : ℝ) ^ (-β)) := map_prod C _ P
  rw [hmap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hpP => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hp p hpP).pos
  have hmul : (p : ℝ) ^ (-β) * (p : ℝ) ^ β = 1 := by
    rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
  rw [mul_sub, ← C_mul, map_neg, mul_neg, hmul, C_1]
  ring

private lemma roots_prod_X_sub_C (P : Finset ℕ) (f : ℕ → ℝ) :
    ((∏ p ∈ P, (X - C (f p)) : ℝ[X])).roots = P.val.map f := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q T hqT ih =>
    have hprod_ne : (X - C (f q)) * (∏ p ∈ T, (X - C (f p)) : ℝ[X]) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun p _ => X_sub_C_ne_zero _)
    rw [Finset.prod_insert hqT, Polynomial.roots_mul hprod_ne, roots_X_sub_C, ih,
      Finset.insert_val_of_notMem hqT, Multiset.map_cons, Multiset.singleton_add]

theorem logarithmicPrimonActivity_roots {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (β : ℝ) :
    (logarithmicPrimonActivityPolynomial P β).roots = P.val.map (fun p : ℕ => -((p : ℝ) ^ β)) := by
  have hc_ne : (∏ p ∈ P, (p : ℝ) ^ (-β)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hpP =>
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hp p hpP).pos) _).ne'
  rw [logarithmicPrimonActivity_eq_C_mul_linear_prod hp β, roots_C_mul _ hc_ne,
    roots_prod_X_sub_C]

/-- **All-temperature real-rootedness and strict negativity of the logarithmic Primon activity
polynomial:** unlike `squarefreeCardinalityPolynomial P β` (which has nonreal roots for
`0 < β < β*(P)` when `3 ≤ P.card`), `logarithmicPrimonActivityPolynomial P β` splits completely
over `ℝ` with strictly negative roots at **every** real inverse temperature `β ∈ ℝ`. -/
theorem logarithmicPrimonActivity_splits_and_roots_neg
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (β : ℝ) :
    (logarithmicPrimonActivityPolynomial P β).Splits ∧
    (logarithmicPrimonActivityPolynomial P β).natDegree = P.card ∧
    ∀ x : ℝ, (logarithmicPrimonActivityPolynomial P β).IsRoot x → x < 0 := by
  have hc_ne : (∏ p ∈ P, (p : ℝ) ^ (-β)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hpP =>
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hp p hpP).pos) _).ne'
  have hdeg_lin : (∏ p ∈ P, (X - C (-((p : ℝ) ^ β))) : ℝ[X]).natDegree = P.card := by
    rw [natDegree_prod _ _ (fun p _ => X_sub_C_ne_zero _)]
    simp [natDegree_X_sub_C]
  have hdeg : (logarithmicPrimonActivityPolynomial P β).natDegree = P.card := by
    rw [logarithmicPrimonActivity_eq_C_mul_linear_prod hp β, natDegree_C_mul hc_ne, hdeg_lin]
  have hroots := logarithmicPrimonActivity_roots hp β
  have hcard : (logarithmicPrimonActivityPolynomial P β).roots.card = P.card := by
    rw [hroots, Multiset.card_map, Finset.card_def]
  have hsplit : (logarithmicPrimonActivityPolynomial P β).Splits :=
    splits_iff_card_roots.mpr (hcard.trans hdeg.symm)
  have hne : logarithmicPrimonActivityPolynomial P β ≠ 0 := by
    rw [logarithmicPrimonActivity_eq_C_mul_linear_prod hp β]
    exact mul_ne_zero (C_ne_zero.mpr hc_ne)
      (Finset.prod_ne_zero_iff.mpr fun p _ => X_sub_C_ne_zero _)
  refine ⟨hsplit, hdeg, fun x hx => ?_⟩
  have hmem : x ∈ (logarithmicPrimonActivityPolynomial P β).roots := (mem_roots hne).mpr hx
  rw [hroots, Multiset.mem_map] at hmem
  obtain ⟨p, hp_val, rfl⟩ := hmem
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hp p hp_val).pos
  linarith [Real.rpow_pos_of_pos hp_pos β]

/-- **Exact root-simplicity dichotomy (`Nodup ↔ β ≠ 0` when `2 ≤ P.card`):**
for every prime set `P` with `2 ≤ P.card`, the roots of `logarithmicPrimonActivityPolynomial P β`
are simple (`Nodup`) if and only if `β ≠ 0` (coalescing at `−1` exclusively at `β = 0`). -/
theorem logarithmicPrimonActivity_nodup_iff
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hcard : 2 ≤ P.card) (β : ℝ) :
    (logarithmicPrimonActivityPolynomial P β).roots.Nodup ↔ β ≠ 0 := by
  rw [logarithmicPrimonActivity_roots hp β]
  constructor
  · intro hnod rfl
    simp only [Real.rpow_zero] at hnod
    have hc1 : (P.val.map fun _ : ℕ => (-1 : ℝ)).toFinset ⊆ ({-1} : Finset ℝ) := by
      intro x hx
      rw [Multiset.mem_toFinset, Multiset.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact Finset.mem_singleton_self _
    have hle1 : (P.val.map fun _ : ℕ => (-1 : ℝ)).toFinset.card ≤ 1 :=
      (Finset.card_le_card hc1).trans (by simp)
    have heq := Multiset.toFinset_card_eq_card_iff_nodup.mpr hnod
    rw [Multiset.card_map, Finset.card_def] at heq
    omega
  · intro hβ
    refine P.nodup.map_on fun p hpP q hqP heq => ?_
    have hpow : (p : ℝ) ^ β = (q : ℝ) ^ β := neg_inj.mp heq
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hp p hpP).pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hp q hqP).pos
    have hinv := congrArg (fun u : ℝ => u ^ (1 / β)) hpow
    dsimp only at hinv
    rw [← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le,
      mul_one_div_cancel hβ, Real.rpow_one, Real.rpow_one] at hinv
    exact_mod_cast hinv

/-- **Linear-in-`log K` window root capacity of the logarithmic Primon activity polynomial:**
at **every** fixed `β > 0` and every `d : ℕ`, iterated Bertrand primes produce a finite prime set
`P` of cardinality `d` such that `logarithmicPrimonActivityPolynomial P β` has all `d` simple
negative roots inside `[−2^((d + 1) β) · 2^β, −2^β]` (ratio `K = 2^((d + 1) β)`), growing linearly
in `log K / β` and strictly exceeding the doubly logarithmic `O_β(log log K)` window capacity of
`squarefreeCardinalityPolynomial` for all large `d`. -/
theorem exists_logarithmicPrimonActivity_ratio_window_roots_ge
    {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    let Y₁ : ℝ := (2 : ℝ) ^ β
    let K : ℝ := (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * β)
    let Y₂ : ℝ := K * Y₁
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ P.card = d ∧
      d ≤ (((logarithmicPrimonActivityPolynomial P β).roots.filter
        (fun x : ℝ => -Y₂ ≤ x ∧ x ≤ -Y₁)).card) := by
  classical
  dsimp only
  have hbertrand : ∀ i : ℕ, ∃ q : ℕ, q.Prime ∧ 2 ^ (i + 1) < q ∧ q ≤ 2 ^ (i + 2) := fun i => by
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (pow_pos zero_lt_two (i + 1)).ne'
    refine ⟨q, hq_prime, hq_gt, ?_⟩
    rw [pow_succ _ (i + 1), mul_comm]
    exact hq_le
  let q : ℕ → ℕ := fun i => Classical.choose (hbertrand i)
  have hq_spec : ∀ i : ℕ, (q i).Prime ∧ 2 ^ (i + 1) < q i ∧ q i ≤ 2 ^ (i + 2) :=
    fun i => Classical.choose_spec (hbertrand i)
  have hq_inj : Function.Injective q := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := (hq_spec i).2.2
      have h2 := (hq_spec j).2.1
      have hpow : 2 ^ (i + 2) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
      omega
    · rfl
    · have h1 := (hq_spec j).2.2
      have h2 := (hq_spec i).2.1
      have hpow : 2 ^ (j + 2) ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
      omega
  set P : Finset ℕ := (Finset.range d).image q
  have hP_prime : ∀ p ∈ P, Nat.Prime p := by
    intro p hpP
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpP
    exact (hq_spec i).1
  have hP_card : P.card = d := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_range]
  refine ⟨P, hP_prime, hP_card, ?_⟩
  rw [logarithmicPrimonActivity_roots hP_prime β]
  have hall : (P.val.map fun p : ℕ => -((p : ℝ) ^ β)).filter
      (fun x : ℝ => -((2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * β) * (2 : ℝ) ^ β) ≤ x ∧ x ≤ -(2 : ℝ) ^ β) =
      P.val.map fun p : ℕ => -((p : ℝ) ^ β) := by
    rw [Multiset.filter_eq_self]
    intro x hx
    obtain ⟨p, hp_val, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨i, hi_r, rfl⟩ := Finset.mem_image.mp hp_val
    have hi_lt : i < d := Finset.mem_range.mp hi_r
    have hq_ge2 : (2 : ℝ) ≤ (q i : ℝ) := by
      have : 2 ≤ 2 ^ (i + 1) := le_self_pow₀ one_le_two (by omega)
      exact_mod_cast this.trans (hq_spec i).2.1.le
    have hq_hi : (q i : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
      have : q i ≤ 2 ^ (d + 2) := (hq_spec i).2.2.trans (Nat.pow_le_pow_right zero_lt_two (by omega))
      exact_mod_cast this
    have hlo_pow : (2 : ℝ) ^ β ≤ (q i : ℝ) ^ β :=
      Real.rpow_le_rpow zero_le_two hq_ge2 hβ.le
    have hhi_pow : (q i : ℝ) ^ β ≤ (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * β) * (2 : ℝ) ^ β := by
      calc (q i : ℝ) ^ β
          ≤ ((2 : ℝ) ^ (d + 2)) ^ β := Real.rpow_le_rpow (by positivity) hq_hi hβ.le
        _ = (2 : ℝ) ^ (((d + 2 : ℕ) : ℝ) * β) := by
            rw [← Real.rpow_natCast 2 (d + 2), ← Real.rpow_mul zero_le_two]
        _ = (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) * β) * (2 : ℝ) ^ β := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    exact ⟨neg_le_neg hhi_pow, neg_le_neg hlo_pow⟩
  rw [hall, Multiset.card_map, ← Finset.card_def, hP_card]

#print axioms no_oneSided_realRooted_tendstoUniformlyOn_Icc_XiC
#print axioms no_nonnegShift_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC
#print axioms populationSlope_diff_ge_two_pow
#print axioms card_roots_squarefreeCardinality_ratio_window_le
#print axioms card_roots_squarefreeCardinality_cold_ratio_window_le
#print axioms exists_xiAnnulusMultiplicity_gt
#print axioms no_affine_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC
#print axioms no_symmetrized_squarefreeCardinality_tendstoUniformlyOn_Icc_XiC
#print axioms logarithmicPrimonActivity_eq_prod
#print axioms logarithmicPrimonActivity_splits_and_roots_neg
#print axioms logarithmicPrimonActivity_nodup_iff
#print axioms exists_logarithmicPrimonActivity_ratio_window_roots_ge

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimonActivity
