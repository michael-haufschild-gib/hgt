import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius.DirectAnnihilatingGaussianMobiusDuality
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.IntrinsicEulerAndHyperbolaTail

/-!
# Dual-Hyperbola Floor-Quotient Möbius Identity, Top-Octave Negation, and Over-Horizon Pure-Direct Zero-Dual Möbius Sieve

This module connects Route IMT's floor-quotient incomplete Möbius blocks (`moebiusDirichletBlock`)
directly to pre-truncated Gaussian and arbitrary-profile Möbius sieves, eliminating all reflected
dual sums, `zetaChi` evaluations, pole counterterms, and Bernoulli boundary sums in the
over-horizon pure-direct regime:

1. **Universal dual-hyperbola floor-quotient Möbius identity and top-octave negation
   (`dirichletSurgWeight_moebius_eq_neg_sum_gt`,
   `dirichletSurgWeight_moebius_eq_neg_moebius_of_gt_half`,
   `sum_dirichletSurgWeight_moebius_eq_one_sub_quotient_sum`,
   `weightedRadialCutoff_moebius_eq_one_sub_quotient_blocks`,
   `convolvedGaussianDirectSum_moebius_eq_cutoff_sub_quotient_sum`)**:
   for every `1 ≤ M ≤ X` and every profile `Ψ : ℕ → ℂ`,
   `∑_{n=1}^X dirichletSurgWeight M moebiusReal n * Ψ n = Ψ 1 - ∑_{q=1}^{⌊X / (M + 1)⌋} ∑_{d = M + 1}^{⌊X / q⌋} moebiusReal d * Ψ (q * d)`.
   At `M = X / 2` (`2 ≤ X`), `⌊X / (M + 1)⌋ = 1` and `dirichletSurgWeight (X / 2) moebiusReal n = -moebiusReal n`
   across the entire top octave `X / 2 < n ≤ X`.

2. **Over-horizon pure-direct zero-dual Möbius sieve and pole-cleared Stage-3 `RH` equivalence
   (`exists_overHorizon_pureDirect_moebius_hyperbola_on_right_strip`,
   `moebius_powerSaving_pureDirect_zeroDual_gaussian_margin`,
   `poleClearedConvolvedGaussianDirectSum`,
   `rh_iff_poleCleared_pureDirect_moebius_sub_69993_above_184`)**:
   for every `η > 0` and `B : ℝ`, across `1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`, and
   `1 ≤ M ≤ |Im w|^{η / 2}`, setting `x₀ = |Im w|^{1 + η}` and `X = max M ⌈|Im w|^{1 + 2η}⌉₊`
   places every divisor scale `x₀ / d ≥ |Im w|^{1 + η / 2}` strictly over-horizon, annihilating the
   entire infinite dual series (`L_dual = 0`) and pole residue below `|Im w|^{-B}`, achieving
   uniform high-ordinate Möbius power saving with zero dual/pole/boundary terms (`η = 1`), while
   dyadic pole clearing at `(y^{1 + η}, 2 y^{1 + η})` (`y ≥ |Im w|`) cancels the `s = 1` pole
   identically and characterizes `RiemannHypothesis` on `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius

open Complex Filter Set Metric MeasureTheory Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
open _root_.RHTower
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Universal Dual-Hyperbola Floor-Quotient Möbius Identity and Top-Octave Negation -/

/-- For every `1 ≤ M` and `M < n`, Möbius inversion `∑_{d ∣ n} μ(d) = 0` negates the sub-horizon
surgery weight into the super-horizon divisor sum `-∑_{M + 1 ≤ d ≤ n, d ∣ n} μ(d)`. -/
theorem dirichletSurgWeight_moebius_eq_neg_sum_gt
    {M n : ℕ} (hM1 : 1 ≤ M) (hMn : M < n) :
    dirichletSurgWeight M moebiusReal n =
      -(∑ d ∈ Finset.Icc (M + 1) n, if d ∣ n then moebiusReal d else 0) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ne1 : n ≠ 1 := by omega
  have hfull := dirichletSurgWeight_moebiusReal_of_le hn1 le_rfl
  rw [if_neg hn_ne1] at hfull
  unfold dirichletSurgWeight at hfull ⊢
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
    rw [Finset.disjoint_left]
    intro d h1 h2; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj] at hfull
  linarith

/-- **Top-octave Möbius negation (`M = X / 2`, `2 ≤ X`):**
for every integer `n` in the top dyadic octave `X / 2 < n ≤ X`, `n` is its own unique divisor
exceeding `X / 2`, so `dirichletSurgWeight (X / 2) moebiusReal n = -moebiusReal n`. -/
theorem dirichletSurgWeight_moebius_eq_neg_moebius_of_gt_half
    {X n : ℕ} (hX2 : 2 ≤ X) (hlo : X / 2 < n) (hhi : n ≤ X) :
    dirichletSurgWeight (X / 2) moebiusReal n = -moebiusReal n := by
  have hM1 : 1 ≤ X / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
  rw [dirichletSurgWeight_moebius_eq_neg_sum_gt hM1 hlo, neg_inj]
  rw [Finset.sum_eq_single n]
  · exact if_pos (dvd_refl n)
  · intro d hd hdn
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
    refine if_neg fun hdiv => ?_
    rcases hdiv with ⟨q, rfl⟩
    have hq_ge2 : 2 ≤ q := by
      rcases q with _ | _ | q'
      · simp at hd_hi; omega
      · exact absurd (Nat.mul_one d).symm hdn
      · omega
    have h2d : 2 * (X / 2 + 1) ≤ d * q :=
      Nat.mul_comm 2 (X / 2 + 1) ▸ Nat.mul_le_mul hd_lo hq_ge2
    have hX_div := Nat.div_add_mod X 2
    have hX_mod := Nat.mod_lt X zero_lt_two
    omega
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hlo, le_rfl⟩) hnot

/-- **Universal Dual-Hyperbola Floor-Quotient Möbius Identity:**
for every `1 ≤ M ≤ X` and every profile `Ψ : ℕ → ℂ`,
`∑_{n=1}^X dirichletSurgWeight M moebiusReal n * Ψ n = Ψ 1 - ∑_{q=1}^{⌊X / (M + 1)⌋} ∑_{d = M + 1}^{⌊X / q⌋} moebiusReal d * Ψ (q * d)`. -/
theorem sum_dirichletSurgWeight_moebius_eq_one_sub_quotient_sum
    {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (Ψ : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, (dirichletSurgWeight M moebiusReal n : ℂ) * Ψ n) =
      Ψ 1 -
        ∑ q ∈ Finset.Icc 1 (X / (M + 1)),
          ∑ d ∈ Finset.Icc (M + 1) (X / q),
            (moebiusReal d : ℂ) * Ψ (q * d) := by
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Icc (M + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : (∑ n ∈ Finset.Icc 1 M, (dirichletSurgWeight M moebiusReal n : ℂ) * Ψ n) = Ψ 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [dirichletSurgWeight_moebiusReal_of_le le_rfl hM1]
    · intro n hn hn1
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
      rw [dirichletSurgWeight_moebiusReal_of_le hn_lo hn_hi, if_neg hn1]
      simp
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩) hnot
  rw [hhead, sub_eq_add_neg]
  congr 1
  have htail_neg :
      (∑ n ∈ Finset.Icc (M + 1) X, (dirichletSurgWeight M moebiusReal n : ℂ) * Ψ n) =
        -(∑ n ∈ Finset.Icc (M + 1) X,
            ∑ d ∈ Finset.Icc (M + 1) X,
              if d ∣ n then (moebiusReal d : ℂ) * Ψ n else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    rw [dirichletSurgWeight_moebius_eq_neg_sum_gt hM1 hn_lo, Complex.ofReal_neg, neg_mul, neg_inj,
      Complex.ofReal_sum, Finset.sum_mul]
    have hsplit_n : Finset.Icc (M + 1) X = Finset.Icc (M + 1) n ∪ Finset.Icc (n + 1) X := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_n : Disjoint (Finset.Icc (M + 1) n) (Finset.Icc (n + 1) X) := by
      rw [Finset.disjoint_left]
      intro d h1 h2; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hsplit_n, Finset.sum_union hdisj_n]
    have hzero_gt : (∑ d ∈ Finset.Icc (n + 1) X,
        if d ∣ n then (moebiusReal d : ℂ) * Ψ n else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => if_neg fun hdiv => ?_
      have hn_pos : 0 < n := by omega
      have := Nat.le_of_dvd hn_pos hdiv
      have := (Finset.mem_Icc.mp hd).1
      omega
    rw [hzero_gt, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  rw [htail_neg, neg_inj, Finset.sum_comm]
  have hd_reindex :
      (∑ d ∈ Finset.Icc (M + 1) X,
        ∑ n ∈ Finset.Icc (M + 1) X,
          if d ∣ n then (moebiusReal d : ℂ) * Ψ n else 0) =
      ∑ d ∈ Finset.Icc (M + 1) X,
        ∑ q ∈ Finset.Icc 1 (X / d), (moebiusReal d : ℂ) * Ψ (q * d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd_lo, _⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun n => n / d) (fun q => q * d) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn_mem, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_mem
      rcases hdn with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hq0 <;> [simp at hn_lo; exact hq0]
      rw [Nat.mul_div_cancel_left q hd_pos]
      exact Finset.mem_Icc.mpr ⟨hq1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hn_hi)⟩
    · intro q hq
      obtain ⟨hq1, hq_hi⟩ := Finset.mem_Icc.mp hq
      have hqd_ge : M + 1 ≤ q * d :=
        hd_lo.trans (Nat.le_mul_of_pos_left d hq1)
      have hqd_le : q * d ≤ X := (Nat.le_div_iff_mul_le hd_pos).mp hq_hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqd_ge, hqd_le⟩, dvd_mul_left d q⟩
    · intro n hn; exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    · intro q _; exact Nat.mul_div_cancel _ hd_pos
    · intro n hn
      congr 2
      exact (Nat.div_mul_cancel (Finset.mem_filter.mp hn).2).symm
  rw [hd_reindex]
  have hM1_pos : 0 < M + 1 := by omega
  have hswap_qd :
      (∑ d ∈ Finset.Icc (M + 1) X,
        ∑ q ∈ Finset.Icc 1 (X / d), (moebiusReal d : ℂ) * Ψ (q * d)) =
      ∑ d ∈ Finset.Icc (M + 1) X,
        ∑ q ∈ Finset.Icc 1 (X / (M + 1)),
          if d ≤ X / q then (moebiusReal d : ℂ) * Ψ (q * d) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd_lo, _⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨hq1, hqd⟩
      have hqM : q ≤ X / (M + 1) := hqd.trans (Nat.div_le_div_left hd_lo hM1_pos)
      have hq_pos : 0 < q := by omega
      have hdq : d ≤ X / q :=
        (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hqd)
      exact ⟨⟨hq1, hqM⟩, hdq⟩
    · intro ⟨⟨hq1, _⟩, hdq⟩
      have hq_pos : 0 < q := by omega
      have hqd : q ≤ X / d :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq_pos).mp hdq)
      exact ⟨hq1, hqd⟩
  rw [hswap_qd, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨⟨hd_lo, _⟩, hdq⟩; exact ⟨hd_lo, hdq⟩
  · intro ⟨hd_lo, hdq⟩
    exact ⟨⟨hd_lo, hdq.trans (Nat.div_le_self X q)⟩, hdq⟩

/-- **Sharp radial Dirichlet floor-quotient `moebiusDirichletBlock` formula (`1 ≤ M ≤ X`):**
`weightedRadialCutoff (dirichletSurgWeight M moebiusReal) X w = 1 - ∑_{q=1}^{⌊X / (M + 1)⌋} q^{-w} moebiusDirichletBlock (M + 1) (X / q) w`. -/
theorem weightedRadialCutoff_moebius_eq_one_sub_quotient_blocks
    {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (w : ℂ) :
    weightedRadialCutoff (dirichletSurgWeight M moebiusReal) X w =
      1 - ∑ q ∈ Finset.Icc 1 (X / (M + 1)),
        (q : ℂ) ^ (-w) * moebiusDirichletBlock (M + 1) (X / q) w := by
  have hunf : weightedRadialCutoff (dirichletSurgWeight M moebiusReal) X w =
      ∑ n ∈ Finset.Icc 1 X, (dirichletSurgWeight M moebiusReal n : ℂ) * (n : ℂ) ^ (-w) := by
    unfold weightedRadialCutoff _root_.RHTower.dirichletPoly
    rfl
  rw [hunf, sum_dirichletSurgWeight_moebius_eq_one_sub_quotient_sum hM1 hMX (fun n => (n : ℂ) ^ (-w))]
  simp only [Nat.cast_one, Complex.one_cpow]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold moebiusDirichletBlock
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcpow : ((q * d : ℕ) : ℂ) ^ (-w) = (q : ℂ) ^ (-w) * (d : ℂ) ^ (-w) := by
    rw [Nat.cast_mul, show (q : ℂ) * (d : ℂ) = ((q : ℝ) : ℂ) * ((d : ℝ) : ℂ) by simp,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg d)]
    simp
  rw [hcpow]
  ring

/-- **Gaussian scale-matched floor-quotient incomplete Möbius formula (`1 ≤ M ≤ X`):**
`convolvedGaussianDirectSum M moebiusReal x₀ X w = Φ(1 / x₀) - ∑_{q=1}^{⌊X / (M + 1)⌋} q^{-w} ∑_{d = M + 1}^{⌊X / q⌋} μ(d) d^{-w} Φ((q * d) / x₀)`. -/
theorem convolvedGaussianDirectSum_moebius_eq_cutoff_sub_quotient_sum
    {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (x₀ : ℝ) (w : ℂ) :
    convolvedGaussianDirectSum M moebiusReal x₀ X w =
      smoothAFECutoff (1 / x₀) -
        ∑ q ∈ Finset.Icc 1 (X / (M + 1)),
          (q : ℂ) ^ (-w) *
            ∑ d ∈ Finset.Icc (M + 1) (X / q),
              (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
                smoothAFECutoff (((q * d : ℕ) : ℝ) / x₀) := by
  rw [convolvedGaussianDirectSum_eq_weighted]
  have hassoc :
      (∑ n ∈ Finset.Icc 1 X,
        (dirichletSurgWeight M moebiusReal n : ℂ) * (n : ℂ) ^ (-w) *
          smoothAFECutoff ((n : ℝ) / x₀)) =
      ∑ n ∈ Finset.Icc 1 X,
        (dirichletSurgWeight M moebiusReal n : ℂ) *
          ((n : ℂ) ^ (-w) * smoothAFECutoff ((n : ℝ) / x₀)) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hassoc, sum_dirichletSurgWeight_moebius_eq_one_sub_quotient_sum hM1 hMX
    (fun n => (n : ℂ) ^ (-w) * smoothAFECutoff ((n : ℝ) / x₀))]
  simp only [Nat.cast_one, Complex.one_cpow, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcpow : ((q * d : ℕ) : ℂ) ^ (-w) = (q : ℂ) ^ (-w) * (d : ℂ) ^ (-w) := by
    rw [Nat.cast_mul, show (q : ℂ) * (d : ℂ) = ((q : ℝ) : ℂ) * ((d : ℝ) : ℂ) by simp,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg d)]
    simp
  rw [hcpow]
  ring

/-! ### Part 2: Over-Horizon Pure-Direct Zero-Dual Möbius Sieve on the Right Critical Strip -/

/-- **Over-horizon pure-direct zero-dual Gaussian Möbius rapid-decay theorem
(`1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`):**
for every `η > 0` and `B : ℝ`, there exists `E > 0` such that across all `1 / 2 ≤ Re w ≤ 20999 / 24000`,
`184 < |Im w|`, `|c(d)| ≤ 1`, and `1 ≤ M` with `(M : ℝ) ≤ |Im w|^{η / 2}`, setting
`x₀ = |Im w|^{1 + η}` and `X = max M ⌈|Im w|^{1 + 2η}⌉₊` annihilates the entire infinite reflected
dual series (`L_dual = 0`) and pole residue below `|Im w|^{-B}`, approximating
`Q_{M,c}(w) ζ(w)` by the **pure-direct** sum `convolvedGaussianDirectSum M c x₀ X w` within
`E |Im w|^{-B}`. -/
theorem exists_overHorizon_pureDirect_moebius_hyperbola_on_right_strip
    {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ (w : ℂ) (M : ℕ) (c : ℕ → ℝ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        1 ≤ M → (M : ℝ) ≤ |w.im| ^ (η / 2) → (∀ d : ℕ, |c d| ≤ 1) →
        let x₀ : ℝ := |w.im| ^ (1 + η)
        let X : ℕ := max M (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖dirichletSurgPoly M c w * riemannZeta w -
            convolvedGaussianDirectSum M c x₀ X w‖ ≤
          E * |w.im| ^ (-B) := by
  set B₀ : ℝ := max 1 B
  have hB_le : B ≤ B₀ := le_max_right 1 B
  set A : ℕ := max 2 (Nat.ceil ((B₀ + 2 + 3 * η) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : B₀ + 2 + 3 * η ≤ (A : ℝ) * η := by
    have hc : (B₀ + 2 + 3 * η) / η ≤ (Nat.ceil ((B₀ + 2 + 3 * η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 2 + 3 * η) / η) : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right 2 _
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((B₀ + 1 + η) / η))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : B₀ + 1 + η ≤ (r : ℝ) * η := by
    have hc : (B₀ + 1 + η) / η ≤ (Nat.ceil ((B₀ + 1 + η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 1 + η) / η) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 _
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ :=
    exists_rpow_mul_exp_neg_quarter_sq_le (B₀ + 2 + 2 * η)
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  set S_p2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hSp2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ => by positivity
  set E : ℝ := (2 : ℝ) ^ (A + 1) * C_dir + (2 : ℝ) ^ (2 * r) * K_dual * S_p2 +
    Real.exp 1 * K_exp + 1
  refine ⟨E, by dsimp only [E]; positivity,
    fun w M c hlo hhi him hM1 hM_im hc => ?_⟩
  dsimp only
  set τ : ℝ := |w.im|
  have hτ1 : 1 ≤ τ := by dsimp only [τ]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  set x₀ : ℝ := τ ^ (1 + η)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hτ_pos _
  have hx₀_ge1 : 1 ≤ x₀ := Real.one_le_rpow hτ1 (by linarith)
  set X : ℕ := max M (Nat.ceil (τ ^ (1 + 2 * η)))
  have hMX : M ≤ X := le_max_left _ _
  have hX_ge : τ ^ (1 + 2 * η) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right M _)
  have hcarrier_zero :
      convolvedGaussianAFECarrier M c x₀ X (fun _ => 0) w =
        convolvedGaussianDirectSum M c x₀ X w := by
    unfold convolvedGaussianAFECarrier
    simp
  rw [← hcarrier_zero]
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  rw [convolvedGaussianAFECarrier_error_decomp M c hx₀_pos X (fun _ => 0) hw0 hw1]
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hbd_dir :
      ‖∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
        ((2 : ℝ) ^ (A + 1) * C_dir) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 M,
        ‖(c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
          (2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - η / 2) := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
      have hdX : d ≤ X := hdM.trans hMX
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
      have hwA : 1 < w.re + (A : ℝ) := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2; linarith
      have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
      have hsh_d : Summable (fun j : ℕ =>
          ‖(((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) :=
        (summable_nat_add_iff
          (f := fun n : ℕ =>
            ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) (X / d)).mpr
          hsum_d.norm
      have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2; linarith
      have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
        ((hC_dir w (x₀ / (d : ℝ)) hxd_pos hwA (X / d) hq1).trans
          (mul_le_mul_of_nonneg_left
            (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
      have hcd_le : ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (hc d)
      have hq_ge : (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
        have hlt : X < 2 * d * (X / d) := by
          have := Nat.div_add_mod X d
          have := Nat.mod_lt X hd1
          have := Nat.le_mul_of_pos_right d hq1
          omega
        exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hlt.le)
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
      have hq_pow : ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
          ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by exact_mod_cast (hd1.trans hdX)) (by positivity))
          hq_ge hexp_neg
      have halg_d : (d : ℝ) ^ (-w.re) *
          (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
            ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
          (2 : ℝ) ^ (A + 1) * C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
        have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (hd1.trans hdX)
        rw [Real.div_rpow hx₀_pos.le hd_pos.le,
          Real.div_rpow hXr_pos.le (by positivity : 0 ≤ 2 * (d : ℝ)),
          Real.mul_rpow zero_le_two hd_pos.le]
        have hd_comb : (d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ *
            ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ = (d : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_neg hd_pos.le (A : ℝ),
            ← Real.rpow_neg hd_pos.le (1 - (w.re + (A : ℝ))),
            ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1; ring
        have hd_le1 : (d : ℝ) ^ (-1 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by norm_num)
        have h2_pow : ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) (A + 1)]
          exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by push_cast; linarith)
        have hrew : (d : ℝ) ^ (-w.re) *
            (C_dir * (x₀ ^ (A : ℝ) / (d : ℝ) ^ (A : ℝ)) *
              ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
                ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) * (d : ℝ) ^ (1 - (w.re + (A : ℝ)))))) =
            ((d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ * ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹) *
              ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
              (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, hd_comb]
        have hfac_pos : 0 ≤ C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
          by positivity
        have h12 : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤
            1 * (2 : ℝ) ^ (A + 1) :=
          mul_le_mul hd_le1 h2_pow (by positivity) zero_le_one
        nlinarith
      have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B - η / 2) := by
        have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
        calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
            ≤ (τ ^ (1 + η)) ^ (A : ℝ) * (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = τ ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le,
                ← Real.rpow_add hτ_pos]
          _ ≤ τ ^ (-B - η / 2) := by
              refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
              have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                  -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
              have hle_lin : (1 + 2 * η) * (1 - w.re) ≤ 1 + 2 * η :=
                mul_le_of_le_one_right (by positivity) (by linarith)
              linarith
      rw [norm_mul]
      calc ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-w.re) *
              (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
                ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-w.re) *
              (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
                ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
        _ ≤ (2 : ℝ) ^ (A + 1) * C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            halg_d
        _ ≤ (2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - η / 2) :=
            mul_le_mul_of_nonneg_left hX_pow (by positivity)
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - η / 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (A + 1) * C_dir * ((M : ℝ) * τ ^ (-B - η / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir) * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (M : ℝ) * τ ^ (-B - η / 2) ≤ τ ^ (η / 2) * τ ^ (-B - η / 2) :=
                mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hbd_dual :
      ‖∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)‖ ≤
        ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 M,
        ‖(c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)‖ ≤
          ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - η / 2) := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hd_le_η2 : (d : ℝ) ≤ τ ^ (η / 2) :=
        (by exact_mod_cast hdM : (d : ℝ) ≤ (M : ℝ)).trans hM_im
      have hxd_ge : τ ^ (1 + η / 2) ≤ x₀ / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        calc τ ^ (1 + η / 2) * (d : ℝ)
            ≤ τ ^ (1 + η / 2) * τ ^ (η / 2) :=
              mul_le_mul_of_nonneg_left hd_le_η2 (by positivity)
          _ = x₀ := by
              dsimp only [x₀]; rw [← Real.rpow_add hτ_pos]; congr 1; ring
      have hcd_le : ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_one₀ (hc d) (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
      have hcoeff_d := (hK_dual w (x₀ / (d : ℝ)) hlo hhi hxd_pos).1
      have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
        have h2τ : 1 + τ ≤ 2 * τ := by linarith
        calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) h2τ (2 * r)
          _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
      have hmaj_m : ∀ j : ℕ,
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)‖ ≤
            (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r)) *
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun j => by
        simp only [Nat.add_zero]
        have h0 := hcoeff_d j
        have hle_p2 : ((j + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤
            ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
          push_cast
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos j) (by linarith)
        exact h0.trans (mul_le_mul_of_nonneg_left hle_p2 (by positivity))
      have hsum_du : Summable (fun j : ℕ =>
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj_m (hsum_p2.mul_left _)
      have hts_du : ‖∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)‖ ≤
          (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r)) * S_p2 :=
        (norm_tsum_le_tsum_norm hsum_du).trans
          ((hsum_du.tsum_le_tsum hmaj_m (hsum_p2.mul_left _)).trans_eq tsum_mul_left)
      have hscale_low : (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) ≤
          τ ^ (-B - η / 2) := by
        have hexp_neg : -2 * (r : ℝ) ≤ 0 := by
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1; linarith
        calc (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))
            ≤ (τ ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge hexp_neg) (by positivity)
          _ = τ ^ (-(r : ℝ) * η) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]; congr 1; ring
          _ ≤ τ ^ (-B - η / 2) :=
              Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
      rw [norm_mul]
      calc ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
          ≤ 1 * ((K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r)) * S_p2) :=
            mul_le_mul hcd_le hts_du (norm_nonneg _) zero_le_one
        _ ≤ (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
              ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)))) * S_p2 := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1τ_le (by positivity)) hSp2_nn
        _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
              ((x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - η / 2) :=
            mul_le_mul_of_nonneg_left hscale_low (by positivity)
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - η / 2)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * ((M : ℝ) * τ ^ (-B - η / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (M : ℝ) * τ ^ (-B - η / 2) ≤ τ ^ (η / 2) * τ ^ (-B - η / 2) :=
                mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hbd_pole :
      ‖(∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀‖ ≤
        (Real.exp 1 * K_exp) * τ ^ (-B) := by
    rw [norm_mul]
    have hsum_c : ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ ≤ (M : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * ((d : ℂ)⁻¹)‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
            exact mul_le_one₀ (hc d) (by positivity) (inv_le_one_of_one_le₀ hd1)
        _ = (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hw1 him hx₀_ge1
    have hexp_dom : τ ^ (B₀ + 2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
    have hexp_le : Real.exp (1 - τ ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hMx_le : (M : ℝ) * x₀ ≤ τ ^ (2 + 2 * η) := by
      calc (M : ℝ) * x₀ ≤ τ ^ (η / 2) * τ ^ (1 + η) :=
            mul_le_mul hM_im le_rfl (by positivity) (by positivity)
        _ = τ ^ (1 + 3 * η / 2) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
        _ ≤ τ ^ (2 + 2 * η) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    calc ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ * ‖smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ (M : ℝ) * (x₀ * Real.exp (1 - τ ^ (2 : ℕ))) :=
          mul_le_mul hsum_c hpole (norm_nonneg _) (Nat.cast_nonneg M)
      _ = ((M : ℝ) * x₀) * Real.exp (1 - τ ^ (2 : ℕ)) := by ring
      _ ≤ τ ^ (2 + 2 * η) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4)) :=
          mul_le_mul hMx_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = Real.exp 1 * (τ ^ (B₀ + 2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by
          have h1 : τ ^ (B₀ + 2 + 2 * η) * τ ^ (-B₀) = τ ^ (2 + 2 * η) := by
            rw [← Real.rpow_add hτ_pos]; congr 1; ring
          calc τ ^ (2 + 2 * η) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))
              = Real.exp 1 * (τ ^ (2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by ring
            _ = Real.exp 1 * ((τ ^ (B₀ + 2 + 2 * η) * τ ^ (-B₀)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by rw [h1]
            _ = Real.exp 1 * (τ ^ (B₀ + 2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by ring
      _ ≤ (Real.exp 1 * K_exp) * τ ^ (-B₀) := by
          have := mul_le_mul_of_nonneg_left hexp_dom (Real.exp_nonneg 1)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ (Real.exp 1 * K_exp) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity)
  have ht1 := norm_sub_le
    ((∑ d ∈ Finset.Icc 1 M,
        (c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
     (∑ d ∈ Finset.Icc 1 M,
        (c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)))
    ((∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) * smoothAFEZetaShiftedPoleResidue w x₀)
  have ht2 := norm_sub_le
    (∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ,
          (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ)))))
    (∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0))
  have hτ_nn : 0 ≤ τ ^ (-B) := Real.rpow_nonneg hτ_pos.le _
  dsimp only [E]
  nlinarith

/-- **Pure-direct zero-dual high-ordinate Möbius power-saving margin (`η = 1`):**
there exist `B_mob > 0`, `E_pd > 0`, and `U₀ ≥ exp 100` such that across
`1 / 2 < σ ≤ 69993 / 80000`, `U ≥ U₀`, `M = ⌊U^{1/4}⌋₊`, and `[T₁, T₂] ⊂ (U/4, U/2)`,
the **pure-direct** Gaussian sum `convolvedGaussianDirectSum M moebiusReal (t^2) (max M ⌈t^3⌉₊) w`
(with **zero** dual terms, **zero** `zetaChi` evaluations, **zero** pole counterterms, and
**zero** Bernoulli boundary sums) satisfies `≤ E_pd t⁻¹ ≤ 1 / 10` at any zero `ζ(w) = 0` and
`≥ 2 / 5` across all `t ∈ [T₁, T₂] \ badSet`. -/
theorem moebius_powerSaving_pureDirect_zeroDual_gaussian_margin :
    ∃ B_mob E_pd U₀ : ℝ, 0 < B_mob ∧ 0 < E_pd ∧ Real.exp 100 ≤ U₀ ∧
      ∀ {σ U T₁ T₂ : ℝ}, 1 / 2 < σ → σ ≤ 69993 / 80000 → U₀ ≤ U →
        U / 4 < T₁ → T₁ ≤ T₂ → T₂ < U / 2 →
        let M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
        let badSet : Set ℝ := {t ∈ Icc T₁ T₂ |
          (1 / 2 : ℝ) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
            dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖}
        MeasurableSet badSet ∧
        (volume badSet).toReal ≤
          4 * B_mob * (Real.log U + 2) ^ 5 * U ^ (1 - (σ - 1 / 2) / 5) ∧
        (∀ t ∈ Icc T₁ T₂,
          let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          let X : ℕ := max M (Nat.ceil (t ^ (3 : ℝ)))
          E_pd * t ^ (-1 : ℝ) ≤ 1 / 10 ∧
          (riemannZeta w = 0 →
            ‖convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ)) X w‖ ≤
              E_pd * t ^ (-1 : ℝ))) ∧
        (∀ t ∈ Icc T₁ T₂ \ badSet,
          let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          let X : ℕ := max M (Nat.ceil (t ^ (3 : ℝ)))
          (2 / 5 : ℝ) ≤ ‖convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ)) X w‖ ∧
          E_pd * t ^ (-1 : ℝ) + 3 / 10 ≤
            ‖convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ)) X w‖) := by
  obtain ⟨B_mob, hB_pos, hmob⟩ := moebius_mollifier_powerSaving_highOrdinate_margin
  obtain ⟨E_pd, hE_pos, hpd⟩ :=
    exists_overHorizon_pureDirect_moebius_hyperbola_on_right_strip (η := 1) one_pos (1 : ℝ)
  set U₀ : ℝ := max (Real.exp 100) (40 * E_pd)
  refine ⟨B_mob, E_pd, U₀, hB_pos, hE_pos, le_max_left _ _,
    fun {σ U T₁ T₂} hσ hσ_hi hU hT₁ hT hT₂ => ?_⟩
  have hU_exp : Real.exp 100 ≤ U := (le_max_left _ _).trans hU
  have hU_E : 40 * E_pd ≤ U := (le_max_right _ _).trans hU
  obtain ⟨-, hmeas, hvol, _⟩ := hmob hσ (by linarith) hU_exp hT₁ hT hT₂
  set M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
  have hU_big : (10000 : ℝ) ≤ U := by
    have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have hp5 : (21 : ℝ) ^ 5 ≤ (Real.exp 20) ^ 5 := pow_le_pow_left₀ (by norm_num) he20 5
    rw [← Real.exp_nat_mul] at hp5
    have he100 : Real.exp ((5 : ℕ) * 20) ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    have h21 : (10000 : ℝ) ≤ (21 : ℝ) ^ 5 := by norm_num
    linarith
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ U ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast h1)
  have hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hpt : ∀ t ∈ Icc T₁ T₂,
      let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      let X : ℕ := max M (Nat.ceil (t ^ (3 : ℝ)))
      E_pd * t ^ (-1 : ℝ) ≤ 1 / 10 ∧
      ‖dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ)) X w‖ ≤
        E_pd * t ^ (-1 : ℝ) := by
    intro t ht
    dsimp only
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have ht_lo : U / 4 < t := lt_of_lt_of_le hT₁ ht.1
    have ht_hi : t < U / 2 := lt_of_le_of_lt ht.2 hT₂
    have ht_pos : 0 < t := by linarith
    have hw_re : w.re = σ := by simp [w]
    have hw_im : |w.im| = t := by
      have him : w.im = t := by simp [w]
      rw [him, abs_of_pos ht_pos]
    have hM_sqrt_t : (M : ℝ) ≤ t ^ ((1 : ℝ) / 2) := by
      have hU_quarter : (2 : ℝ) ≤ U ^ (1 / 4 : ℝ) := by
        calc (2 : ℝ) ≤ (10000 : ℝ) ^ (1 / 4 : ℝ) := by
              have : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
              rw [this, ← Real.rpow_natCast 10 4, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ U ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hU_big (by norm_num)
      have hprod : U ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) = U ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by linarith : 0 < U)]; norm_num
      have hU4_half : (U / 4) ^ ((1 : ℝ) / 2) = U ^ (1 / 2 : ℝ) / 2 := by
        rw [Real.div_rpow (by linarith) (by norm_num)]
        have : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two]
          norm_num
        rw [this]
      calc (M : ℝ) ≤ U ^ (1 / 4 : ℝ) := hM_le
        _ ≤ U ^ (1 / 2 : ℝ) / 2 := by nlinarith
        _ = (U / 4) ^ ((1 : ℝ) / 2) := hU4_half.symm
        _ ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by linarith) ht_lo.le (by norm_num)
    have hthr_le : E_pd * t ^ (-1 : ℝ) ≤ 1 / 10 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ ht_pos (by norm_num)]
      linarith
    have hbd := hpd w M moebiusReal (by rw [hw_re]; linarith)
      (by rw [hw_re]; linarith) (by rw [hw_im]; linarith) hM1
      (by rw [hw_im]; exact hM_sqrt_t) habs_mob
    dsimp only at hbd
    rw [hw_im, show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 * 1 = 3 by norm_num] at hbd
    exact ⟨hthr_le, hbd⟩
  refine ⟨hmeas, hvol, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hthr_le, hbd⟩ := hpt t ht
    refine ⟨hthr_le, fun hζ => ?_⟩
    simpa only [hζ, mul_zero, zero_sub, norm_neg] using hbd
  · obtain ⟨hthr_le, hbd⟩ := hpt t ht.1
    dsimp only
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    set X : ℕ := max M (Nat.ceil (t ^ (3 : ℝ)))
    have hnot_bad : ¬ ((1 / 2 : ℝ) <
        ‖riemannZeta w * dirichletSurgPoly M moebiusReal w - 1‖) := fun hgt =>
      ht.2 ⟨ht.1, hgt⟩
    have hmol_close : ‖dirichletSurgPoly M moebiusReal w * riemannZeta w - 1‖ ≤ 1 / 2 := by
      rw [mul_comm]; exact not_lt.mp hnot_bad
    have hmol_ge : (1 / 2 : ℝ) ≤ ‖dirichletSurgPoly M moebiusReal w * riemannZeta w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (dirichletSurgPoly M moebiusReal w * riemannZeta w)
      rw [norm_sub_rev, norm_one] at h; linarith
    have hcarrier_ge : (2 / 5 : ℝ) ≤
        ‖convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ)) X w‖ := by
      have h := norm_sub_norm_le
        (dirichletSurgPoly M moebiusReal w * riemannZeta w)
        (convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ)) X w)
      linarith
    exact ⟨hcarrier_ge, by linarith⟩

/-- Dyadic pole-cleared pure-direct Gaussian Möbius carrier at scale `x₀` (canceling
`smoothAFEZetaShiftedPoleResidue` identically for arbitrary `x₀ > 0` while keeping zero dual terms). -/
def poleClearedConvolvedGaussianDirectSum
    (M : ℕ) (c : ℕ → ℝ) (x₀ : ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  convolvedGaussianDirectSum M c x₀ X w -
    (2 : ℂ) ^ (-(1 - w)) * convolvedGaussianDirectSum M c (2 * x₀) X w

/-- **Variable-scale pole-cleared pure-direct Gaussian Möbius bound and Stage-3 `RH` equivalence
(`1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`):**
for every `η > 0`, there exists `E > 0` such that:
1. for every `1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`, `y ≥ |Im w|`, and `1 ≤ M` with
   `(M : ℝ) ≤ y^{η / 2}`, `poleClearedConvolvedGaussianDirectSum M moebiusReal (y^{1 + η}) (max M ⌈y^{1 + 2η}⌉₊) w`
   approximates `(1 - 2^{-(1 - w)}) Q_{M,μ}(w) ζ(w)` within `E y⁻¹`; and
2. `RiemannHypothesis` holds iff at every `w` in `1 / 2 < Re w ≤ 69993 / 80000`, `184 < |Im w|`,
   there exist `y ≥ |Im w|` and `1 ≤ M ≤ y^{η / 2}` strictly beating `E y⁻¹`. -/
theorem rh_iff_poleCleared_pureDirect_moebius_sub_69993_above_184
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ, 0 < E ∧
      (∀ (w : ℂ) (y : ℝ) (M : ℕ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
        1 ≤ M → (M : ℝ) ≤ y ^ (η / 2) →
        ‖(1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly M moebiusReal w * riemannZeta w -
            poleClearedConvolvedGaussianDirectSum M moebiusReal (y ^ (1 + η))
              (max M (Nat.ceil (y ^ (1 + 2 * η)))) w‖ ≤
          E * y ^ (-1 : ℝ)) ∧
      (RiemannHypothesis ↔
        ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
          ∃ (y : ℝ) (M : ℕ), |w.im| ≤ y ∧ 1 ≤ M ∧ (M : ℝ) ≤ y ^ (η / 2) ∧
            E * y ^ (-1 : ℝ) <
              ‖poleClearedConvolvedGaussianDirectSum M moebiusReal (y ^ (1 + η))
                (max M (Nat.ceil (y ^ (1 + 2 * η)))) w‖) := by
  set A : ℕ := max 2 (Nat.ceil ((3 + 3 * η) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : 3 + 3 * η ≤ (A : ℝ) * η := by
    have hc : (3 + 3 * η) / η ≤ (Nat.ceil ((3 + 3 * η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((3 + 3 * η) / η) : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right 2 _
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((2 + η) / η))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : 2 + η ≤ (r : ℝ) * η := by
    have hc : (2 + η) / η ≤ (Nat.ceil ((2 + η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((2 + η) / η) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 _
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  set S_p2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hSp2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ => by positivity
  set E₀ : ℝ := (2 : ℝ) ^ (2 * A + 1) * C_dir + (2 : ℝ) ^ (2 * r) * K_dual * S_p2
  set E : ℝ := 2 * E₀ + 1
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  -- Single-scale non-pole error bound at `κ * y^{1 + η}` (`κ ∈ {1, 2}`):
  have hsingle : ∀ (w : ℂ) (y κ : ℝ) (M : ℕ),
      1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
      1 ≤ κ → κ ≤ 2 → 1 ≤ M → (M : ℝ) ≤ y ^ (η / 2) →
      let x : ℝ := κ * y ^ (1 + η)
      let X : ℕ := max M (Nat.ceil (y ^ (1 + 2 * η)))
      ‖dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianDirectSum M moebiusReal x X w +
          (∑ d ∈ Finset.Icc 1 M, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
            smoothAFEZetaShiftedPoleResidue w x‖ ≤
        E₀ * y ^ (-1 : ℝ) := by
    intro w y κ M hlo hhi him hy hκ1 hκ2 hM1 hMy
    dsimp only
    have hy1 : 1 ≤ y := by linarith
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    set x : ℝ := κ * y ^ (1 + η)
    have hx_pos : 0 < x := mul_pos (lt_of_lt_of_le zero_lt_one hκ1) (Real.rpow_pos_of_pos hy_pos _)
    set X : ℕ := max M (Nat.ceil (y ^ (1 + 2 * η)))
    have hMX : M ≤ X := le_max_left _ _
    have hX_ge : y ^ (1 + 2 * η) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right M _)
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hcz : convolvedGaussianDirectSum M moebiusReal x X w =
        convolvedGaussianAFECarrier M moebiusReal x X (fun _ => 0) w := by
      unfold convolvedGaussianAFECarrier; simp
    have hdec := convolvedGaussianAFECarrier_error_decomp M moebiusReal hx_pos X (fun _ => 0) hw0 hw1
    have hrew_err : dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianDirectSum M moebiusReal x X w +
          (∑ d ∈ Finset.Icc 1 M, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
            smoothAFEZetaShiftedPoleResidue w x =
        (∑ d ∈ Finset.Icc 1 M,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ,
                (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                  smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x / (d : ℝ))))) -
        (∑ d ∈ Finset.Icc 1 M,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)) := by
      rw [hcz]; linear_combination hdec
    rw [hrew_err]
    have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hb_dir :
        ‖∑ d ∈ Finset.Icc 1 M,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ,
                (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                  smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x / (d : ℝ))))‖ ≤
          ((2 : ℝ) ^ (2 * A + 1) * C_dir) * y ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ d ∈ Finset.Icc 1 M,
          ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ,
                (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                  smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x / (d : ℝ))))‖ ≤
            (2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 - η / 2) := by
        intro d hd
        obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
        have hdX : d ≤ X := hdM.trans hMX
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hxd_pos : 0 < x / (d : ℝ) := div_pos hx_pos hd_pos
        have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
        have hwA : 1 < w.re + (A : ℝ) := by
          have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2; linarith
        have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
        have hsh_d : Summable (fun j : ℕ =>
            ‖(((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x / (d : ℝ))))‖) :=
          (summable_nat_add_iff
            (f := fun n : ℕ =>
              ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x / (d : ℝ))))‖) (X / d)).mpr
            hsum_d.norm
        have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
          have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2; linarith
        have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
          ((hC_dir w (x / (d : ℝ)) hxd_pos hwA (X / d) hq1).trans
            (mul_le_mul_of_nonneg_left
              (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
        have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
        have hq_ge : (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
          have hlt : X < 2 * d * (X / d) := by
            have := Nat.div_add_mod X d; have := Nat.mod_lt X hd1
            have := Nat.le_mul_of_pos_right d hq1; omega
          exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hlt.le)
        have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
        have hq_pow : ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (div_pos (by exact_mod_cast (hd1.trans hdX)) (by positivity))
            hq_ge hexp_neg
        have hxA_le : x ^ (A : ℝ) ≤ (2 : ℝ) ^ A * (y ^ (1 + η)) ^ (A : ℝ) := by
          dsimp only [x]
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast (2 : ℝ) A]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) hκ2 (Nat.cast_nonneg A)) (by positivity)
        have halg_d : (d : ℝ) ^ (-w.re) *
            (C_dir * (x / (d : ℝ)) ^ (A : ℝ) *
              ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
            (2 : ℝ) ^ (2 * A + 1) * C_dir *
              ((y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
          have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (hd1.trans hdX)
          rw [Real.div_rpow hx_pos.le hd_pos.le,
            Real.div_rpow hXr_pos.le (by positivity : 0 ≤ 2 * (d : ℝ)),
            Real.mul_rpow zero_le_two hd_pos.le]
          have hd_comb : (d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ *
              ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ = (d : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_neg hd_pos.le (A : ℝ),
              ← Real.rpow_neg hd_pos.le (1 - (w.re + (A : ℝ))),
              ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
            congr 1; ring
          have hd_le1 : (d : ℝ) ^ (-1 : ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by norm_num)
          have h2_pow : ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
            rw [← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) (A + 1)]
            exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by push_cast; linarith)
          have hrew : (d : ℝ) ^ (-w.re) *
              (C_dir * (x ^ (A : ℝ) / (d : ℝ) ^ (A : ℝ)) *
                ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
                  ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) * (d : ℝ) ^ (1 - (w.re + (A : ℝ)))))) =
              ((d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ * ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹) *
                ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
                (x ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          rw [hrew, hd_comb]
          have h12 : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤
              (2 : ℝ) ^ (A + 1) := by
            simpa using mul_le_mul hd_le1 h2_pow (by positivity) zero_le_one
          calc (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
                  (x ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))
              ≤ (2 : ℝ) ^ (A + 1) * C_dir *
                  (((2 : ℝ) ^ A * (y ^ (1 + η)) ^ (A : ℝ)) *
                    (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right h12 hC_dir0)
                  (mul_le_mul_of_nonneg_right hxA_le (by positivity))
                  (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 * A + 1) * C_dir *
                  ((y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
                rw [show 2 * A + 1 = (A + 1) + A by omega, pow_add]; ring
        have hy_pow : (y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            y ^ (-1 - η / 2) := by
          have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
              (y ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
          calc (y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
              ≤ (y ^ (1 + η)) ^ (A : ℝ) * (y ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = y ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
                rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hy_pos.le,
                  ← Real.rpow_add hy_pos]
            _ ≤ y ^ (-1 - η / 2) := by
                refine Real.rpow_le_rpow_of_exponent_le hy1 ?_
                have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                    -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
                have hle_lin : (1 + 2 * η) * (1 - w.re) ≤ 1 + 2 * η :=
                  mul_le_of_le_one_right (by positivity) (by linarith)
                linarith
        rw [norm_mul]
        calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
            ≤ (d : ℝ) ^ (-w.re) *
                (C_dir * (x / (d : ℝ)) ^ (A : ℝ) *
                  ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
              mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
          _ ≤ (d : ℝ) ^ (-w.re) *
                (C_dir * (x / (d : ℝ)) ^ (A : ℝ) *
                  ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
          _ ≤ (2 : ℝ) ^ (2 * A + 1) * C_dir *
                ((y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := halg_d
          _ ≤ (2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 - η / 2) :=
              mul_le_mul_of_nonneg_left hy_pow (by positivity)
      calc (∑ d ∈ Finset.Icc 1 M, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, ((2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 - η / 2)) :=
            Finset.sum_le_sum hpt
        _ = (2 : ℝ) ^ (2 * A + 1) * C_dir * ((M : ℝ) * y ^ (-1 - η / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ ((2 : ℝ) ^ (2 * A + 1) * C_dir) * y ^ (-1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (M : ℝ) * y ^ (-1 - η / 2) ≤ y ^ (η / 2) * y ^ (-1 - η / 2) :=
                  mul_le_mul_of_nonneg_right hMy (by positivity)
              _ = y ^ (-1 : ℝ) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
    have hb_dual :
        ‖∑ d ∈ Finset.Icc 1 M,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
          ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ d ∈ Finset.Icc 1 M,
          ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
            ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 - η / 2) := by
        intro d hd
        obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hxd_pos : 0 < x / (d : ℝ) := div_pos hx_pos hd_pos
        have hd_le_η2 : (d : ℝ) ≤ y ^ (η / 2) :=
          (by exact_mod_cast hdM : (d : ℝ) ≤ (M : ℝ)).trans hMy
        have hxd_ge : y ^ (1 + η / 2) ≤ x / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          calc y ^ (1 + η / 2) * (d : ℝ)
              ≤ y ^ (1 + η / 2) * y ^ (η / 2) :=
                mul_le_mul_of_nonneg_left hd_le_η2 (by positivity)
            _ = 1 * y ^ (1 + η) := by rw [one_mul, ← Real.rpow_add hy_pos]; congr 1; ring
            _ ≤ x := mul_le_mul_of_nonneg_right hκ1 (by positivity)
        have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
          exact mul_le_one₀ (habs_mob d) (by positivity)
            (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
        have hcoeff_d := (hK_dual w (x / (d : ℝ)) hlo hhi hxd_pos).1
        have h1y_le : (1 + |w.im|) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)) := by
          have h2y : 1 + |w.im| ≤ 2 * y := by linarith
          calc (1 + |w.im|) ^ (2 * r) ≤ (2 * y) ^ (2 * r) :=
                pow_le_pow_left₀ (by positivity) h2y (2 * r)
            _ = (2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)) := by
                rw [mul_pow, ← Real.rpow_natCast y (2 * r)]; push_cast; rfl
        have hmaj_m : ∀ j : ℕ,
            ‖smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
              (K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) *
                ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun j => by
          simp only [Nat.add_zero]
          have h0 := hcoeff_d j
          have hle_p2 : ((j + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            push_cast
            have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos j) (by linarith)
          exact h0.trans (mul_le_mul_of_nonneg_left hle_p2 (by positivity))
        have hsum_du : Summable (fun j : ℕ =>
            ‖smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj_m (hsum_p2.mul_left _)
        have hts_du : ‖∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
            (K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) * S_p2 :=
          (norm_tsum_le_tsum_norm hsum_du).trans
            ((hsum_du.tsum_le_tsum hmaj_m (hsum_p2.mul_left _)).trans_eq tsum_mul_left)
        have hscale_low : (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ)) ≤
            y ^ (-1 - η / 2) := by
          have hexp_neg : -2 * (r : ℝ) ≤ 0 := by
            have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1; linarith
          calc (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))
              ≤ (y ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge hexp_neg) (by positivity)
            _ = y ^ (-(r : ℝ) * η) := by
                rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]; congr 1; ring
            _ ≤ y ^ (-1 - η / 2) :=
                Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
        rw [norm_mul]
        calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
            ≤ 1 * ((K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) * S_p2) :=
              mul_le_mul hcd_le hts_du (norm_nonneg _) zero_le_one
          _ ≤ (K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) *
                ((2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)))) * S_p2 := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1y_le (by positivity)) hSp2_nn
          _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
                ((x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))) := by ring
          _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 - η / 2) :=
              mul_le_mul_of_nonneg_left hscale_low (by positivity)
      calc (∑ d ∈ Finset.Icc 1 M, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, (((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 - η / 2)) :=
            Finset.sum_le_sum hpt
        _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * ((M : ℝ) * y ^ (-1 - η / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (M : ℝ) * y ^ (-1 - η / 2) ≤ y ^ (η / 2) * y ^ (-1 - η / 2) :=
                  mul_le_mul_of_nonneg_right hMy (by positivity)
              _ = y ^ (-1 : ℝ) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
    have htri := norm_sub_le
      (∑ d ∈ Finset.Icc 1 M,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x / (d : ℝ)))))
      (∑ d ∈ Finset.Icc 1 M,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0))
    dsimp only [E₀]
    linarith
  have hmain_bd : ∀ (w : ℂ) (y : ℝ) (M : ℕ),
      1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
      1 ≤ M → (M : ℝ) ≤ y ^ (η / 2) →
      ‖(1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly M moebiusReal w * riemannZeta w -
          poleClearedConvolvedGaussianDirectSum M moebiusReal (y ^ (1 + η))
            (max M (Nat.ceil (y ^ (1 + 2 * η)))) w‖ ≤
        E * y ^ (-1 : ℝ) := by
    intro w y M hlo hhi him hy hM1 hMy
    have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy
    set x₀ : ℝ := y ^ (1 + η)
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hy_pos _
    have hs1 := hsingle w y 1 M hlo hhi him hy le_rfl (by norm_num) hM1 hMy
    have hs2 := hsingle w y 2 M hlo hhi him hy (by norm_num) le_rfl hM1 hMy
    dsimp only at hs1 hs2
    rw [one_mul] at hs1
    have hpole2 : (2 : ℂ) ^ (-(1 - w)) * smoothAFEZetaShiftedPoleResidue w (2 * x₀) =
        smoothAFEZetaShiftedPoleResidue w x₀ := by
      simpa using smoothAFEZetaShiftedPoleResidue_mul_scale (d := 2) (by norm_num) hx₀_pos w
    set C_M : ℂ := ∑ d ∈ Finset.Icc 1 M, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)
    set X : ℕ := max M (Nat.ceil (y ^ (1 + 2 * η)))
    have halg :
        (1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly M moebiusReal w * riemannZeta w -
          poleClearedConvolvedGaussianDirectSum M moebiusReal x₀ X w =
        (dirichletSurgPoly M moebiusReal w * riemannZeta w -
            convolvedGaussianDirectSum M moebiusReal x₀ X w +
            C_M * smoothAFEZetaShiftedPoleResidue w x₀) -
        (2 : ℂ) ^ (-(1 - w)) *
          (dirichletSurgPoly M moebiusReal w * riemannZeta w -
              convolvedGaussianDirectSum M moebiusReal (2 * x₀) X w +
              C_M * smoothAFEZetaShiftedPoleResidue w (2 * x₀)) := by
      unfold poleClearedConvolvedGaussianDirectSum
      linear_combination -C_M * hpole2
    rw [halg]
    have h2_le1 : ‖(2 : ℂ) ^ (-(1 - w))‖ ≤ 1 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_two.le (by simp; linarith)
    have htri := norm_sub_le
      (dirichletSurgPoly M moebiusReal w * riemannZeta w -
        convolvedGaussianDirectSum M moebiusReal x₀ X w +
        C_M * smoothAFEZetaShiftedPoleResidue w x₀)
      ((2 : ℂ) ^ (-(1 - w)) *
        (dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianDirectSum M moebiusReal (2 * x₀) X w +
          C_M * smoothAFEZetaShiftedPoleResidue w (2 * x₀)))
    rw [norm_mul] at htri
    have hm2 : ‖(2 : ℂ) ^ (-(1 - w))‖ *
        ‖dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianDirectSum M moebiusReal (2 * x₀) X w +
          C_M * smoothAFEZetaShiftedPoleResidue w (2 * x₀)‖ ≤
        1 * (E₀ * y ^ (-1 : ℝ)) :=
      mul_le_mul h2_le1 hs2 (norm_nonneg _) zero_le_one
    have hy_nn : 0 ≤ y ^ (-1 : ℝ) := Real.rpow_nonneg hy_pos.le _
    dsimp only [E]
    linarith
  refine ⟨E, by dsimp only [E, E₀]; positivity, hmain_bd, ?_⟩
  constructor
  · intro hRH w hlo hhi him
    have hw1 : w.re < 1 := by linarith
    have hζw : riemannZeta w ≠ 0 :=
      (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        w hlo hw1
    have hpref_ne : (1 : ℂ) - (2 : ℂ) ^ (-(1 - w)) ≠ 0 := by
      intro h0
      have h2eq : (2 : ℂ) ^ (-(1 - w)) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h2eq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hlt1 : (2 : ℝ) ^ ((-(1 - w)).re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp; linarith)
      linarith
    have hQ1 : dirichletSurgPoly 1 moebiusReal w = 1 := by
      unfold dirichletSurgPoly moebiusReal
      simp
    set v₀ : ℝ := ‖(1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly 1 moebiusReal w * riemannZeta w‖
    have hv₀_pos : 0 < v₀ := by
      dsimp only [v₀]; rw [hQ1, mul_one]
      exact norm_pos_iff.mpr (mul_ne_zero hpref_ne hζw)
    set y : ℝ := max |w.im| (2 * E / v₀ + 1)
    have hy_im : |w.im| ≤ y := le_max_left _ _
    have hy1 : 1 ≤ y := by linarith
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have h1_yη : (1 : ℝ) ≤ y ^ (η / 2) := Real.one_le_rpow hy1 (by positivity)
    have hbd := hmain_bd w y 1 hlo.le (by linarith) him hy_im le_rfl (by simpa using h1_yη)
    have herr_lt : E * y ^ (-1 : ℝ) < v₀ / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hy_pos]
      have hbig : 2 * E / v₀ < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := (div_lt_iff₀ hv₀_pos).mp hbig
      linarith
    have htri := norm_sub_norm_le
      ((1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly 1 moebiusReal w * riemannZeta w)
      (poleClearedConvolvedGaussianDirectSum 1 moebiusReal (y ^ (1 + η))
        (max 1 (Nat.ceil (y ^ (1 + 2 * η)))) w)
    refine ⟨y, 1, hy_im, le_rfl, by simpa using h1_yη, ?_⟩
    dsimp only [v₀] at herr_lt
    linarith
  · intro hwit
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hw_lo hw_hi hzw
    by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
    · rcases hreg with hgt | him
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          hgt hzw
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hw_hi (by linarith) him).1 hzw
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨y, M, hy_im, hM1, hMy, hstrict⟩ := hwit w hw_lo hreg.1 hreg.2
      have hbd := hmain_bd w y M hw_lo.le (by linarith) hreg.2 hy_im hM1 hMy
      rw [hzw, mul_zero, zero_sub, norm_neg] at hbd
      linarith

#print axioms dirichletSurgWeight_moebius_eq_neg_sum_gt
#print axioms dirichletSurgWeight_moebius_eq_neg_moebius_of_gt_half
#print axioms sum_dirichletSurgWeight_moebius_eq_one_sub_quotient_sum
#print axioms weightedRadialCutoff_moebius_eq_one_sub_quotient_blocks
#print axioms convolvedGaussianDirectSum_moebius_eq_cutoff_sub_quotient_sum
#print axioms exists_overHorizon_pureDirect_moebius_hyperbola_on_right_strip
#print axioms moebius_powerSaving_pureDirect_zeroDual_gaussian_margin
#print axioms rh_iff_poleCleared_pureDirect_moebius_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius
