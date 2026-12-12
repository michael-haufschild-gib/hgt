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
    unfold weightedRadialCutoff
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

private lemma abs_moebiusReal_le_one' (d : ℕ) : |moebiusReal d| ≤ 1 := by
  unfold moebiusReal
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
      Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
    exact zero_le_one

private lemma div_two_mul_le_nat_div' {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
  have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
  have hlt : X < 2 * d * (X / d) := by
    have hdiv := Nat.div_add_mod X d
    have hmod : X % d < d := Nat.mod_lt X hd1
    have hd_le : d ≤ d * (X / d) := Nat.le_mul_of_pos_right d hq1
    rw [mul_assoc, two_mul]; linarith
  have hle_r : (X : ℝ) ≤ (2 * (d : ℝ)) * ((X / d : ℕ) : ℝ) := by exact_mod_cast hlt.le
  exact (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr (by linarith)

private lemma norm_sub_sub_le_of_bounds' {u v w : ℂ} {a b c d : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ c) (hd : 0 ≤ d) :
    ‖u - v - w‖ ≤ a + b + c + d := by
  have h1 := norm_sub_le (u - v) w
  have h2 := norm_sub_le u v
  linarith only [h1, h2, hu, hv, hw, hd]

private lemma norm_sub_le_of_bounds' {u v : ℂ} {a b : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖u - v‖ ≤ a + b :=
  (norm_sub_le u v).trans (add_le_add hu hv)

private lemma err_move_pole_algebra {qz cd u₁ u₂ p : ℂ}
    (h : qz - cd = u₁ - u₂ - p) :
    qz - cd + p = u₁ - u₂ := by
  linear_combination h

private lemma pole_cleared_diff_algebra {α qz d₁ d₂ c p₁ p₂ : ℂ}
    (hp : α * p₂ = p₁) :
    (1 - α) * qz - (d₁ - α * d₂) =
      (qz - d₁ + c * p₁) - α * (qz - d₂ + c * p₂) := by
  rw [← hp]
  ring

private lemma exists_overHorizon_scaled_direct_tail_term_le {A : ℕ} (hA2 : 2 ≤ A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (w : ℂ) (x₀ κ : ℝ) (X d : ℕ) (cd : ℝ),
        0 < w.re → w.re < 1 → 0 < x₀ → 1 ≤ κ → κ ≤ 2 → 1 ≤ d → d ≤ X → |cd| ≤ 1 →
        ‖(cd : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / ((κ * x₀) / (d : ℝ))))‖ ≤
          C₁ * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ, C₁ = (2 : ℝ) ^ (2 * A + 1) * C_dir + 1 := ⟨_, rfl⟩
  refine ⟨C₁, by rw [hC₁_def]; positivity,
    fun w x₀ κ X d cd hw0 hw1 hx₀ hκ1 hκ2 hd1 hdX hcd => ?_⟩
  have hx_pos : 0 < κ * x₀ := mul_pos (lt_of_lt_of_le zero_lt_one hκ1) hx₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hxd_pos : 0 < (κ * x₀) / (d : ℝ) := div_pos hx_pos hd_pos
  have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
  have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
  have hwA : 1 < w.re + (A : ℝ) := by linarith
  have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by linarith
  have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
  have hsh_d : Summable (fun j : ℕ =>
      ‖(((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
        smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / ((κ * x₀) / (d : ℝ))))‖) :=
    (summable_nat_add_iff
      (f := fun n : ℕ =>
        ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
          smoothAFECutoff (((n + 1 : ℕ) : ℝ) / ((κ * x₀) / (d : ℝ))))‖) (X / d)).mpr hsum_d.norm
  have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
    ((hC_dir w ((κ * x₀) / (d : ℝ)) hxd_pos hwA (X / d) hq1).trans
      (mul_le_mul_of_nonneg_left
        (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1)
        (mul_nonneg hC_dir0 (Real.rpow_nonneg hxd_pos.le _))))
  have hcd_le : ‖(cd : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) hcd
  have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (hd1.trans hdX)
  have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
  have hq_pow : ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
      ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hXr_pos (by positivity))
      (div_two_mul_le_nat_div' hd1 hdX) hexp_neg
  have hxA_le : (κ * x₀) ^ (A : ℝ) ≤ (2 : ℝ) ^ A * x₀ ^ (A : ℝ) := by
    rw [Real.mul_rpow (zero_le_one.trans hκ1) hx₀.le, ← Real.rpow_natCast (2 : ℝ) A]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zero_le_one.trans hκ1) hκ2 (Nat.cast_nonneg A)) (by positivity)
  have halg_d : (d : ℝ) ^ (-w.re) *
      (C_dir * ((κ * x₀) / (d : ℝ)) ^ (A : ℝ) *
        ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
      C₁ * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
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
        (C_dir * ((κ * x₀) ^ (A : ℝ) / (d : ℝ) ^ (A : ℝ)) *
          ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
            ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) * (d : ℝ) ^ (1 - (w.re + (A : ℝ)))))) =
        ((d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ * ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹) *
          ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
          ((κ * x₀) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew, hd_comb]
    have h12 : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
      simpa only [one_mul] using mul_le_mul hd_le1 h2_pow (by positivity) zero_le_one
    calc (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
            ((κ * x₀) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))
        ≤ (2 : ℝ) ^ (A + 1) * C_dir *
            (((2 : ℝ) ^ A * x₀ ^ (A : ℝ)) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h12 hC_dir0)
            (mul_le_mul_of_nonneg_right hxA_le (by positivity)) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (2 * A + 1) * C_dir) *
            (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
          rw [show 2 * A + 1 = (A + 1) + A by omega, pow_add]; ring
      _ ≤ C₁ * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC₁_def]; linarith only []
  rw [norm_mul]
  exact (mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)).trans halg_d)

private lemma exists_overHorizon_full_dual_term_le {r : ℕ} (hr1 : 1 ≤ r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (w : ℂ) (y x : ℝ) (d : ℕ) (cd : ℝ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 1 ≤ |w.im| → |w.im| ≤ y →
        0 < x → 1 ≤ d → |cd| ≤ 1 →
        ‖(cd : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
          C₂ * ((x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))) := by
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 1).mpr h
  obtain ⟨S_p2, hSp2_def⟩ : ∃ S_p2 : ℝ,
      S_p2 = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  have hSp2_nn : 0 ≤ S_p2 := by rw [hSp2_def]; exact tsum_nonneg fun _ => by positivity
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ, C₂ = (2 : ℝ) ^ (2 * r) * K_dual * S_p2 + 1 := ⟨_, rfl⟩
  refine ⟨C₂, by rw [hC₂_def]; positivity,
    fun w y x d cd hlo hhi him1 hy hx hd1 hcd => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hxd_pos : 0 < x / (d : ℝ) := div_pos hx hd_pos
  have hy_pos : 0 < y := by linarith
  have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
  have hcd_le : ‖(cd : ℂ) * (d : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
    exact mul_le_one₀ hcd (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
  have hcoeff_d := (hK_dual w (x / (d : ℝ)) hlo hhi hxd_pos).1
  have h1y_le : (1 + |w.im|) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)) := by
    calc (1 + |w.im|) ^ (2 * r) ≤ (2 * y) ^ (2 * r) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
      _ = (2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast y (2 * r)]; push_cast; rfl
  have hmaj_m : ∀ j : ℕ,
      ‖smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
        (K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) *
          ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun j => by
    simp only [Nat.add_zero]
    have h0 := hcoeff_d j
    have hle_p2 : ((j + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
    exact h0.trans (mul_le_mul_of_nonneg_left hle_p2 (by positivity))
  have hsum_du : Summable (fun j : ℕ =>
      ‖smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj_m (hsum_p2.mul_left _)
  have hts_du : ‖∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
      (K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) * S_p2 := by
    rw [hSp2_def]
    exact (norm_tsum_le_tsum_norm hsum_du).trans
      ((hsum_du.tsum_le_tsum hmaj_m (hsum_p2.mul_left _)).trans_eq tsum_mul_left)
  rw [norm_mul]
  calc ‖(cd : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
      ≤ 1 * ((K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) * S_p2) :=
        mul_le_mul hcd_le hts_du (norm_nonneg _) zero_le_one
    _ ≤ (K_dual * (x / (d : ℝ)) ^ (-2 * (r : ℝ)) *
          ((2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)))) * S_p2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1y_le (by positivity)) hSp2_nn
    _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
          ((x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))) := by ring
    _ ≤ C₂ * ((x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hC₂_def]; linarith only []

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
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : ℝ, B₀ = max 1 B := ⟨_, rfl⟩
  have hB_le : B ≤ B₀ := by rw [hB₀_def]; exact le_max_right 1 B
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = max 2 (Nat.ceil ((B₀ + 2 + 3 * η) / η)) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by rw [hA_def]; exact le_max_left _ _
  have hA_η : B₀ + 2 + 3 * η ≤ (A : ℝ) * η :=
    (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans
      (by rw [hA_def]; exact Nat.cast_le.mpr (le_max_right 2 _)))
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = max 1 (Nat.ceil ((B₀ + 1 + η) / η)) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hr_η : B₀ + 1 + η ≤ (r : ℝ) * η :=
    (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans
      (by rw [hr_def]; exact Nat.cast_le.mpr (le_max_right 1 _)))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_overHorizon_scaled_direct_tail_term_le hA2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_overHorizon_full_dual_term_le hr1
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ :=
    exists_rpow_mul_exp_neg_quarter_sq_le (B₀ + 2 + 2 * η)
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = C₁ + C₂ + Real.exp 1 * K_exp + 1 := ⟨_, rfl⟩
  refine ⟨E, by rw [hE_def]; positivity, fun w M c hlo hhi him hM1 hM_im hc => ?_⟩
  dsimp only
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = |w.im| := ⟨_, rfl⟩
  rw [← hτ_def] at hM_im ⊢
  have hτ1 : 1 ≤ τ := by rw [hτ_def]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = τ ^ (1 + η) := ⟨_, rfl⟩
  rw [← hx₀_def]
  have hx₀_pos : 0 < x₀ := by rw [hx₀_def]; exact Real.rpow_pos_of_pos hτ_pos _
  have hx₀_ge1 : 1 ≤ x₀ := by rw [hx₀_def]; exact Real.one_le_rpow hτ1 (by linarith)
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = max M (Nat.ceil (τ ^ (1 + 2 * η))) := ⟨_, rfl⟩
  rw [← hX_def]
  have hMX : M ≤ X := by rw [hX_def]; exact le_max_left _ _
  have hX_ge : τ ^ (1 + 2 * η) ≤ (X : ℝ) := by
    rw [hX_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right M _))
  have hcarrier_zero : convolvedGaussianAFECarrier M c x₀ X (fun _ => 0) w =
      convolvedGaussianDirectSum M c x₀ X w := by unfold convolvedGaussianAFECarrier; simp
  rw [← hcarrier_zero]
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  rw [convolvedGaussianAFECarrier_error_decomp M c hx₀_pos X (fun _ => 0) hw0 hw1]
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hbd_dir : ‖∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ,
          (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤ C₁ * τ ^ (-B) := by
    have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B - η / 2) := by
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
          ≤ (τ ^ (1 + η)) ^ (A : ℝ) * (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) := by
            rw [hx₀_def]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg) (by positivity)
        _ = τ ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
            rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
        _ ≤ τ ^ (-B - η / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
            have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
            have hle_lin : (1 + 2 * η) * (1 - w.re) ≤ 1 + 2 * η :=
              mul_le_of_le_one_right (by positivity) (by linarith)
            linarith
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (C₁ * τ ^ (-B - η / 2)) :=
          Finset.sum_le_sum fun d hd => by
            obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
            have h0 := hC₁ w x₀ 1 X d (c d) hw0 hw1 hx₀_pos le_rfl (by norm_num) hd1 (hdM.trans hMX) (hc d)
            rw [one_mul] at h0
            exact h0.trans (mul_le_mul_of_nonneg_left hX_pow hC₁_pos.le)
      _ = C₁ * ((M : ℝ) * τ ^ (-B - η / 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ C₁ * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
          calc (M : ℝ) * τ ^ (-B - η / 2) ≤ τ ^ (η / 2) * τ ^ (-B - η / 2) :=
                mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hbd_dual : ‖∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + 0)‖ ≤
      C₂ * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (C₂ * τ ^ (-B - η / 2)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have h0 := hC₂ w τ x₀ d (c d) hlo hhi (by rw [← hτ_def]; exact hτ1)
            (by rw [hτ_def]) hx₀_pos hd1 (hc d)
          refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC₂_pos.le)
          have hxd_ge : τ ^ (1 + η / 2) ≤ x₀ / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            calc τ ^ (1 + η / 2) * (d : ℝ) ≤ τ ^ (1 + η / 2) * τ ^ (η / 2) :=
                  mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hdM).trans hM_im) (by positivity)
              _ = x₀ := by rw [hx₀_def, ← Real.rpow_add hτ_pos]; congr 1; ring
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
          calc (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))
              ≤ (τ ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge (by linarith)) (by positivity)
            _ = τ ^ (-(r : ℝ) * η) := by
                rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]; congr 1; ring
            _ ≤ τ ^ (-B - η / 2) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
      _ = C₂ * ((M : ℝ) * τ ^ (-B - η / 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ C₂ * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
          calc (M : ℝ) * τ ^ (-B - η / 2) ≤ τ ^ (η / 2) * τ ^ (-B - η / 2) :=
                mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hbd_pole : ‖(∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) *
      smoothAFEZetaShiftedPoleResidue w x₀‖ ≤ (Real.exp 1 * K_exp) * τ ^ (-B) := by
    rw [norm_mul]
    have hsum_c : ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ ≤ (M : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * ((d : ℂ)⁻¹)‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
            exact mul_le_one₀ (hc d) (by positivity) (inv_le_one_of_one_le₀ hd1)
        _ = (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hw1 him hx₀_ge1
    rw [← hτ_def] at hpole
    have hexp_dom : τ ^ (B₀ + 2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
    have hexp_le : Real.exp (1 - τ ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      have hτ2 : 0 ≤ τ ^ (2 : ℕ) := pow_nonneg hτ_pos.le 2
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hMx_le : (M : ℝ) * x₀ ≤ τ ^ (2 + 2 * η) := by
      calc (M : ℝ) * x₀ ≤ τ ^ (η / 2) * τ ^ (1 + η) := by
            rw [hx₀_def]; exact mul_le_mul hM_im le_rfl (by positivity) (by positivity)
        _ = τ ^ (1 + 3 * η / 2) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
        _ ≤ τ ^ (2 + 2 * η) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    calc ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ * ‖smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ ((M : ℝ) * x₀) * Real.exp (1 - τ ^ (2 : ℕ)) := by
          rw [mul_assoc]; exact mul_le_mul hsum_c hpole (norm_nonneg _) (Nat.cast_nonneg M)
      _ ≤ τ ^ (2 + 2 * η) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4)) :=
          mul_le_mul hMx_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = Real.exp 1 * (τ ^ (B₀ + 2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by
          have h1 : τ ^ (B₀ + 2 + 2 * η) * τ ^ (-B₀) = τ ^ (2 + 2 * η) := by
            rw [← Real.rpow_add hτ_pos]; congr 1; ring
          calc τ ^ (2 + 2 * η) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))
              = Real.exp 1 * ((τ ^ (B₀ + 2 + 2 * η) * τ ^ (-B₀)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by
                rw [h1]; ring
            _ = Real.exp 1 * (τ ^ (B₀ + 2 + 2 * η) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by ring
      _ ≤ (Real.exp 1 * K_exp) * τ ^ (-B₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_dom (Real.exp_nonneg 1))
            (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ (Real.exp 1 * K_exp) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity)
  rw [hE_def, add_mul, add_mul, add_mul, one_mul]
  exact norm_sub_sub_le_of_bounds' hbd_dir hbd_dual hbd_pole (Real.rpow_nonneg hτ_pos.le _)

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
    linarith only [hp5, he100, h21, hU_exp]
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ U ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hU_big]) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast h1)
  have hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (by linarith only [hU_big]) _)
  have hpt : ∀ t ∈ Icc T₁ T₂,
      E_pd * t ^ (-1 : ℝ) ≤ 1 / 10 ∧
      ‖dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) *
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) -
        convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ))
          (max M (Nat.ceil (t ^ (3 : ℝ))))
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        E_pd * t ^ (-1 : ℝ) := by
    intro t ht
    obtain ⟨w, hw_def⟩ : ∃ w : ℂ, w = (σ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
    rw [← hw_def]
    have ht_lo : U / 4 < t := lt_of_lt_of_le hT₁ ht.1
    have ht_pos : 0 < t := by linarith only [hU_big, ht_lo]
    have hU_pos : 0 < U := by linarith only [hU_big]
    have hw_re : w.re = σ := by
      rw [hw_def]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hw_im : |w.im| = t := by
      have him : w.im = t := by
        rw [hw_def]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im]
        ring
      rw [him, abs_of_pos ht_pos]
    have hM_sqrt_t : (M : ℝ) ≤ t ^ ((1 : ℝ) / 2) := by
      have hU_quarter : (2 : ℝ) ≤ U ^ (1 / 4 : ℝ) := by
        calc (2 : ℝ) ≤ (10000 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num,
                ← Real.rpow_natCast 10 4, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ U ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hU_big (by norm_num)
      have hprod : U ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) = U ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hU_pos]; norm_num
      have hU4_half : (U / 4) ^ ((1 : ℝ) / 2) = U ^ (1 / 2 : ℝ) / 2 := by
        rw [Real.div_rpow hU_pos.le (by norm_num)]
        have : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
            ← Real.rpow_mul zero_le_two]; norm_num
        rw [this]
      calc (M : ℝ) ≤ U ^ (1 / 4 : ℝ) := hM_le
        _ ≤ U ^ (1 / 2 : ℝ) / 2 := by
            have h2mul : 2 * U ^ (1 / 4 : ℝ) ≤ U ^ (1 / 2 : ℝ) := by
              calc 2 * U ^ (1 / 4 : ℝ) ≤ U ^ (1 / 4 : ℝ) * U ^ (1 / 4 : ℝ) :=
                    mul_le_mul_of_nonneg_right hU_quarter (by positivity)
                _ = U ^ (1 / 2 : ℝ) := hprod
            linarith only [h2mul]
        _ = (U / 4) ^ ((1 : ℝ) / 2) := hU4_half.symm
        _ ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by linarith only [hU_pos]) ht_lo.le (by norm_num)
    have hthr_le : E_pd * t ^ (-1 : ℝ) ≤ 1 / 10 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ ht_pos (by norm_num)]
      linarith only [hU_E, ht_lo]
    have hbd := hpd w M moebiusReal (by rw [hw_re]; linarith only [hσ])
      (by rw [hw_re]; linarith only [hσ_hi]) (by rw [hw_im]; linarith only [hU_big, ht_lo]) hM1
      (by rw [hw_im]; exact hM_sqrt_t) abs_moebiusReal_le_one'
    dsimp only at hbd
    rw [hw_im, show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 * 1 = 3 by norm_num] at hbd
    exact ⟨hthr_le, hbd⟩
  refine ⟨hmeas, hvol, fun t ht => ?_, fun t ht => ?_⟩
  · dsimp only
    obtain ⟨hthr_le, hbd⟩ := hpt t ht
    refine ⟨hthr_le, fun hζ => ?_⟩
    simpa only [hζ, mul_zero, zero_sub, norm_neg] using hbd
  · obtain ⟨hthr_le, hbd⟩ := hpt t ht.1
    have hnot_bad : ¬ ((1 / 2 : ℝ) <
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
          dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖) := fun hgt =>
      ht.2 ⟨ht.1, hgt⟩
    dsimp only
    obtain ⟨qz, hqz_def⟩ : ∃ qz : ℂ,
        qz = dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) *
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨car, hcar_def⟩ : ∃ car : ℂ,
        car = convolvedGaussianDirectSum M moebiusReal (t ^ (2 : ℝ))
          (max M (Nat.ceil (t ^ (3 : ℝ))))
          ((σ : ℂ) + (t : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← hqz_def, ← hcar_def] at hbd
    rw [← hcar_def]
    have hmol_close : ‖qz - 1‖ ≤ 1 / 2 := by
      rw [hqz_def, mul_comm]; exact not_lt.mp hnot_bad
    have hmol_ge : (1 / 2 : ℝ) ≤ ‖qz‖ := by
      have h := norm_sub_norm_le (1 : ℂ) qz
      rw [norm_sub_rev, norm_one] at h; linarith only [h, hmol_close]
    have hcarrier_ge : (2 / 5 : ℝ) ≤ ‖car‖ := by
      have h := norm_sub_norm_le qz car
      linarith only [h, hmol_ge, hbd, hthr_le]
    exact ⟨hcarrier_ge, by linarith only [hthr_le, hcarrier_ge]⟩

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
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = max 2 (Nat.ceil ((3 + 3 * η) / η)) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by rw [hA_def]; exact le_max_left _ _
  have hA_η : 3 + 3 * η ≤ (A : ℝ) * η :=
    (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans
      (by rw [hA_def]; exact Nat.cast_le.mpr (le_max_right 2 _)))
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = max 1 (Nat.ceil ((2 + η) / η)) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hr_η : 2 + η ≤ (r : ℝ) * η :=
    (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans
      (by rw [hr_def]; exact Nat.cast_le.mpr (le_max_right 1 _)))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_overHorizon_scaled_direct_tail_term_le hA2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_overHorizon_full_dual_term_le hr1
  obtain ⟨E₀, hE₀_def⟩ : ∃ E₀ : ℝ, E₀ = C₁ + C₂ := ⟨_, rfl⟩
  have hE₀_pos : 0 < E₀ := by rw [hE₀_def]; positivity
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = 2 * E₀ + 1 := ⟨_, rfl⟩
  have hE_pos : 0 < E := by rw [hE_def]; positivity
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
    obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = y ^ (1 + η) := ⟨_, rfl⟩
    have hx₀_pos : 0 < x₀ := by rw [hx₀_def]; exact Real.rpow_pos_of_pos hy_pos _
    obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = κ * x₀ := ⟨_, rfl⟩
    have hx_pos : 0 < x := by rw [hx_def]; exact mul_pos (lt_of_lt_of_le zero_lt_one hκ1) hx₀_pos
    obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = max M (Nat.ceil (y ^ (1 + 2 * η))) := ⟨_, rfl⟩
    rw [← hx₀_def, ← hx_def, ← hX_def]
    have hMX : M ≤ X := by rw [hX_def]; exact le_max_left _ _
    have hX_ge : y ^ (1 + 2 * η) ≤ (X : ℝ) := by
      rw [hX_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right M _))
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hcz : convolvedGaussianAFECarrier M moebiusReal x X (fun _ => 0) w =
        convolvedGaussianDirectSum M moebiusReal x X w := by
      unfold convolvedGaussianAFECarrier; simp
    have hdec := convolvedGaussianAFECarrier_error_decomp M moebiusReal hx_pos X (fun _ => 0) hw0 hw1
    rw [hcz] at hdec
    rw [err_move_pole_algebra hdec]
    have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hb_dir : ‖∑ d ∈ Finset.Icc 1 M,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x / (d : ℝ))))‖ ≤
        C₁ * y ^ (-1 : ℝ) := by
      have hy_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ y ^ (-1 - η / 2) := by
        have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by
          have : (2 : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA2; linarith
        calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
            ≤ (y ^ (1 + η)) ^ (A : ℝ) * (y ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) := by
              rw [hx₀_def]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg) (by positivity)
          _ = y ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
              rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
          _ ≤ y ^ (-1 - η / 2) := by
              refine Real.rpow_le_rpow_of_exponent_le hy1 ?_
              have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                  -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
              have hle_lin : (1 + 2 * η) * (1 - w.re) ≤ 1 + 2 * η :=
                mul_le_of_le_one_right (by positivity) (by linarith)
              linarith
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 M, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, (C₁ * y ^ (-1 - η / 2)) :=
            Finset.sum_le_sum fun d hd => by
              obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
              have h0 := hC₁ w x₀ κ X d (moebiusReal d) hw0 hw1 hx₀_pos hκ1 hκ2 hd1 (hdM.trans hMX)
                (abs_moebiusReal_le_one' d)
              rw [← hx_def] at h0
              exact h0.trans (mul_le_mul_of_nonneg_left hy_pow hC₁_pos.le)
        _ = C₁ * ((M : ℝ) * y ^ (-1 - η / 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ C₁ * y ^ (-1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
            calc (M : ℝ) * y ^ (-1 - η / 2) ≤ y ^ (η / 2) * y ^ (-1 - η / 2) :=
                  mul_le_mul_of_nonneg_right hMy (by positivity)
              _ = y ^ (-1 : ℝ) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
    have hb_dual : ‖∑ d ∈ Finset.Icc 1 M,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / (d : ℝ)) (j + 0)‖ ≤
        C₂ * y ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 M, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, (C₂ * y ^ (-1 - η / 2)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
            have h0 := hC₂ w y x d (moebiusReal d) hlo hhi (by linarith) hy hx_pos hd1
              (abs_moebiusReal_le_one' d)
            refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC₂_pos.le)
            have hxd_ge : y ^ (1 + η / 2) ≤ x / (d : ℝ) := by
              rw [le_div_iff₀ hd_pos]
              calc y ^ (1 + η / 2) * (d : ℝ) ≤ y ^ (1 + η / 2) * y ^ (η / 2) :=
                    mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hdM).trans hMy) (by positivity)
                _ = 1 * x₀ := by rw [one_mul, hx₀_def, ← Real.rpow_add hy_pos]; congr 1; ring
                _ ≤ x := by rw [hx_def]; exact mul_le_mul_of_nonneg_right hκ1 hx₀_pos.le
            have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
            calc (x / (d : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))
                ≤ (y ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge (by linarith)) (by positivity)
              _ = y ^ (-(r : ℝ) * η) := by
                  rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]; congr 1; ring
              _ ≤ y ^ (-1 - η / 2) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
        _ = C₂ * ((M : ℝ) * y ^ (-1 - η / 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ C₂ * y ^ (-1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
            calc (M : ℝ) * y ^ (-1 - η / 2) ≤ y ^ (η / 2) * y ^ (-1 - η / 2) :=
                  mul_le_mul_of_nonneg_right hMy (by positivity)
              _ = y ^ (-1 : ℝ) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
    rw [hE₀_def, add_mul]
    exact norm_sub_le_of_bounds' hb_dir hb_dual
  have hmain_bd : ∀ (w : ℂ) (y : ℝ) (M : ℕ),
      1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
      1 ≤ M → (M : ℝ) ≤ y ^ (η / 2) →
      ‖(1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly M moebiusReal w * riemannZeta w -
          poleClearedConvolvedGaussianDirectSum M moebiusReal (y ^ (1 + η))
            (max M (Nat.ceil (y ^ (1 + 2 * η)))) w‖ ≤
        E * y ^ (-1 : ℝ) := by
    intro w y M hlo hhi him hy hM1 hMy
    have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy
    obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = y ^ (1 + η) := ⟨_, rfl⟩
    have hx₀_pos : 0 < x₀ := by rw [hx₀_def]; exact Real.rpow_pos_of_pos hy_pos _
    have hs1 := hsingle w y 1 M hlo hhi him hy le_rfl (by norm_num) hM1 hMy
    have hs2 := hsingle w y 2 M hlo hhi him hy (by norm_num) le_rfl hM1 hMy
    dsimp only at hs1 hs2
    rw [one_mul] at hs1
    obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = max M (Nat.ceil (y ^ (1 + 2 * η))) := ⟨_, rfl⟩
    rw [← hx₀_def, ← hX_def] at hs1 hs2 ⊢
    have hpole2 : (2 : ℂ) ^ (-(1 - w)) * smoothAFEZetaShiftedPoleResidue w (2 * x₀) =
        smoothAFEZetaShiftedPoleResidue w x₀ := by
      simpa using smoothAFEZetaShiftedPoleResidue_mul_scale (d := 2) (by norm_num) hx₀_pos w
    obtain ⟨C_M, hCM_def⟩ : ∃ C_M : ℂ,
        C_M = ∑ d ∈ Finset.Icc 1 M, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹) := ⟨_, rfl⟩
    rw [← hCM_def] at hs1 hs2
    rw [mul_assoc (1 - (2 : ℂ) ^ (-(1 - w))), poleClearedConvolvedGaussianDirectSum,
      pole_cleared_diff_algebra (c := C_M) hpole2]
    have h2_le1 : ‖(2 : ℂ) ^ (-(1 - w))‖ ≤ 1 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_two.le (by simp; linarith)
    have hm2 : ‖(2 : ℂ) ^ (-(1 - w)) *
        (dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianDirectSum M moebiusReal (2 * x₀) X w +
          C_M * smoothAFEZetaShiftedPoleResidue w (2 * x₀))‖ ≤ E₀ * y ^ (-1 : ℝ) := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul h2_le1 hs2 (norm_nonneg _) zero_le_one
    have hsum12 := norm_sub_le_of_bounds' hs1 hm2
    have hy_nn : 0 ≤ y ^ (-1 : ℝ) := Real.rpow_nonneg hy_pos.le _
    refine hsum12.trans ?_
    rw [hE_def]; linarith only [hy_nn]
  refine ⟨E, hE_pos, hmain_bd, ?_⟩
  constructor
  · intro hRH w hlo hhi him
    have hw1 : w.re < 1 := by linarith
    have hζw : riemannZeta w ≠ 0 :=
      (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        w hlo hw1
    have hpref_ne : (1 : ℂ) - (2 : ℂ) ^ (-(1 - w)) ≠ 0 := by
      intro h0
      have hn := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hlt1 : (2 : ℝ) ^ ((-(1 - w)).re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp; linarith)
      linarith
    have hQ1 : dirichletSurgPoly 1 moebiusReal w = 1 := by
      unfold dirichletSurgPoly moebiusReal; simp
    obtain ⟨v₀, hv₀_def⟩ : ∃ v₀ : ℝ,
        v₀ = ‖(1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly 1 moebiusReal w * riemannZeta w‖ :=
      ⟨_, rfl⟩
    have hv₀_pos : 0 < v₀ := by
      rw [hv₀_def, hQ1, mul_one]; exact norm_pos_iff.mpr (mul_ne_zero hpref_ne hζw)
    obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = max |w.im| (2 * E / v₀ + 1) := ⟨_, rfl⟩
    have hy_im : |w.im| ≤ y := by rw [hy_def]; exact le_max_left _ _
    have hy1 : 1 ≤ y := by linarith
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have h1_yη : (1 : ℝ) ≤ y ^ (η / 2) := Real.one_le_rpow hy1 (by positivity)
    have hbd := hmain_bd w y 1 hlo.le (by linarith) him hy_im le_rfl (by simpa using h1_yη)
    have herr_lt : E * y ^ (-1 : ℝ) < v₀ / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hy_pos]
      have hbig : 2 * E / v₀ < y :=
        lt_of_lt_of_le (lt_add_one (2 * E / v₀)) (by rw [hy_def]; exact le_max_right _ _)
      have := (div_lt_iff₀ hv₀_pos).mp hbig
      linarith
    have htri := norm_sub_norm_le
      ((1 - (2 : ℂ) ^ (-(1 - w))) * dirichletSurgPoly 1 moebiusReal w * riemannZeta w)
      (poleClearedConvolvedGaussianDirectSum 1 moebiusReal (y ^ (1 + η))
        (max 1 (Nat.ceil (y ^ (1 + 2 * η)))) w)
    rw [← hv₀_def] at htri
    refine ⟨y, 1, hy_im, le_rfl, by simpa using h1_yη, ?_⟩
    linarith only [htri, hbd, herr_lt]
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
      linarith only [hbd, hstrict]

#print axioms dirichletSurgWeight_moebius_eq_neg_sum_gt
#print axioms dirichletSurgWeight_moebius_eq_neg_moebius_of_gt_half
#print axioms sum_dirichletSurgWeight_moebius_eq_one_sub_quotient_sum
#print axioms weightedRadialCutoff_moebius_eq_one_sub_quotient_blocks
#print axioms convolvedGaussianDirectSum_moebius_eq_cutoff_sub_quotient_sum
#print axioms exists_overHorizon_pureDirect_moebius_hyperbola_on_right_strip
#print axioms moebius_powerSaving_pureDirect_zeroDual_gaussian_margin
#print axioms rh_iff_poleCleared_pureDirect_moebius_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius
