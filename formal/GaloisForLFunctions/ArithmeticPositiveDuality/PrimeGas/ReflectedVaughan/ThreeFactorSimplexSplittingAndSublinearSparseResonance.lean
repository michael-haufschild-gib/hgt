import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.BilinearLargeValuesAndSmoothRoughSheetDecomposition

/-!
# Three-Factor `(a, d, m)` Smooth-`ζ` Simplex Splitting, Geometric-Mean Bilinear Pairing, and Sublinear `max(α, 2α - 1/3) < θ ≤ 1` `ζ`-Free Sparse Resonance

This module breaks the `4α - 1 → 1` critical-line bandwidth collapse (`α → 1 / 2`) in `ζ`-free
full-mode (`D_Λ - S_dyad`) sparse resonance across the entire open critical strip `0 < σ < 1 / 2`:

1. **Exact `(1, V)` Vaughan reduction and unweighted-`m` three-factor smooth-`ζ` decomposition
   (`jetClearedDyadicTypeIMode_one_left_eq`,
   `jetClearedDyadicTypeIIMode_one_left_eq_high_add_threeFactor`,
   `threeFactorSmoothZetaSheet_eq_sum_triples`)**:
   - At `U = 1`, `truncAF Λ 1 = 0`, eliminating Term 1 of `jetClearedDyadicTypeIMode 1 V s X` so
     that Type I has linear Nyquist horizon `V ≪ X / |ω|` rather than `V² ≪ X / |ω|`.
   - For all `1 ≤ V < X`, `jetClearedDyadicTypeIIMode 1 V s X` splits identically into the
     symmetric high Type-II sum `jetClearedDyadicTypeIIMode V V s X` plus the three-factor
     smooth-`ζ` sheet `threeFactorSmoothZetaSheet V s X` summing `-Λ(a) μ̂_V(d) (a d m)^{-s}` over
     `1 ≤ a ≤ V`, `1 ≤ d ≤ 32 V`, and `X ≤ a d m < 2 X`.

2. **Master dyadic bilinear Perron–Montgomery–Cauchy–Schwarz cell bound and three-pairing
   geometric-mean simplex decomposition of `threeFactorSmoothZetaSheet`
   (`sum_norm_generalBilinearCell_finset_le`,
   `threeFactorSmoothZetaSheet_small_and_large_box_bounds`)**:
   - Partitioning `[1, V] × [1, 32 V]` into dyadic boxes `I_j × J_k` (`A = 2^j`, `D = 2^k`),
     small boxes `4 A D ≤ B₀` retain unbroken `m`-fibers of length `≥ X / B₀` bounded pointwise by
     single-fiber Kuzmin–Landau cancellation `O((log(4 X))³ (X^{1 - 2σ} / |ω| + B₀ X^{-2σ}))`.
   - On each large box `4 A D > B₀` (`V² < X`), applying the master bilinear cell bound to all
     three multiplicative groupings `(a d) × m`, `a × (d m)`, and `d × (a m)` and taking their
     minimum via `(√(A D T / X)) (√(T / A)) (√(T / D)) = T^{3/2} X^{-1/2}` yields the uniform
     minimax factor `T^{1/2} X^{-1/6}` across all `(A, D)`.

3. **Full-mode `ζ`-free sparse resonance across `max α (2α - 1 / 3) < θ ≤ 1` and all-`α`
   sublinear sparse resonance across `2 / 3 < θ ≤ 1`
   (`tendsto_zero_largeValues_fullMode_sub_two_alpha_sub_third`,
   `tendsto_zero_largeValues_fullMode_all_alpha_above_two_thirds`)**:
   - Covering `(X^{α + ε}, X^θ]` (`θ ≤ 2α < 1`) by a fixed finite grid of exponent shells
     `X^{β_r} < |ω| ≤ X^{β_{r+1}}` with shell-adaptive cutoffs `V_X = max 1 ⌊X^{min(1/2, 1 - β_{r+1}) - ε}⌋₊`
     and `B_X = max 1 ⌊X^{1 - β_{r+1} - ε}⌋₊` proves unconditionally — without `riemannZeta`,
     `zeroReSup`, or PNT — that `(S X).card / X^θ → 0` across **every** `0 < α < 1 / 2` and
     **every** `max α (2α - 1 / 3) < θ ≤ 1`. In particular, every fixed sublinear bandwidth
     `2 / 3 < θ ≤ 1` enjoys `ζ`-free sparse resonance simultaneously for **all** `0 < α < 1 / 2`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped BigOperators Topology ComplexConjugate

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Exact `(1, V)` Vaughan Reduction and Three-Factor `(a, d, m)` Smooth-`ζ` Sheet -/

/-- The three-factor `(a, d, m)` smooth-`ζ` dyadic Dirichlet sheet
`-∑_{X ≤ n < 2 X} (ζ * Λ_{≤ V} * μ̂_V)(n) n^{-s}`, corresponding to `1 ≤ a ≤ V`, `1 ≤ d ≤ 32 V`,
and unweighted smooth `m ≥ 1` with `X ≤ a d m < 2 X`. -/
def threeFactorSmoothZetaSheet (V : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  -(∑ n ∈ Finset.Ico X (2 * X),
      ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V *
          jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))

private lemma truncAF_vonMangoldt_one_eq_zero :
    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt 1 = 0 := by
  ext n
  rw [_root_.RHTower.Sieve.truncAF_apply, ArithmeticFunction.zero_apply]
  split_ifs with h1
  · interval_cases n <;> simp
  · rfl

/-- **Exact elimination of Term 1 of `jetClearedDyadicTypeIMode` at `U = 1`:**
`jetClearedDyadicTypeIMode 1 V s X` reduces identically to the single-divisor `(log * μ̂_V)` sum
with support `1 ≤ d ≤ 32 V`, and `jetClearedDyadicTypeIMode V V s X` splits into
`threeFactorSmoothZetaSheet V s X + jetClearedDyadicTypeIMode 1 V s X`. -/
theorem jetClearedDyadicTypeIMode_one_left_eq (V : ℕ) (s : ℂ) (X : ℕ) :
    jetClearedDyadicTypeIMode 1 V s X =
      (∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) ∧
    jetClearedDyadicTypeIMode V V s X =
      threeFactorSmoothZetaSheet V s X + jetClearedDyadicTypeIMode 1 V s X := by
  have h1 : jetClearedDyadicTypeIMode 1 V s X =
      ∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    unfold jetClearedDyadicTypeIMode
    rw [truncAF_vonMangoldt_one_eq_zero, mul_zero, zero_mul]
    simp
  refine ⟨h1, ?_⟩
  rw [h1]
  rfl

/-- **Exact separation of `jetClearedDyadicTypeIIMode 1 V` and `D_Λ - S_dyad` (`1 ≤ V < X`):**
splitting `a > 1` at `V` decomposes `jetClearedDyadicTypeIIMode 1 V s X` into the high Type-II mode
`jetClearedDyadicTypeIIMode V V s X` plus `threeFactorSmoothZetaSheet V s X`, yielding the
three-way full-mode decomposition
`D_Λ(s, X) - S_dyad(s, X) = (I_{1, V}(s, X) - S_dyad(s, X)) + II_{V, V}(s, X) + T_3(V, s, X)`. -/
theorem jetClearedDyadicTypeIIMode_one_left_eq_high_add_threeFactor
    {V X : ℕ} (hV1 : 1 ≤ V) (hVX : V < X) (s : ℂ) :
    jetClearedDyadicTypeIIMode 1 V s X =
      jetClearedDyadicTypeIIMode V V s X + threeFactorSmoothZetaSheet V s X ∧
    CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X =
      (jetClearedDyadicTypeIMode 1 V s X - CriticalBorn.dyadicSmoothMode s X) +
        jetClearedDyadicTypeIIMode V V s X + threeFactorSmoothZetaSheet V s X := by
  have h1X : 1 < X := lt_of_le_of_lt hV1 hVX
  have hd1 := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII h1X V s
  have hdV := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hVX V s
  have hI_split := (jetClearedDyadicTypeIMode_one_left_eq V s X).2
  have hII : jetClearedDyadicTypeIIMode 1 V s X =
      jetClearedDyadicTypeIIMode V V s X + threeFactorSmoothZetaSheet V s X := by
    linear_combination hdV - hd1 + hI_split
  refine ⟨hII, ?_⟩
  rw [hd1, hII]
  ring

/-- **Unrolled triple-product identity for `threeFactorSmoothZetaSheet` (`1 ≤ V`, `32 V ≤ 2 X`):**
unrolls `-∑_{X ≤ n < 2 X} (ζ * Λ_{≤ V} * μ̂_V)(n) n^{-s}` into the explicit sum over
`1 ≤ a ≤ V`, `1 ≤ d ≤ 32 V`, and `(X - 1) / (a d) + 1 ≤ m < (2 X - 1) / (a d) + 1` of
`-Λ(a) μ̂_V(d) (a d m)^{-s}` with unweighted smooth integer fiber `m`. -/
theorem threeFactorSmoothZetaSheet_eq_sum_triples
    {V X : ℕ} (_hV1 : 1 ≤ V) (hX1 : 1 ≤ X) (s : ℂ) :
    threeFactorSmoothZetaSheet V s X =
      -(∑ ad ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V),
          ∑ m ∈ Finset.Ico ((X - 1) / (ad.1 * ad.2) + 1) ((2 * X - 1) / (ad.1 * ad.2) + 1),
            ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
              ((ad.1 * ad.2 * m : ℕ) : ℂ) ^ (-s)) := by
  have h2X1 : 1 ≤ 2 * X := by omega
  have hsupp_jc : ∀ d : ℕ, 32 * V < d → jetClearedMoebius V d = 0 := by
    intro d hd_gt
    change (if d = 0 then _ else _) = 0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  let G : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V * jetClearedMoebius V
  have hG_supp : ∀ b : ℕ, 32 * V * V < b → G b = 0 := by
    intro b hb
    dsimp only [G]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hprod : p.1 * p.2 = b := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [_root_.RHTower.Sieve.truncAF_apply]
    by_cases hp1 : p.1 ≤ V
    · by_cases hp2 : p.2 ≤ 32 * V
      · exfalso
        have : p.1 * p.2 ≤ 32 * V * V := by
          calc p.1 * p.2 ≤ V * (32 * V) := Nat.mul_le_mul hp1 hp2
            _ = 32 * V * V := by ring
        omega
      · rw [if_pos hp1, hsupp_jc p.2 (by omega), mul_zero]
    · simp [hp1]
  set B_max : ℕ := max (2 * X) (32 * V * V)
  unfold threeFactorSmoothZetaSheet
  congr 1
  have hassoc : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
      _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V * jetClearedMoebius V =
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G := mul_assoc _ _ _
  simp_rw [hassoc]
  have h1 : (∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ico X (2 * X),
        (∑ p ∈ n.divisorsAntidiagonal,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1 : ℝ) : ℂ) * (G p.2 : ℂ)) *
          (n : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
  rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
    (fun a => (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) a : ℝ) : ℂ))
    (fun b => (G b : ℂ)) (fun n => (n : ℂ) ^ (-s))]
  -- Extend `b ∈ Icc 1 (2 * X)` to `b ∈ Icc 1 B_max` (since for `b > 2 * X`, the `m`-Ico is empty!).
  have hext :
      (∑ b ∈ Finset.Icc 1 (2 * X), (G b : ℂ) *
        ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) : ℂ) * ((m * b : ℕ) : ℂ) ^ (-s)) =
      ∑ b ∈ Finset.Icc 1 B_max, (G b : ℂ) *
        ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), ((b * m : ℕ) : ℂ) ^ (-s) := by
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply]; omega
      rw [hzeta, Complex.ofReal_one, one_mul, mul_comm m b]
    · intro b hb hnot
      rw [Finset.mem_Icc] at hb hnot
      have hgt : 2 * X < b := by omega
      have hdiv0 : (2 * X - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      have hdiv1 : (X - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0, hdiv1, Finset.Ico_self, Finset.sum_empty, mul_zero]
  rw [hext]
  -- Unroll `G b = ∑_{a d = b} truncAF Λ V a * μ̂_V d` across `b ∈ Icc 1 B_max`.
  let φ : ℕ → ℂ := fun b =>
    ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), ((b * m : ℕ) : ℂ) ^ (-s)
  change (∑ b ∈ Finset.Icc 1 B_max, (G b : ℂ) * φ b) = _
  have hbij :
      (∑ b ∈ Finset.Icc 1 B_max, (G b : ℂ) * φ b) =
        ∑ ad ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V),
          ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
            φ (ad.1 * ad.2) := by
    dsimp only [G]
    simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_sigma']
    let S_sig := ((Finset.Icc 1 B_max).sigma fun b => b.divisorsAntidiagonal).filter
      fun x => x.2.1 ≤ V ∧ x.2.2 ≤ 32 * V
    let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℂ := fun x =>
      ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V x.2.1 *
        jetClearedMoebius V x.2.2 : ℝ) : ℂ) * φ x.1
    have hfilt :
        (∑ x ∈ (Finset.Icc 1 B_max).sigma (fun b => b.divisorsAntidiagonal), f_sig x) =
          ∑ x ∈ S_sig, f_sig x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      rw [Finset.mem_filter] at hnot
      have h_or : ¬(x.2.1 ≤ V ∧ x.2.2 ≤ 32 * V) := fun hc => hnot ⟨hx, hc⟩
      dsimp only [f_sig]
      rw [_root_.RHTower.Sieve.truncAF_apply]
      by_cases h1 : x.2.1 ≤ V
      · have h2 : 32 * V < x.2.2 := by omega
        rw [if_pos h1, hsupp_jc x.2.2 h2, mul_zero, Complex.ofReal_zero, zero_mul]
      · simp [h1]
    change (∑ x ∈ (Finset.Icc 1 B_max).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
    rw [hfilt]
    symm
    refine Finset.sum_bij'
      (fun p _ => ⟨p.1 * p.2, p⟩)
      (fun x _ => x.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
        rw [Finset.mem_Icc] at hr hd
        have hhi : p.1 * p.2 ≤ B_max := by
          refine le_trans ?_ (le_max_right (2 * X) (32 * V * V))
          calc p.1 * p.2 ≤ V * (32 * V) := Nat.mul_le_mul hr.2 hd.2
            _ = 32 * V * V := by ring
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.1 hd.1, hhi⟩,
            Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hr.1 hd.1).ne'⟩⟩, hr.2, hd.2⟩)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hsig, h1V, h2V⟩
        rcases Finset.mem_sigma.mp hsig with ⟨hb, hanti⟩
        have hb1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hb).1
        have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
        have hx1_pos : 1 ≤ x.2.1 := by
          rcases eq_or_ne x.2.1 0 with h0 | _
          · exfalso; rw [h0, zero_mul] at hprod; omega
          · omega
        have hx2_pos : 1 ≤ x.2.2 := by
          rcases eq_or_ne x.2.2 0 with h0 | _
          · exfalso; rw [h0, mul_zero] at hprod; omega
          · omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hx1_pos, h1V⟩, Finset.mem_Icc.mpr ⟨hx2_pos, h2V⟩⟩)
      (fun _ _ => rfl)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hsig, _⟩
        rcases Finset.mem_sigma.mp hsig with ⟨_, hanti⟩
        have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
        cases x with | mk b pair => dsimp only at hprod ⊢; subst hprod; rfl)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hr, _⟩
        rw [Finset.mem_Icc] at hr
        dsimp only [f_sig]
        rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hr.2])
  rw [hbij]
  refine Finset.sum_congr rfl fun ad _ => ?_
  dsimp only [φ]
  rw [Finset.mul_sum]

/-! ### Part 2: Master Dyadic Bilinear Perron–Montgomery–Cauchy–Schwarz Cell Lemma -/

private lemma two_le_log_four_mul_tri {X : ℕ} (hX16 : 16 ≤ X) :
    2 ≤ Real.log (4 * (X : ℝ)) := by
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h := Real.log_le_log (Real.exp_pos 2) he2
  rwa [Real.log_exp] at h

private lemma integral_perronDiffKernel_le_tri {X : ℕ} (hX16 : 16 ≤ X) :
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
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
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

private lemma sum_card_divisors_Icc_le_tri {N B : ℕ} (hN1 : 1 ≤ N) (hNB : N ≤ B)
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

private def genCellAlphaVec (σ : ℝ) (X M : ℕ) (I : Finset ℕ) (f : ℕ → ℝ)
    (η : ℝ) (idx : Fin (4 * M)) : ℂ :=
  if (idx : ℕ) + 1 ∈ I then
    ((f ((idx : ℕ) + 1) *
        (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + 1 / Real.log (4 * (X : ℝ)))) : ℝ) : ℂ) *
      Complex.exp (((-η * Real.log (((idx : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
  else 0

private def genCellBetaVec (σ : ℝ) (X L : ℕ) (J : Finset ℕ) (g : ℕ → ℝ)
    (η : ℝ) (idx : Fin (2 * L)) : ℂ :=
  if (idx : ℕ) + 1 ∈ J then
    ((g ((idx : ℕ) + 1) *
        (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + 1 / Real.log (4 * (X : ℝ)))) : ℝ) : ℂ) *
      Complex.exp (((-η * Real.log (((idx : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
  else 0

private def perronDiffKernelC (X : ℕ) (η : ℝ) : ℂ :=
  let x₁ : ℝ := (X : ℝ) - 1 / 2
  let x₂ : ℝ := 2 * (X : ℝ) - 1 / 2
  let c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  ((x₂ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) -
      (x₁ : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I)) /
    ((c_X : ℂ) + (η : ℂ) * Complex.I)

private lemma continuous_perronDiffKernelC {X : ℕ} (hX16 : 16 ≤ X) :
    Continuous (perronDiffKernelC X) := by
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hx₁_pos : 0 < (X : ℝ) - 1 / 2 := by linarith
  have hx₂_pos : 0 < 2 * (X : ℝ) - 1 / 2 := by linarith
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  have hcX_pos : 0 < 1 / Real.log (4 * (X : ℝ)) := by positivity
  unfold perronDiffKernelC
  dsimp only
  have hden : ∀ η : ℝ, ((1 / Real.log (4 * (X : ℝ)) : ℝ) : ℂ) + (η : ℂ) * Complex.I ≠ 0 :=
    fun η h => by
      have hre : (((1 / Real.log (4 * (X : ℝ)) : ℝ) : ℂ) + (η : ℂ) * Complex.I).re =
          1 / Real.log (4 * (X : ℝ)) := by simp
      rw [h, Complex.zero_re] at hre; linarith
  refine Continuous.div ?_ (by fun_prop) hden
  exact (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx₂_pos.ne'))).sub
    (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx₁_pos.ne')))

private lemma norm_generalBilinearCell_le_perron
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {X M L : ℕ} (hX16 : 16 ≤ X) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L) (hML_lt : M * L < 2 * X)
    (I J : Finset ℕ) (hI_sub : I ⊆ Finset.Ico M (4 * M)) (hJ_sub : J ⊆ Finset.Ico L (2 * L))
    (f g : ℕ → ℝ) {A_f A_g : ℝ} (hAf0 : 0 ≤ A_f) (hAg0 : 0 ≤ A_g)
    (hAf : (∑ a ∈ I, |f a|) ≤ A_f * (M : ℝ))
    (hAg : (∑ b ∈ J, |g b|) ≤ A_g * (L : ℝ))
    (ω : ℝ) :
    ‖∑ q ∈ (I ×ˢ J).filter (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X),
        ((f q.1 * g q.2 : ℝ) : ℂ) *
          ((q.1 * q.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖ ≤
      (1 / (2 * Real.pi)) *
        (∫ η in (-(4 * (X : ℝ) ^ 2))..(4 * (X : ℝ) ^ 2),
          ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
            ‖perronDiffKernelC X η‖) +
      64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  set c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  set T_P : ℝ := 4 * (X : ℝ) ^ 2
  set x₁ : ℝ := (X : ℝ) - 1 / 2
  set x₂ : ℝ := 2 * (X : ℝ) - 1 / 2
  have hcX_pos : 0 < c_X := by dsimp only [c_X]; positivity
  have hTP_pos : 0 < T_P := by dsimp only [T_P]; positivity
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; linarith
  set s_box : Finset ℕ := Finset.Icc 1 (16 * X)
  have hs0 : (0 : ℕ) ∉ s_box := by simp [s_box]
  set P_act := (I ×ˢ J).filter (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X)
  let cellVal : ℂ :=
    ∑ q ∈ P_act,
      ((f q.1 * g q.2 : ℝ) : ℂ) *
        ((q.1 * q.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
  let c_box (n : ℕ) : ℂ :=
    ∑ q ∈ (I ×ˢ J).filter (fun q => q.1 * q.2 = n),
      ((f q.1 * g q.2 : ℝ) : ℂ) *
        (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
  have hmaps_box : ∀ q ∈ I ×ˢ J, q.1 * q.2 ∈ s_box := by
    rintro ⟨a, b⟩ hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI_sub ha)
    obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hJ_sub hb)
    have hab1 : 1 ≤ a * b := Nat.mul_pos (le_trans hM1 ha_lo) (le_trans hL1 hb_lo)
    have hab16X : a * b < 16 * X := by
      calc a * b < (4 * M) * (2 * L) := Nat.mul_lt_mul'' ha_hi hb_hi
        _ = 8 * (M * L) := by ring
        _ < 8 * (2 * X) := Nat.mul_lt_mul_of_pos_left hML_lt (by norm_num)
        _ = 16 * X := by ring
    exact Finset.mem_Icc.mpr ⟨hab1, hab16X.le⟩
  have hdir_factor : ∀ η : ℝ,
      (∑ n ∈ s_box, c_box n * (n : ℂ) ^ (-((c_X : ℂ) + (η : ℂ) * Complex.I))) =
        _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
          _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω := by
    intro η
    have hlhs :
        (∑ n ∈ s_box, c_box n * (n : ℂ) ^ (-((c_X : ℂ) + (η : ℂ) * Complex.I))) =
          ∑ q ∈ I ×ˢ J,
            ((f q.1 * g q.2 : ℝ) : ℂ) *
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
      have ha1 : 1 ≤ q.1 := le_trans hM1 (Finset.mem_Ico.mp (hI_sub ha)).1
      have hb1 : 1 ≤ q.2 := le_trans hL1 (Finset.mem_Ico.mp (hJ_sub hb)).1
      have hpos : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha1 hb1)
      have hne0 : ((q.1 * q.2 : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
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
        _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω =
          ∑ a ∈ I,
            ((f a : ℝ) : ℂ) *
              (a : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
                ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      unfold _root_.RHTower.Sieve.dirPoly genCellAlphaVec
      trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (4 * M) => (idx : ℕ) + 1 ∈ I),
        ((f ((idx : ℕ) + 1) *
            (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
          Complex.exp (((-η * Real.log (((idx : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hmem : (idx : ℕ) + 1 ∈ I
        · simp only [hmem, ↓reduceIte]; dsimp only [c_X]
        · simp only [hmem, ↓reduceIte, zero_mul]
      · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun a => if h : a - 1 < 4 * M then ⟨a - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro a ha
          obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI_sub ha)
          have ha1 : 1 ≤ a := le_trans hM1 ha_lo
          have hlt : a - 1 < 4 * M := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos hlt]; rw [Nat.sub_add_cancel ha1]; exact ha
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < 4 * M := by have := idx.isLt; omega
          simp only [dif_pos hlt]; ext; dsimp only; omega
        · intro a ha
          obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI_sub ha)
          have ha1 : 1 ≤ a := le_trans hM1 ha_lo
          have hlt : a - 1 < 4 * M := by omega
          simp only [dif_pos hlt]; exact Nat.sub_add_cancel ha1
        · intro idx _
          rw [hcpow_split ((idx : ℕ) + 1) (Nat.succ_pos _)]; push_cast; ring
    have hfac_B :
        _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω =
          ∑ b ∈ J,
            ((g b : ℝ) : ℂ) *
              (b : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
                ((c_X : ℂ) + (η : ℂ) * Complex.I)) := by
      unfold _root_.RHTower.Sieve.dirPoly genCellBetaVec
      trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * L) => (idx : ℕ) + 1 ∈ J),
        ((g ((idx : ℕ) + 1) *
            (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) : ℝ) : ℂ) *
          Complex.exp (((-η * Real.log (((idx : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hmem : (idx : ℕ) + 1 ∈ J
        · simp only [hmem, ↓reduceIte]; dsimp only [c_X]
        · simp only [hmem, ↓reduceIte, zero_mul]
      · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun b => if h : b - 1 < 2 * L then ⟨b - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro b hb
          obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hJ_sub hb)
          have hb1 : 1 ≤ b := le_trans hL1 hb_lo
          have hlt : b - 1 < 2 * L := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos hlt]; rw [Nat.sub_add_cancel hb1]; exact hb
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < 2 * L := by have := idx.isLt; omega
          simp only [dif_pos hlt]; ext; dsimp only; omega
        · intro b hb
          obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hJ_sub hb)
          have hb1 : 1 ≤ b := le_trans hL1 hb_lo
          have hlt : b - 1 < 2 * L := by omega
          simp only [dif_pos hlt]; exact Nat.sub_add_cancel hb1
        · intro idx _
          rw [hcpow_split ((idx : ℕ) + 1) (Nat.succ_pos _)]; push_cast; ring
    rw [hfac_A, hfac_B, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha1 : 1 ≤ a := le_trans hM1 (Finset.mem_Ico.mp (hI_sub ha)).1
    have hb1 : 1 ≤ b := le_trans hL1 (Finset.mem_Ico.mp (hJ_sub hb)).1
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
    rw [hexp1, hexp2]; push_cast; ring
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
      cellVal := by
    have h12_lt : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith
    have hsub_filt : s_box.filter (fun n : ℕ => (n : ℝ) < x₁) ⊆
        s_box.filter (fun n : ℕ => (n : ℝ) < x₂) :=
      fun _ hn => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn).1, lt_trans (Finset.mem_filter.mp hn).2 h12_lt⟩
    rw [← Finset.sum_sdiff_eq_sub hsub_filt]
    have hsdiff_eq :
        (s_box.filter (fun n : ℕ => (n : ℝ) < x₂)) \ (s_box.filter (fun n : ℕ => (n : ℝ) < x₁)) =
          s_box.filter (fun n : ℕ => X ≤ n ∧ n < 2 * X) := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, hx₁_eq, hx₂_eq,
        _root_.RHTower.Sieve.natCast_lt_intCast_add_half_iff]
      exact ⟨fun ⟨⟨hn, h2⟩, hnot⟩ =>
          ⟨hn, by have : ¬((n : ℤ) ≤ (X : ℤ) - 1) := fun hc => hnot ⟨hn, hc⟩; omega, by omega⟩,
        fun ⟨hn, h1, h2⟩ => ⟨⟨hn, by omega⟩, fun ⟨_, hc⟩ => by omega⟩⟩
    rw [hsdiff_eq]
    dsimp only [c_box, cellVal, P_act]
    have hmaps_ico : ∀ q ∈ (I ×ˢ J).filter (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X),
        q.1 * q.2 ∈ s_box.filter (fun n : ℕ => X ≤ n ∧ n < 2 * X) := by
      rintro ⟨a, b⟩ hq
      obtain ⟨_, hab_lo, hab_hi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_trans hX1 hab_lo, le_trans hab_hi.le (by omega)⟩, hab_lo, hab_hi⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_ico]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨_, hn_lo, hn_hi⟩ := Finset.mem_filter.mp hn
    have hfeq :
        (I ×ˢ J).filter (fun q => q.1 * q.2 = n) =
          ((I ×ˢ J).filter (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X)).filter
            (fun q => q.1 * q.2 = n) := by
      ext q; simp only [Finset.mem_filter]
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
        fun η : ℝ => ∑ n ∈ s_box, c_box n *
          ((((x₂ / n : ℝ)) : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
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
        fun η : ℝ => ∑ n ∈ s_box, c_box n *
          ((((x₁ / n : ℝ)) : ℂ) ^ ((c_X : ℂ) + (η : ℂ) * Complex.I) /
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
          _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
            _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω *
            perronDiffKernelC X η) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hi₂ hi₁]
    congr 1
    refine intervalIntegral.integral_congr fun η _ => ?_
    dsimp only [D_fn, perronDiffKernelC]
    rw [← hdir_factor η]; ring
  have hweight_le : ∀ (m : ℤ), (m = (X - 1 : ℤ) ∨ m = (2 * X - 1 : ℤ)) →
      ∀ n ∈ s_box,
        ((((m : ℝ) + 1 / 2) / (n : ℝ)) ^ c_X /
          (Real.pi * T_P * |Real.log (((m : ℝ) + 1 / 2) / (n : ℝ))|)) ≤
        16 / (X : ℝ) := by
    intro m hm_or n hn
    obtain ⟨hn1, hn16X⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    set x : ℝ := (m : ℝ) + 1 / 2
    have hx_pos : 0 < x := by
      rcases hm_or with rfl | rfl <;> (dsimp only [x]; push_cast; linarith)
    have hx_le2X : x ≤ 2 * (X : ℝ) := by
      rcases hm_or with rfl | rfl <;> (dsimp only [x]; push_cast; linarith)
    have hhalf : 1 / 2 ≤ |x - (n : ℝ)| :=
      _root_.RHTower.Sieve.half_le_abs_natCast_sub_intCast_add_half n m
    have hdlog := _root_.RHTower.Sieve.div_div_abs_log_le hx_pos hn_pos hhalf
    have hinv_log : 1 / |Real.log (x / (n : ℝ))| ≤ 36 * (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdlog (div_nonneg hn_pos.le hx_pos.le)
      have hlhs_id : ((n : ℝ) / x) * ((x / (n : ℝ)) / |Real.log (x / (n : ℝ))|) =
          1 / |Real.log (x / (n : ℝ))| := by field_simp [hx_pos.ne', hn_pos.ne']
      have hrhs_id : ((n : ℝ) / x) * (2 * x ^ 2 / (n : ℝ) + 2 * x) = 2 * x + 2 * (n : ℝ) := by
        field_simp [hx_pos.ne', hn_pos.ne']
      rw [hlhs_id, hrhs_id] at h1
      have hn_r : (n : ℝ) ≤ 16 * (X : ℝ) := by exact_mod_cast hn16X
      linarith
    have hcX_pow : (x / (n : ℝ)) ^ c_X ≤ 3 := by
      have hxn_le : x / (n : ℝ) ≤ 4 * (X : ℝ) :=
        (div_le_self hx_pos.le (Nat.one_le_cast.mpr hn1)).trans (by linarith)
      have h4X_c : (4 * (X : ℝ)) ^ c_X = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by linarith)]
        dsimp only [c_X]
        rw [mul_one_div, div_self (by linarith)]
      exact (Real.rpow_le_rpow (y := 4 * (X : ℝ)) (div_nonneg hx_pos.le hn_pos.le) hxn_le hcX_pos.le).trans
        (by rw [h4X_c]; exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    calc (x / (n : ℝ)) ^ c_X / (Real.pi * T_P * |Real.log (x / (n : ℝ))|)
        = ((x / (n : ℝ)) ^ c_X * (1 / |Real.log (x / (n : ℝ))|)) / (Real.pi * T_P) := by ring
      _ ≤ (3 * (36 * (X : ℝ))) / (Real.pi * T_P) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hcX_pow hinv_log (by positivity) (by norm_num))
            (mul_nonneg Real.pi_pos.le hTP_pos.le)
      _ ≤ (108 * (X : ℝ)) / (3 * (4 * (X : ℝ) ^ 2)) := by
          have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
          rw [show (3 : ℝ) * (36 * (X : ℝ)) = 108 * (X : ℝ) by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hpi3 hTP_pos.le)
      _ ≤ 16 / (X : ℝ) := by
          have : (108 * (X : ℝ)) / (3 * (4 * (X : ℝ) ^ 2)) = 9 / (X : ℝ) := by
            rw [div_eq_div_iff (by positivity) hX_pos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by norm_num) hX_pos.le
  have hsum_cbox : (∑ n ∈ s_box, ‖c_box n‖) ≤ 2 * A_f * A_g * (X : ℝ) ^ (1 - 2 * σ) := by
    have hle_prod :
        (∑ n ∈ s_box, ‖c_box n‖) ≤
          (∑ a ∈ I, |f a| * (a : ℝ) ^ (-(2 * σ))) *
            (∑ b ∈ J, |g b| * (b : ℝ) ^ (-(2 * σ))) := by
      calc (∑ n ∈ s_box, ‖c_box n‖)
          ≤ ∑ n ∈ s_box, ∑ q ∈ (I ×ˢ J).filter (fun q => q.1 * q.2 = n),
              |f q.1| * |g q.2| * ((q.1 * q.2 : ℕ) : ℝ) ^ (-(2 * σ)) := by
            refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hprod : q.1 * q.2 = n := (Finset.mem_filter.mp hq).2
            subst hprod
            obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
            have ha1 : 1 ≤ q.1 := le_trans hM1 (Finset.mem_Ico.mp (hI_sub ha)).1
            have hb1 : 1 ≤ q.2 := le_trans hL1 (Finset.mem_Ico.mp (hJ_sub hb)).1
            have hpos : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha1 hb1)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              ← Complex.ofReal_natCast (q.1 * q.2),
              Complex.norm_cpow_eq_rpow_re_of_pos hpos]
            have hre : (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)).re = -(2 * σ) := by simp
            rw [hre]
        _ = ∑ q ∈ I ×ˢ J,
              (|f q.1| * (q.1 : ℝ) ^ (-(2 * σ))) * (|g q.2| * (q.2 : ℝ) ^ (-(2 * σ))) := by
            rw [Finset.sum_fiberwise_of_maps_to hmaps_box]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg q.1) (Nat.cast_nonneg q.2)]; ring
        _ = _ := by rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    have hsum_A : (∑ a ∈ I, |f a| * (a : ℝ) ^ (-(2 * σ))) ≤ A_f * (M : ℝ) ^ (1 - 2 * σ) := by
      calc (∑ a ∈ I, |f a| * (a : ℝ) ^ (-(2 * σ)))
          ≤ ∑ a ∈ I, |f a| * (M : ℝ) ^ (-(2 * σ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_lo : M ≤ a := (Finset.mem_Ico.mp (hI_sub ha)).1
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr ha_lo) (by linarith))
              (abs_nonneg _)
        _ = (∑ a ∈ I, |f a|) * (M : ℝ) ^ (-(2 * σ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (A_f * (M : ℝ)) * (M : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul_of_nonneg_right hAf (Real.rpow_nonneg hM_pos.le _)
        _ = A_f * (M : ℝ) ^ (1 - 2 * σ) := by
            have : (M : ℝ) * (M : ℝ) ^ (-(2 * σ)) = (M : ℝ) ^ (1 - 2 * σ) := by
              rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hM_pos, Real.rpow_one]
            rw [mul_assoc, this]
    have hsum_B : (∑ b ∈ J, |g b| * (b : ℝ) ^ (-(2 * σ))) ≤ A_g * (L : ℝ) ^ (1 - 2 * σ) := by
      calc (∑ b ∈ J, |g b| * (b : ℝ) ^ (-(2 * σ)))
          ≤ ∑ b ∈ J, |g b| * (L : ℝ) ^ (-(2 * σ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_lo : L ≤ b := (Finset.mem_Ico.mp (hJ_sub hb)).1
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hL_pos (Nat.cast_le.mpr hb_lo) (by linarith))
              (abs_nonneg _)
        _ = (∑ b ∈ J, |g b|) * (L : ℝ) ^ (-(2 * σ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (A_g * (L : ℝ)) * (L : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul_of_nonneg_right hAg (Real.rpow_nonneg hL_pos.le _)
        _ = A_g * (L : ℝ) ^ (1 - 2 * σ) := by
            have : (L : ℝ) * (L : ℝ) ^ (-(2 * σ)) = (L : ℝ) ^ (1 - 2 * σ) := by
              rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hL_pos, Real.rpow_one]
            rw [mul_assoc, this]
    have hML_pow : (M : ℝ) ^ (1 - 2 * σ) * (L : ℝ) ^ (1 - 2 * σ) ≤ 2 * (X : ℝ) ^ (1 - 2 * σ) := by
      calc (M : ℝ) ^ (1 - 2 * σ) * (L : ℝ) ^ (1 - 2 * σ)
          = ((M * L : ℕ) : ℝ) ^ (1 - 2 * σ) := by
            rw [Nat.cast_mul, Real.mul_rpow hM_pos.le hL_pos.le]
        _ ≤ (2 * (X : ℝ)) ^ (1 - 2 * σ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hML_lt.le) (by linarith)
        _ = (2 : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (1 - 2 * σ) := Real.mul_rpow zero_le_two hX_pos.le
        _ ≤ 2 * (X : ℝ) ^ (1 - 2 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hX_pos.le _)
    calc (∑ n ∈ s_box, ‖c_box n‖)
        ≤ (A_f * (M : ℝ) ^ (1 - 2 * σ)) * (A_g * (L : ℝ) ^ (1 - 2 * σ)) :=
          hle_prod.trans (mul_le_mul hsum_A hsum_B
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ = A_f * A_g * ((M : ℝ) ^ (1 - 2 * σ) * (L : ℝ) ^ (1 - 2 * σ)) := by ring
      _ ≤ A_f * A_g * (2 * (X : ℝ) ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hML_pow (mul_nonneg hAf0 hAg0)
      _ = 2 * A_f * A_g * (X : ℝ) ^ (1 - 2 * σ) := by ring
  have herr₂ :
      (∑ n ∈ s_box, ‖c_box n‖ *
          ((x₂ / (n : ℝ)) ^ c_X / (Real.pi * T_P * |Real.log (x₂ / (n : ℝ))|))) ≤
        (16 / (X : ℝ)) * ∑ n ∈ s_box, ‖c_box n‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_comm (16 / (X : ℝ)), hx₂_eq]
    exact mul_le_mul_of_nonneg_left (hweight_le (2 * X - 1 : ℤ) (Or.inr rfl) n hn) (norm_nonneg _)
  have herr₁ :
      (∑ n ∈ s_box, ‖c_box n‖ *
          ((x₁ / (n : ℝ)) ^ c_X / (Real.pi * T_P * |Real.log (x₁ / (n : ℝ))|))) ≤
        (16 / (X : ℝ)) * ∑ n ∈ s_box, ‖c_box n‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_comm (16 / (X : ℝ)), hx₁_eq]
    exact mul_le_mul_of_nonneg_left (hweight_le (X - 1 : ℤ) (Or.inl rfl) n hn) (norm_nonneg _)
  have hsub_id :
      cellVal -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P,
            _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
              _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω *
              perronDiffKernelC X η) =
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
      ‖cellVal -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P,
            _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
              _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω *
              perronDiffKernelC X η)‖ ≤
        64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ)) := by
    rw [hsub_id]
    dsimp only [D_fn]
    have htri := (norm_sub_le _ _).trans (add_le_add (hp₂.trans herr₂) (hp₁.trans herr₁))
    have hcancel : (32 / (X : ℝ)) * (X : ℝ) ^ (1 - 2 * σ) = 32 * (X : ℝ) ^ (-(2 * σ)) := by
      have : (X : ℝ) ^ (1 - 2 * σ) = (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
        rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      rw [this]; field_simp [hX_pos.ne']
    calc _ ≤ (32 / (X : ℝ)) * ∑ n ∈ s_box, ‖c_box n‖ := htri.trans_eq (by ring)
      _ ≤ (32 / (X : ℝ)) * (2 * A_f * A_g * (X : ℝ) ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hsum_cbox (by positivity)
      _ = 2 * A_f * A_g * ((32 / (X : ℝ)) * (X : ℝ) ^ (1 - 2 * σ)) := by ring
      _ = 64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ)) := by rw [hcancel]; ring
  have hint_norm :
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ η in (-T_P)..T_P,
            _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
              _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω *
              perronDiffKernelC X η)‖ ≤
        (1 / (2 * Real.pi)) *
          (∫ η in (-T_P)..T_P,
            ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
              ‖perronDiffKernelC X η‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T_P ≤ T_P)).trans ?_
    exact le_of_eq (intervalIntegral.integral_congr fun η _ => by rw [norm_mul, norm_mul])
  have htri_main := norm_add_le
    (cellVal -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ η in (-T_P)..T_P,
          _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
            _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω *
            perronDiffKernelC X η))
    (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ η in (-T_P)..T_P,
        _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω *
          _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω *
          perronDiffKernelC X η))
  rw [sub_add_cancel] at htri_main
  dsimp only [cellVal, P_act, T_P] at htri_main hdiff_norm hint_norm
  linarith only [htri_main, hdiff_norm, hint_norm]

private lemma sum_dirPoly_prod_generalBilinearCell_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {X M L : ℕ} (hX16 : 16 ≤ X) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L)
    (hML_lt : M * L < 2 * X) (h8ML_gt : X < 8 * M * L)
    (I J : Finset ℕ) (hI_sub : I ⊆ Finset.Ico M (4 * M)) (hJ_sub : J ⊆ Finset.Ico L (2 * L))
    (f g : ℕ → ℝ) {E_f E_g : ℝ} (hEf0 : 0 ≤ E_f) (hEg0 : 0 ≤ E_g)
    (hEf : (∑ a ∈ I, (f a) ^ 2) ≤ E_f * (M : ℝ))
    (hEg : (∑ b ∈ J, (g b) ^ 2) ≤ E_g * (L : ℝ))
    {T : ℝ} (hT1 : 1 ≤ T) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T) (η : ℝ) :
    (∑ ω ∈ S,
        ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
          ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖) ≤
      1024 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 - 2 * σ) *
        (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) + Real.sqrt (T / (L : ℝ)) + 1) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  have hM_le2X : M ≤ 2 * X := le_trans (Nat.le_mul_of_pos_right M hL1) hML_lt.le
  have hL_le2X : L ≤ 2 * X := le_trans (Nat.le_mul_of_pos_left L hM1) hML_lt.le
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ 2 * T := fun x hx y hy => by
    calc |x - y| ≤ |x| + |y| := abs_sub _ _
      _ ≤ T + T := add_le_add (hmemT x hx) (hmemT y hy)
      _ = 2 * T := by ring
  set B_amp : ℝ := T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) + Real.sqrt (T / (L : ℝ)) + 1
  set c_X : ℝ := 1 / Real.log (4 * (X : ℝ))
  have hcX_pos : 0 < c_X := by dsimp only [c_X]; positivity
  have hwin_le : ∀ {K_len R : ℕ}, K_len ≤ 4 * R → 1 ≤ R → R ≤ 2 * X →
      (2 * T + 1 + 4 * (K_len : ℝ) * (1 + Real.log (K_len : ℝ))) *
        (1 + 2 * Real.log (K_len : ℝ)) ≤
      256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (R : ℝ)) := by
    intro K_len R hKR hR1 hR2X
    by_cases hK0 : K_len = 0
    · subst hK0; simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, mul_one]
      have h1 : 2 * T + 1 ≤ 3 * (T + (R : ℝ)) := by
        have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R; linarith
      have h2 : (3 : ℝ) ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 2 := by
        have : (4 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ 2 := by nlinarith only [hlog4X_ge2]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · have hK1 : 1 ≤ K_len := Nat.pos_of_ne_zero hK0
      have hK_8X : (K_len : ℝ) ≤ 8 * (X : ℝ) := by
        have : K_len ≤ 8 * X := by omega
        exact_mod_cast this
      have hlog_8X : Real.log (8 * (X : ℝ)) ≤ 2 * Real.log (4 * (X : ℝ)) := by
        have h8_le : 8 * (X : ℝ) ≤ (4 * (X : ℝ)) ^ 2 := by
          have : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
          nlinarith
        calc Real.log (8 * (X : ℝ)) ≤ Real.log ((4 * (X : ℝ)) ^ 2) :=
              Real.log_le_log (by positivity) h8_le
          _ = 2 * Real.log (4 * (X : ℝ)) := by rw [Real.log_pow]; norm_num
      have hlog_K : Real.log (K_len : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) :=
        (Real.log_le_log (Nat.cast_pos.mpr hK1) hK_8X).trans hlog_8X
      have hlog_nn : 0 ≤ Real.log (K_len : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hK1)
      have hKR_r : (K_len : ℝ) ≤ 4 * (R : ℝ) := by exact_mod_cast hKR
      have h1 : 2 * T + 1 + 4 * (K_len : ℝ) * (1 + Real.log (K_len : ℝ)) ≤
          48 * Real.log (4 * (X : ℝ)) * (T + (R : ℝ)) := by
        have hK_prod : (K_len : ℝ) * (1 + Real.log (K_len : ℝ)) ≤
            (4 * (R : ℝ)) * (3 * Real.log (4 * (X : ℝ))) :=
          mul_le_mul hKR_r (by linarith only [hlog_K, hlog4X_ge2]) (by positivity) (by positivity)
        have hT_prod : 2 * T + 1 ≤ 48 * Real.log (4 * (X : ℝ)) * T := by
          nlinarith only [hT1, hlog4X_ge2]
        linarith only [hK_prod, hT_prod]
      have h2 : 1 + 2 * Real.log (K_len : ℝ) ≤ 5 * Real.log (4 * (X : ℝ)) := by
        linarith only [hlog_K, hlog4X_ge2]
      calc (2 * T + 1 + 4 * (K_len : ℝ) * (1 + Real.log (K_len : ℝ))) *
            (1 + 2 * Real.log (K_len : ℝ))
          ≤ (48 * Real.log (4 * (X : ℝ)) * (T + (R : ℝ))) * (5 * Real.log (4 * (X : ℝ))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 240 * ((Real.log (4 * (X : ℝ))) ^ 2 * (T + (R : ℝ))) := by ring
        _ ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (R : ℝ)) := by
            have : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 2 * (T + (R : ℝ)) := by positivity
            linarith
  have henergy_A :
      (∑ idx : Fin (4 * M), ‖genCellAlphaVec σ X M I f η idx‖ ^ 2) ≤ E_f * (M : ℝ) ^ (1 - 4 * σ) := by
    have hbij_I :
        (∑ idx : Fin (4 * M), ‖genCellAlphaVec σ X M I f η idx‖ ^ 2) ≤
          (M : ℝ) ^ (-(4 * σ)) * ∑ a ∈ I, (f a) ^ 2 := by
      trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (4 * M) => (idx : ℕ) + 1 ∈ I),
        (M : ℝ) ^ (-(4 * σ)) * (f ((idx : ℕ) + 1)) ^ 2)
      · rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun idx _ => ?_
        unfold genCellAlphaVec
        by_cases hmem : (idx : ℕ) + 1 ∈ I
        · obtain ⟨ha_lo, _⟩ := Finset.mem_Ico.mp (hI_sub hmem)
          have ha1 : 1 ≤ (idx : ℕ) + 1 := Nat.succ_pos _
          simp only [hmem, ↓reduceIte]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
          have hrp : ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2 ≤ (M : ℝ) ^ (-(4 * σ)) := by
            have h1 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) ≤
                (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ha1) (by linarith)
            have h2 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) ≤ (M : ℝ) ^ (-(2 * σ)) :=
              Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr ha_lo) (by linarith)
            have hsq := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
            rwa [← Real.rpow_natCast ((M : ℝ) ^ (-(2 * σ))) 2, ← Real.rpow_mul hM_pos.le,
              show -(2 * σ) * ((2 : ℕ) : ℝ) = -(4 * σ) by push_cast; ring] at hsq
          calc (f ((idx : ℕ) + 1)) ^ 2 * ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2
              ≤ (f ((idx : ℕ) + 1)) ^ 2 * (M : ℝ) ^ (-(4 * σ)) :=
                mul_le_mul_of_nonneg_left hrp (sq_nonneg _)
            _ = _ := mul_comm _ _
        · simp only [hmem, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; exact le_rfl
      · rw [← Finset.mul_sum]
        refine le_of_eq (congrArg ((M : ℝ) ^ (-(4 * σ)) * ·) ?_)
        refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun a => if h : a - 1 < 4 * M then ⟨a - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro a ha
          obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI_sub ha)
          have ha1 : 1 ≤ a := le_trans hM1 ha_lo
          have hlt : a - 1 < 4 * M := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos hlt]; rw [Nat.sub_add_cancel ha1]; exact ha
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < 4 * M := by have := idx.isLt; omega
          simp only [dif_pos hlt]; ext; dsimp only; omega
        · intro a ha
          obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI_sub ha)
          have ha1 : 1 ≤ a := le_trans hM1 ha_lo
          have hlt : a - 1 < 4 * M := by omega
          simp only [dif_pos hlt]; exact Nat.sub_add_cancel ha1
        · intro _ _; rfl
    calc (∑ idx : Fin (4 * M), ‖genCellAlphaVec σ X M I f η idx‖ ^ 2)
        ≤ (M : ℝ) ^ (-(4 * σ)) * (E_f * (M : ℝ)) :=
          hbij_I.trans (mul_le_mul_of_nonneg_left hEf (Real.rpow_nonneg hM_pos.le _))
      _ = E_f * ((M : ℝ) * (M : ℝ) ^ (-(4 * σ))) := by ring
      _ = E_f * (M : ℝ) ^ (1 - 4 * σ) := by
          congr 1
          rw [show (1 : ℝ) - 4 * σ = 1 + -(4 * σ) by ring, Real.rpow_add hM_pos, Real.rpow_one]
  have henergy_B :
      (∑ idx : Fin (2 * L), ‖genCellBetaVec σ X L J g η idx‖ ^ 2) ≤ E_g * (L : ℝ) ^ (1 - 4 * σ) := by
    have hbij_J :
        (∑ idx : Fin (2 * L), ‖genCellBetaVec σ X L J g η idx‖ ^ 2) ≤
          (L : ℝ) ^ (-(4 * σ)) * ∑ b ∈ J, (g b) ^ 2 := by
      trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * L) => (idx : ℕ) + 1 ∈ J),
        (L : ℝ) ^ (-(4 * σ)) * (g ((idx : ℕ) + 1)) ^ 2)
      · rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun idx _ => ?_
        unfold genCellBetaVec
        by_cases hmem : (idx : ℕ) + 1 ∈ J
        · obtain ⟨hb_lo, _⟩ := Finset.mem_Ico.mp (hJ_sub hmem)
          have hb1 : 1 ≤ (idx : ℕ) + 1 := Nat.succ_pos _
          simp only [hmem, ↓reduceIte]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
          have hrp : ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2 ≤ (L : ℝ) ^ (-(4 * σ)) := by
            have h1 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X)) ≤
                (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hb1) (by linarith)
            have h2 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ)) ≤ (L : ℝ) ^ (-(2 * σ)) :=
              Real.rpow_le_rpow_of_nonpos hL_pos (Nat.cast_le.mpr hb_lo) (by linarith)
            have hsq := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
            rwa [← Real.rpow_natCast ((L : ℝ) ^ (-(2 * σ))) 2, ← Real.rpow_mul hL_pos.le,
              show -(2 * σ) * ((2 : ℕ) : ℝ) = -(4 * σ) by push_cast; ring] at hsq
          calc (g ((idx : ℕ) + 1)) ^ 2 * ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(2 * σ + c_X))) ^ 2
              ≤ (g ((idx : ℕ) + 1)) ^ 2 * (L : ℝ) ^ (-(4 * σ)) :=
                mul_le_mul_of_nonneg_left hrp (sq_nonneg _)
            _ = _ := mul_comm _ _
        · simp only [hmem, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; exact le_rfl
      · rw [← Finset.mul_sum]
        refine le_of_eq (congrArg ((L : ℝ) ^ (-(4 * σ)) * ·) ?_)
        refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun b => if h : b - 1 < 2 * L then ⟨b - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro b hb
          obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hJ_sub hb)
          have hb1 : 1 ≤ b := le_trans hL1 hb_lo
          have hlt : b - 1 < 2 * L := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos hlt]; rw [Nat.sub_add_cancel hb1]; exact hb
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < 2 * L := by have := idx.isLt; omega
          simp only [dif_pos hlt]; ext; dsimp only; omega
        · intro b hb
          obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hJ_sub hb)
          have hb1 : 1 ≤ b := le_trans hL1 hb_lo
          have hlt : b - 1 < 2 * L := by omega
          simp only [dif_pos hlt]; exact Nat.sub_add_cancel hb1
        · intro _ _; rfl
    calc (∑ idx : Fin (2 * L), ‖genCellBetaVec σ X L J g η idx‖ ^ 2)
        ≤ (L : ℝ) ^ (-(4 * σ)) * (E_g * (L : ℝ)) :=
          hbij_J.trans (mul_le_mul_of_nonneg_left hEg (Real.rpow_nonneg hL_pos.le _))
      _ = E_g * ((L : ℝ) * (L : ℝ) ^ (-(4 * σ))) := by ring
      _ = E_g * (L : ℝ) ^ (1 - 4 * σ) := by
          congr 1
          rw [show (1 : ℝ) - 4 * σ = 1 + -(4 * σ) by ring, Real.rpow_add hL_pos, Real.rpow_one]
  have hmv_A :
      (∑ ω ∈ S, ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ ^ 2) ≤
        256 * E_f * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (M : ℝ)) * (M : ℝ) ^ (1 - 4 * σ) := by
    refine (_root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le (4 * M) (by omega)
      (genCellAlphaVec σ X M I f η) (by positivity : 0 ≤ 2 * T) hsep hdiam).trans ?_
    calc _ ≤ (256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (M : ℝ))) *
              (E_f * (M : ℝ) ^ (1 - 4 * σ)) :=
          mul_le_mul (hwin_le le_rfl hM1 hM_le2X) henergy_A
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hmv_B :
      (∑ ω ∈ S, ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ ^ 2) ≤
        256 * E_g * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (L : ℝ)) * (L : ℝ) ^ (1 - 4 * σ) := by
    refine (_root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le (2 * L) (by omega)
      (genCellBetaVec σ X L J g η) (by positivity : 0 ≤ 2 * T) hsep hdiam).trans ?_
    calc _ ≤ (256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (L : ℝ))) *
              (E_g * (L : ℝ) ^ (1 - 4 * σ)) :=
          mul_le_mul (hwin_le (by omega) hL1 hL_le2X) henergy_B
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hML_14 : (M : ℝ) ^ (1 - 4 * σ) * (L : ℝ) ^ (1 - 4 * σ) ≤ 8 * (X : ℝ) ^ (1 - 4 * σ) := by
    rw [← Real.mul_rpow hM_pos.le hL_pos.le]
    have hML_lo : (X : ℝ) / 8 ≤ (M : ℝ) * (L : ℝ) := by
      have : X ≤ 8 * M * L := h8ML_gt.le
      have hr : (X : ℝ) ≤ 8 * (M : ℝ) * (L : ℝ) := by exact_mod_cast this
      linarith
    have hML_hi : (M : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) := by
      have : M * L ≤ 2 * X := hML_lt.le
      exact_mod_cast this
    rcases le_or_gt 0 (1 - 4 * σ) with hexp | hexp
    · calc ((M : ℝ) * (L : ℝ)) ^ (1 - 4 * σ)
          ≤ (2 * (X : ℝ)) ^ (1 - 4 * σ) := Real.rpow_le_rpow (by positivity) hML_hi hexp
        _ = (2 : ℝ) ^ (1 - 4 * σ) * (X : ℝ) ^ (1 - 4 * σ) := Real.mul_rpow zero_le_two hX_pos.le
        _ ≤ 8 * (X : ℝ) ^ (1 - 4 * σ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
            have : (2 : ℝ) ^ (1 - 4 * σ) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
            linarith
    · calc ((M : ℝ) * (L : ℝ)) ^ (1 - 4 * σ)
          ≤ ((X : ℝ) / 8) ^ (1 - 4 * σ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hML_lo hexp.le
        _ = (8 : ℝ) ^ (4 * σ - 1) * (X : ℝ) ^ (1 - 4 * σ) := by
            rw [Real.div_rpow hX_pos.le (by norm_num), div_eq_mul_inv, mul_comm,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
            congr 2; ring
        _ ≤ 8 * (X : ℝ) ^ (1 - 4 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 8))
              (Real.rpow_nonneg hX_pos.le _)
  have hTML_le : (T + (M : ℝ)) * (T + (L : ℝ)) ≤ 2 * (X : ℝ) * B_amp ^ 2 := by
    have hML_hi : (M : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) := by
      have : M * L ≤ 2 * X := hML_lt.le
      exact_mod_cast this
    have hM_le_L : (M : ℝ) ≤ 2 * (X : ℝ) / (L : ℝ) := (le_div_iff₀ hL_pos).mpr (by linarith)
    have hL_le_M : (L : ℝ) ≤ 2 * (X : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
    have ha_nn : 0 ≤ T / Real.sqrt (X : ℝ) := by positivity
    have hb_nn : 0 ≤ Real.sqrt (T / (M : ℝ)) := Real.sqrt_nonneg _
    have hc_nn : 0 ≤ Real.sqrt (T / (L : ℝ)) := Real.sqrt_nonneg _
    have hsqX : (T / Real.sqrt (X : ℝ)) ^ 2 * (X : ℝ) = T ^ 2 := by
      rw [div_pow, Real.sq_sqrt hX_pos.le, div_mul_cancel₀ _ hX_pos.ne']
    have hsqM : (Real.sqrt (T / (M : ℝ))) ^ 2 * (X : ℝ) = T * (X : ℝ) / (M : ℝ) := by
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    have hsqL : (Real.sqrt (T / (L : ℝ))) ^ 2 * (X : ℝ) = T * (X : ℝ) / (L : ℝ) := by
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    have hsum_sq :
        (T / Real.sqrt (X : ℝ)) ^ 2 + (Real.sqrt (T / (M : ℝ))) ^ 2 +
          (Real.sqrt (T / (L : ℝ))) ^ 2 + 1 ≤ B_amp ^ 2 := by
      set u := T / Real.sqrt (X : ℝ)
      set v := Real.sqrt (T / (M : ℝ))
      set w := Real.sqrt (T / (L : ℝ))
      have hexp_B : B_amp ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 + 1 +
          2 * (u * v + u * w + v * w + u + v + w) := by dsimp only [B_amp, u, v, w]; ring
      have huv := mul_nonneg ha_nn hb_nn
      have huw := mul_nonneg ha_nn hc_nn
      have hvw := mul_nonneg hb_nn hc_nn
      linarith only [hexp_B, ha_nn, hb_nn, hc_nn, huv, huw, hvw]
    have hmul2X := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 2 * (X : ℝ))
    have hexp2X :
        2 * (X : ℝ) * ((T / Real.sqrt (X : ℝ)) ^ 2 + (Real.sqrt (T / (M : ℝ))) ^ 2 +
          (Real.sqrt (T / (L : ℝ))) ^ 2 + 1) =
        2 * T ^ 2 + 2 * (T * (X : ℝ) / (M : ℝ)) + 2 * (T * (X : ℝ) / (L : ℝ)) + 2 * (X : ℝ) := by
      linarith [hsqX, hsqM, hsqL]
    rw [hexp2X] at hmul2X
    have hTM : T * (M : ℝ) ≤ 2 * (T * (X : ℝ) / (L : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hM_le_L (by positivity : 0 ≤ T)
      linarith [show T * (2 * (X : ℝ) / (L : ℝ)) = 2 * (T * (X : ℝ) / (L : ℝ)) by ring]
    have hTL : T * (L : ℝ) ≤ 2 * (T * (X : ℝ) / (M : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hL_le_M (by positivity : 0 ≤ T)
      linarith [show T * (2 * (X : ℝ) / (M : ℝ)) = 2 * (T * (X : ℝ) / (M : ℝ)) by ring]
    have hexp_TML : (T + (M : ℝ)) * (T + (L : ℝ)) =
        T ^ 2 + T * (M : ℝ) + T * (L : ℝ) + (M : ℝ) * (L : ℝ) := by ring
    have hT2_nn : 0 ≤ T ^ 2 := sq_nonneg T
    linarith only [hexp_TML, hmul2X, hTM, hTL, hML_hi, hT2_nn]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun ω => ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖)
    (fun ω => ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖)
  have hX_sq_id : (X : ℝ) ^ (1 - 4 * σ) * (X : ℝ) = ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hX_pos.le,
      show (1 - 2 * σ) * ((2 : ℕ) : ℝ) = (1 - 4 * σ) + 1 by push_cast; ring,
      Real.rpow_add hX_pos, Real.rpow_one]
  have hE_sq : (Real.sqrt (E_f * E_g)) ^ 2 = E_f * E_g :=
    Real.sq_sqrt (mul_nonneg hEf0 hEg0)
  have hsq_final :
      (∑ ω ∈ S,
          ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖) ^ 2 ≤
        (1024 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 - 2 * σ) * B_amp) ^ 2 := by
    calc (∑ ω ∈ S,
            ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖) ^ 2
        ≤ (256 * E_f * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (M : ℝ)) * (M : ℝ) ^ (1 - 4 * σ)) *
            (256 * E_g * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (L : ℝ)) * (L : ℝ) ^ (1 - 4 * σ)) :=
          hcs.trans (mul_le_mul hmv_A hmv_B
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = (65536 * (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 4) *
            (((T + (M : ℝ)) * (T + (L : ℝ))) * ((M : ℝ) ^ (1 - 4 * σ) * (L : ℝ) ^ (1 - 4 * σ))) := by ring
      _ ≤ (65536 * (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 4) *
            ((2 * (X : ℝ) * B_amp ^ 2) * (8 * (X : ℝ) ^ (1 - 4 * σ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hTML_le hML_14 (by positivity) (by positivity))
            (by positivity)
      _ = 1048576 * (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 4 *
            ((X : ℝ) ^ (1 - 4 * σ) * (X : ℝ)) * B_amp ^ 2 := by ring
      _ = 1048576 * (Real.sqrt (E_f * E_g)) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 4 *
            ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 * B_amp ^ 2 := by
          rw [hE_sq, hX_sq_id]
      _ = (1024 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 2 *
            (X : ℝ) ^ (1 - 2 * σ) * B_amp) ^ 2 := by ring
  have hB_nn : 0 ≤ B_amp := by dsimp only [B_amp]; positivity
  exact (abs_le_of_sq_le_sq' hsq_final (by positivity)).2

/-- **Master dyadic bilinear Perron–Montgomery–Cauchy–Schwarz cell bound (`0 < σ < 1 / 2`):**
for any finite blocks `I ⊆ [M, 4 M)` (`M ≥ 1`) and `J ⊆ [L, 2 L)` (`L ≥ 1`) with real weights
`f, g : ℕ → ℝ` satisfying `∑_{a ∈ I} (f a)² ≤ E_f M`, `∑_{b ∈ J} (g b)² ≤ E_g L`,
`∑_{a ∈ I} |f a| ≤ A_f M`, and `∑_{b ∈ J} |g b| ≤ A_g L`, and any `1`-separated `S ⊆ [-T, T]`
(`T ≥ 1`, `X ≥ 16`),
`∑_{ω ∈ S} ‖∑_{(a, b) ∈ I × J, X ≤ a b < 2 X} f(a) g(b) (a b)^{-(2σ - iω)}‖ ≤ 6400 √(E_f E_g) (log(4 X))³ X^{1 - 2σ} (T / √X + √(T / M) + √(T / L) + 1) + |S| · 64 A_f A_g X^{-2σ}`. -/
theorem sum_norm_generalBilinearCell_finset_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {X M L : ℕ} (hX16 : 16 ≤ X) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L)
    (I J : Finset ℕ) (hI_sub : I ⊆ Finset.Ico M (4 * M)) (hJ_sub : J ⊆ Finset.Ico L (2 * L))
    (f g : ℕ → ℝ) {E_f E_g A_f A_g : ℝ}
    (hEf0 : 0 ≤ E_f) (hEg0 : 0 ≤ E_g) (hAf0 : 0 ≤ A_f) (hAg0 : 0 ≤ A_g)
    (hEf : (∑ a ∈ I, (f a) ^ 2) ≤ E_f * (M : ℝ))
    (hEg : (∑ b ∈ J, (g b) ^ 2) ≤ E_g * (L : ℝ))
    (hAf : (∑ a ∈ I, |f a|) ≤ A_f * (M : ℝ))
    (hAg : (∑ b ∈ J, |g b|) ≤ A_g * (L : ℝ))
    {T : ℝ} (hT1 : 1 ≤ T) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T) :
    (∑ ω ∈ S,
        ‖∑ q ∈ (I ×ˢ J).filter (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X),
            ((f q.1 * g q.2 : ℝ) : ℂ) *
              ((q.1 * q.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖) ≤
      6400 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 - 2 * σ) *
        (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) + Real.sqrt (T / (L : ℝ)) + 1) +
      (S.card : ℝ) * 64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  set P_act := (I ×ˢ J).filter (fun q => X ≤ q.1 * q.2 ∧ q.1 * q.2 < 2 * X)
  rcases P_act.eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨⟨a₀, b₀⟩, hq₀⟩ := hne
  obtain ⟨hprod₀, hlo₀, hhi₀⟩ := Finset.mem_filter.mp hq₀
  obtain ⟨ha₀, hb₀⟩ := Finset.mem_product.mp hprod₀
  obtain ⟨ha₀_lo, ha₀_hi⟩ := Finset.mem_Ico.mp (hI_sub ha₀)
  obtain ⟨hb₀_lo, hb₀_hi⟩ := Finset.mem_Ico.mp (hJ_sub hb₀)
  have hML_lt : M * L < 2 * X := lt_of_le_of_lt (Nat.mul_le_mul ha₀_lo hb₀_lo) hhi₀
  have h8ML_gt : X < 8 * M * L := by
    calc X ≤ a₀ * b₀ := hlo₀
      _ < (4 * M) * (2 * L) := Nat.mul_lt_mul'' ha₀_hi hb₀_hi
      _ = 8 * M * L := by ring
  set B_amp : ℝ := T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) + Real.sqrt (T / (L : ℝ)) + 1
  set T_P : ℝ := 4 * (X : ℝ) ^ 2
  have hTP_pos : 0 < T_P := by dsimp only [T_P]; positivity
  have hK_cont_c : Continuous (perronDiffKernelC X) := continuous_perronDiffKernelC hX16
  have hcont_η : ∀ ω : ℝ, Continuous (fun η : ℝ =>
      ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
        ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
        ‖perronDiffKernelC X η‖) := by
    intro ω
    have hcA : Continuous (fun η : ℝ =>
        _root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω) := by
      unfold _root_.RHTower.Sieve.dirPoly genCellAlphaVec
      refine continuous_finsetSum _ fun idx _ => ?_
      by_cases h : (idx : ℕ) + 1 ∈ I
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h, ↓reduceIte, zero_mul]; exact continuous_const
    have hcB : Continuous (fun η : ℝ =>
        _root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω) := by
      unfold _root_.RHTower.Sieve.dirPoly genCellBetaVec
      refine continuous_finsetSum _ fun idx _ => ?_
      by_cases h : (idx : ℕ) + 1 ∈ J
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h, ↓reduceIte, zero_mul]; exact continuous_const
    exact (hcA.norm.mul hcB.norm).mul hK_cont_c.norm
  have hsum_int :
      (∑ ω ∈ S,
          (1 / (2 * Real.pi)) *
            (∫ η in (-T_P)..T_P,
              ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
                ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
                ‖perronDiffKernelC X η‖)) ≤
        6400 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 - 2 * σ) * B_amp := by
    rw [← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum (fun ω _ => (hcont_η ω).intervalIntegrable _ _)]
    have hpt_η : ∀ η ∈ Set.Icc (-T_P) T_P,
        (∑ ω ∈ S,
            ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
              ‖perronDiffKernelC X η‖) ≤
          (1024 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 2 *
            (X : ℝ) ^ (1 - 2 * σ) * B_amp) * ‖perronDiffKernelC X η‖ := by
      intro η _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_dirPoly_prod_generalBilinearCell_le hσ0 hσ1 hX16 hM1 hL1 hML_lt h8ML_gt
          I J hI_sub hJ_sub f g hEf0 hEg0 hEf hEg hT1 S hsep hmemT η)
        (norm_nonneg _)
    have hsum_cont : Continuous (fun η : ℝ =>
        ∑ ω ∈ S,
          ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
            ‖perronDiffKernelC X η‖) :=
      continuous_finsetSum _ fun ω _ => hcont_η ω
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_P ≤ T_P)
      (hsum_cont.intervalIntegrable (-T_P) T_P)
      ((hK_cont_c.norm.const_mul _).intervalIntegrable (-T_P) T_P) hpt_η
    rw [intervalIntegral.integral_const_mul] at hm
    have hK_int : (∫ η in (-T_P)..T_P, ‖perronDiffKernelC X η‖) ≤ 36 * Real.log (4 * (X : ℝ)) :=
      integral_perronDiffKernel_le_tri hX16
    have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hB_nn : 0 ≤ B_amp := by dsimp only [B_amp]; positivity
    have hC_nn : 0 ≤ 1024 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 2 *
        (X : ℝ) ^ (1 - 2 * σ) * B_amp := by positivity
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (1 / (2 * Real.pi)) *
            (∫ η in (-T_P)..T_P,
              ∑ ω ∈ S,
                ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
                  ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
                  ‖perronDiffKernelC X η‖)
        ≤ (1 / 6) *
            ((1024 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 2 *
              (X : ℝ) ^ (1 - 2 * σ) * B_amp) * (36 * Real.log (4 * (X : ℝ)))) :=
          mul_le_mul hdiv_pi (hm.trans (mul_le_mul_of_nonneg_left hK_int hC_nn))
            (intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
              Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = 6144 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 - 2 * σ) * B_amp := by ring
      _ ≤ 6400 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 - 2 * σ) * B_amp := by
          have : 0 ≤ Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (1 - 2 * σ) * B_amp := by positivity
          linarith
  calc (∑ ω ∈ S, ‖∑ q ∈ P_act,
          ((f q.1 * g q.2 : ℝ) : ℂ) *
            ((q.1 * q.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)
      ≤ ∑ ω ∈ S,
          ((1 / (2 * Real.pi)) *
            (∫ η in (-T_P)..T_P,
              ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
                ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
                ‖perronDiffKernelC X η‖) +
            64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ))) :=
        Finset.sum_le_sum fun ω _ =>
          norm_generalBilinearCell_le_perron hσ0 hσ1 hX16 hM1 hL1 hML_lt
            I J hI_sub hJ_sub f g hAf0 hAg0 hAf hAg ω
    _ = (∑ ω ∈ S,
          (1 / (2 * Real.pi)) *
            (∫ η in (-T_P)..T_P,
              ‖_root_.RHTower.Sieve.dirPoly (4 * M) (genCellAlphaVec σ X M I f η) ω‖ *
                ‖_root_.RHTower.Sieve.dirPoly (2 * L) (genCellBetaVec σ X L J g η) ω‖ *
                ‖perronDiffKernelC X η‖)) +
        (S.card : ℝ) * (64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6400 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 - 2 * σ) * B_amp +
        (S.card : ℝ) * 64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ)) := by
        linarith only [hsum_int]


/-! ### Part 3: Three-Factor Dyadic Box Partition, Small-Box Kuzmin–Landau, and Three-Pairing Geometric-Mean Minimax -/

private def boxACell (V j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun a => 1 ≤ a ∧ a ≤ V)

private def boxDCell (V k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun d => 1 ≤ d ∧ d ≤ 32 * V)

private def allThreeFactorBoxes (V : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (Nat.log 2 (32 * V) + 1)) ×ˢ (Finset.range (Nat.log 2 (32 * V) + 1))

/-- Contribution of a single dyadic `(a, d)`-box `(j, k)` to `threeFactorSmoothZetaSheet V s X`. -/
def threeFactorBoxSheet (V X : ℕ) (s : ℂ) (jk : ℕ × ℕ) : ℂ :=
  -(∑ ad ∈ boxACell V jk.1 ×ˢ boxDCell V jk.2,
      ∑ m ∈ Finset.Ico ((X - 1) / (ad.1 * ad.2) + 1) ((2 * X - 1) / (ad.1 * ad.2) + 1),
        ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
          ((ad.1 * ad.2 * m : ℕ) : ℂ) ^ (-s))

/-- Small-box portion (`4 · 2^j · 2^k ≤ B₀`) of `threeFactorSmoothZetaSheet V s X`. -/
def threeFactorSmallBoxSheet (V B₀ X : ℕ) (s : ℂ) : ℂ :=
  ∑ jk ∈ (allThreeFactorBoxes V).filter (fun jk => 4 * 2 ^ jk.1 * 2 ^ jk.2 ≤ B₀),
    threeFactorBoxSheet V X s jk

/-- Large-box portion (`4 · 2^j · 2^k > B₀`) of `threeFactorSmoothZetaSheet V s X`. -/
def threeFactorLargeBoxSheet (V B₀ X : ℕ) (s : ℂ) : ℂ :=
  ∑ jk ∈ (allThreeFactorBoxes V).filter (fun jk => ¬(4 * 2 ^ jk.1 * 2 ^ jk.2 ≤ B₀)),
    threeFactorBoxSheet V X s jk

private lemma conj_nat_cpow_of_pos_tri {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    conj ((m : ℂ) ^ z) = (m : ℂ) ^ (conj z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmc : (m : ℂ) = ((m : ℝ) : ℂ) := (Complex.ofReal_natCast m).symm
  rw [hmc, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hm_pos.le, Complex.conj_ofReal]

private lemma norm_dirichletBlock_plain_minus_im_le
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {ω : ℝ} (hω : ω ≠ 0)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2 * N)
    (htN : 3 * |ω| ≤ 4 * Real.pi * (N : ℝ)) :
    let s : ℂ := ((sigma : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ ≤
      (6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma) := by
  intro s
  have ht : 0 < |ω| := abs_pos.mpr hω
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have habs : |ω| = -ω := abs_of_neg hneg
    have hrw : (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)) =
        ∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; dsimp only [s]; rw [habs]; push_cast; ring
    rw [hrw]
    exact _root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
      hsigma |ω| ht N M hN hNM hM htN
  · have habs : |ω| = ω := abs_of_pos hpos
    have hconj_norm :
        ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ =
          ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ))‖ := by
      rw [← Complex.norm_conj (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)), map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans hN (Finset.mem_Ico.mp hm).1
      rw [conj_nat_cpow_of_pos_tri hm1]
      congr 1; dsimp only [s]; rw [habs]
      simp only [map_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj_norm]
    exact _root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
      hsigma |ω| ht N M hN hNM hM htN

private lemma fiber_bounds_plain_tri {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X) :
    let M₁ := (X - 1) / b + 1
    let M₂ := (2 * X - 1) / b + 1
    1 ≤ M₁ ∧ M₁ ≤ M₂ ∧ M₂ ≤ 2 * M₁ ∧
      (X : ℝ) / (b : ℝ) ≤ (M₁ : ℝ) ∧ (M₁ : ℝ) ≤ 2 * (X : ℝ) / (b : ℝ) := by
  intro M₁ M₂
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hM1_ge1 : 1 ≤ M₁ := Nat.le_add_left 1 _
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM2_le_2M1 : M₂ ≤ 2 * M₁ := by
    have hdiv := Nat.div_add_mod (X - 1) b
    have hmod : (X - 1) % b < b := Nat.mod_lt (X - 1) hb1
    have hlt_div : (2 * X - 1) / b < 2 * ((X - 1) / b) + 2 := by
      rw [Nat.div_lt_iff_lt_mul hb1, add_mul, mul_assoc, mul_comm ((X - 1) / b) b]
      omega
    dsimp only [M₁, M₂]; omega
  have hdiv1 := Nat.div_add_mod (X - 1) b
  have hmod1 : (X - 1) % b < b := Nat.mod_lt (X - 1) hb1
  have hmul1 : b * M₁ = b * ((X - 1) / b) + b := by dsimp only [M₁]; ring
  have hlo_nat : X ≤ b * M₁ := by omega
  have hhi_nat : b * M₁ ≤ 2 * X := by omega
  exact ⟨hM1_ge1, hM12, hM2_le_2M1,
    (div_le_iff₀' hb_pos).mpr (by exact_mod_cast hlo_nat),
    (le_div_iff₀' hb_pos).mpr (by exact_mod_cast hhi_nat)⟩

private lemma geometric_mean_three_sqrt_min
    {A D X T : ℝ} (hA : 0 < A) (hD : 0 < D) (hX : 0 < X) (hT : 0 < T) :
    min (Real.sqrt (A * D * T / X)) (min (Real.sqrt (T / A)) (Real.sqrt (T / D))) ≤
      T ^ (1 / 2 : ℝ) * X ^ (-(1 / 6 : ℝ)) := by
  set x₁ := Real.sqrt (A * D * T / X)
  set x₂ := Real.sqrt (T / A)
  set x₃ := Real.sqrt (T / D)
  set m := min x₁ (min x₂ x₃)
  set y := T ^ (1 / 2 : ℝ) * X ^ (-(1 / 6 : ℝ))
  have hm_nn : 0 ≤ m := le_min (Real.sqrt_nonneg _) (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hm1 : m ≤ x₁ := min_le_left _ _
  have hm2 : m ≤ x₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ x₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hsq1 : m ^ 2 ≤ A * D * T / X :=
    (pow_le_pow_left₀ hm_nn hm1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hsq2 : m ^ 2 ≤ T / A :=
    (pow_le_pow_left₀ hm_nn hm2 2).trans_eq (Real.sq_sqrt (by positivity))
  have hsq3 : m ^ 2 ≤ T / D :=
    (pow_le_pow_left₀ hm_nn hm3 2).trans_eq (Real.sq_sqrt (by positivity))
  have hm6 : m ^ 6 ≤ T ^ 3 / X := by
    calc m ^ 6 = (m ^ 2 * m ^ 2) * m ^ 2 := by ring
      _ ≤ ((A * D * T / X) * (T / A)) * (T / D) :=
          mul_le_mul (mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity))
            hsq3 (sq_nonneg _) (by positivity)
      _ = T ^ 3 / X := by
          rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) hX.ne']
          ring
  have hy6 : y ^ 6 = T ^ 3 / X := by
    dsimp only [y]
    rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 2 : ℝ)) 6, ← Real.rpow_mul hT.le,
      show (1 / 2 : ℝ) * (6 : ℕ) = (3 : ℕ) by push_cast; ring, Real.rpow_natCast,
      ← Real.rpow_natCast (X ^ (-(1 / 6 : ℝ))) 6, ← Real.rpow_mul hX.le,
      show -(1 / 6 : ℝ) * (6 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one, div_eq_mul_inv]
  have h6_le : m ^ 6 ≤ y ^ 6 := by rwa [hy6]
  by_contra hgt
  have hlt : y < m := not_le.mp hgt
  have h6_gt : y ^ 6 < m ^ 6 := pow_lt_pow_left₀ hlt hy_nn (by decide : 6 ≠ 0)
  linarith

private lemma nat_log_two_2X_add_one_le {X : ℕ} (hX16 : 16 ≤ X) :
    ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ≤ 3 * Real.log (4 * (X : ℝ)) := by
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  set k := Nat.log 2 (2 * X)
  have hpow : 2 ^ k ≤ 2 * X := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ k ≤ 4 * (X : ℝ) := by
    have : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := Nat.cast_le.mpr hpow
    push_cast at this; linarith
  have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hpow_r
  rw [Real.log_pow] at hlog_pow
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  nlinarith

private lemma nat_log_two_32V_add_one_le {V X : ℕ} (hV1 : 1 ≤ V) (hVX : V ≤ X) (hX16 : 16 ≤ X) :
    ((Nat.log 2 (32 * V) + 1 : ℕ) : ℝ) ≤ 5 * Real.log (4 * (X : ℝ)) := by
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  set k := Nat.log 2 (32 * V)
  have hpow : 2 ^ k ≤ 32 * V := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ k ≤ (4 * (X : ℝ)) ^ 2 := by
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ ((32 * V : ℕ) : ℝ) := Nat.cast_le.mpr hpow
    have h2 : (V : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hVX
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    push_cast at h1; nlinarith only [h1, h2, hX16_r]
  have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hpow_r
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast at hlog_pow ⊢
  nlinarith

private lemma sum_vonMangoldt_dvd_le_log {n : ℕ} (hn1 : 1 ≤ n) (I : Finset ℕ) :
    (∑ a ∈ I.filter (fun a => a ∣ n), ArithmeticFunction.vonMangoldt a) ≤ Real.log (n : ℝ) := by
  have hsub : I.filter (fun a => a ∣ n) ⊆ n.divisors := fun a ha =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, by omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (le_of_eq ?_)
  have hconv : (∑ a ∈ n.divisors, ArithmeticFunction.vonMangoldt a) =
      ((ArithmeticFunction.vonMangoldt *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) := by
    rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, Finset.sum_map]
    refine Finset.sum_congr rfl fun a ha => ?_
    dsimp only [Function.Embedding.coeFn_mk]
    obtain ⟨ha_dvd, _⟩ := Nat.mem_divisors.mp ha
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd hn1
    have hq_ne : n / a ≠ 0 := Nat.ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd hn1 ha_dvd) ha_pos)
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  rw [hconv, ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]

private lemma sum_norm_dyadicQPartition_finset_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {X M : ℕ} (hX16 : 16 ≤ X) (hM1 : 1 ≤ M)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.Ico M (4 * M))
    (f g : ℕ → ℝ) {E_f E_g A_f A_g : ℝ}
    (hEf : (∑ u ∈ I, (f u) ^ 2) ≤ E_f * (M : ℝ))
    (hAf : (∑ u ∈ I, |f u|) ≤ A_f * (M : ℝ))
    (hEg : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), (g v) ^ 2) ≤ E_g * (L : ℝ))
    (hAg : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), |g v|) ≤ A_g * (L : ℝ))
    (hEf0 : 0 ≤ E_f) (hEg0 : 0 ≤ E_g) (hAf0 : 0 ≤ A_f) (hAg0 : 0 ≤ A_g)
    {T : ℝ} (hT1 : 1 ≤ T) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T) :
    (∑ ω ∈ S,
        ‖∑ uv ∈ (I ×ˢ Finset.Ico 1 (2 * X)).filter (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
            ((f uv.1 * g uv.2 : ℝ) : ℂ) *
              ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖) ≤
      57600 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (1 - 2 * σ) *
        (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) +
          Real.sqrt ((M : ℝ) * T / (X : ℝ)) + 1) +
      (S.card : ℝ) * 192 * A_f * A_g * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega); linarith)
  let J_cell (r : ℕ) : Finset ℕ := (Finset.Ico (2 ^ r) (2 * 2 ^ r)).filter (fun v => v < 2 * X)
  let R_set : Finset ℕ := Finset.range (Nat.log 2 (2 * X) + 1)
  let cellSum (r : ℕ) (ω : ℝ) : ℂ :=
    ∑ uv ∈ (I ×ˢ J_cell r).filter (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
      ((f uv.1 * g uv.2 : ℝ) : ℂ) *
        ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
  have hdecomp : ∀ ω : ℝ,
      (∑ uv ∈ (I ×ˢ Finset.Ico 1 (2 * X)).filter (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
        ((f uv.1 * g uv.2 : ℝ) : ℂ) *
          ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))) =
      ∑ r ∈ R_set, cellSum r ω := by
    intro ω
    have hmaps : ∀ uv ∈ (I ×ˢ Finset.Ico 1 (2 * X)).filter
        (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
        Nat.log 2 uv.2 ∈ R_set := by
      rintro ⟨u, v⟩ huv
      have hv : v ∈ Finset.Ico 1 (2 * X) := (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2
      have hv_lt : v < 2 * X := (Finset.mem_Ico.mp hv).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hv_lt.le))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [cellSum]
    congr 1
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, J_cell]
    constructor
    · rintro ⟨⟨⟨hu, hv1, hv2X⟩, hlo, hhi⟩, rfl⟩
      have hv_lo : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 (by omega)
      have hv_hi : v < 2 * 2 ^ Nat.log 2 v := by
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two v
      exact ⟨⟨hu, ⟨hv_lo, hv_hi⟩, hv2X⟩, hlo, hhi⟩
    · rintro ⟨⟨hu, ⟨hv_lo, hv_hi⟩, hv2X⟩, hlo, hhi⟩
      have hv1 : 1 ≤ v := le_trans (Nat.one_le_pow r 2 zero_lt_two) hv_lo
      have hr : Nat.log 2 v = r :=
        (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
          ⟨hv_lo, by simpa [pow_succ, mul_comm] using hv_hi⟩
      exact ⟨⟨⟨hu, hv1, hv2X⟩, hlo, hhi⟩, hr⟩
  set B_Q : ℝ :=
    T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) + Real.sqrt ((M : ℝ) * T / (X : ℝ)) + 1
  have hBQ_nn : 0 ≤ B_Q := by dsimp only [B_Q]; positivity
  have hr_bound : ∀ r ∈ R_set,
      (∑ ω ∈ S, ‖cellSum r ω‖) ≤
        19200 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
          (X : ℝ) ^ (1 - 2 * σ) * B_Q +
        (S.card : ℝ) * 64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ)) := by
    intro r _
    set L : ℕ := 2 ^ r
    have hL1 : 1 ≤ L := Nat.one_le_pow r 2 zero_lt_two
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    set P_r := (I ×ˢ J_cell r).filter (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X)
    rcases P_r.eq_empty_or_nonempty with hemp | ⟨⟨u₀, v₀⟩, huv₀⟩
    · have hz : ∀ ω : ℝ, cellSum r ω = 0 := fun ω => by
        dsimp only [cellSum]; change (∑ uv ∈ P_r, _) = 0; rw [hemp, Finset.sum_empty]
      simp only [hz, norm_zero, Finset.sum_const_zero]
      positivity
    · obtain ⟨hprod₀, hlo₀, _⟩ := Finset.mem_filter.mp huv₀
      obtain ⟨hu₀, hv₀⟩ := Finset.mem_product.mp hprod₀
      obtain ⟨_, hu₀_hi⟩ := Finset.mem_Ico.mp (hI_sub hu₀)
      obtain ⟨hv₀_ico, hv₀_2X⟩ := Finset.mem_filter.mp hv₀
      obtain ⟨hv₀_L, hv₀_2L⟩ := Finset.mem_Ico.mp hv₀_ico
      have hL_2X : L < 2 * X := lt_of_le_of_lt hv₀_L hv₀_2X
      have hX_le_8ML : (X : ℝ) ≤ 8 * (M : ℝ) * (L : ℝ) := by
        have hnat : X < 8 * M * L := by
          calc X ≤ u₀ * v₀ := hlo₀
            _ < (4 * M) * (2 * L) := Nat.mul_lt_mul'' hu₀_hi hv₀_2L
            _ = 8 * M * L := by ring
        exact_mod_cast hnat.le
      have hsqrt_L : Real.sqrt (T / (L : ℝ)) ≤ 3 * Real.sqrt ((M : ℝ) * T / (X : ℝ)) := by
        have hrat : T / (L : ℝ) ≤ 9 * ((M : ℝ) * T / (X : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hL_pos hX_pos]
          nlinarith
        calc Real.sqrt (T / (L : ℝ))
            ≤ Real.sqrt (9 * ((M : ℝ) * T / (X : ℝ))) := Real.sqrt_le_sqrt hrat
          _ = 3 * Real.sqrt ((M : ℝ) * T / (X : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
                rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hcell := sum_norm_generalBilinearCell_finset_le hσ0 hσ1 hX16 hM1 hL1
        I (J_cell r) hI_sub (Finset.filter_subset _ _) f g hEf0 hEg0 hAf0 hAg0
        hEf (hEg hL1 hL_2X) hAf (hAg hL1 hL_2X) hT1 S hsep hmemT
      have hamp_le :
          T / Real.sqrt (X : ℝ) + Real.sqrt (T / (M : ℝ)) + Real.sqrt (T / (L : ℝ)) + 1 ≤
            3 * B_Q := by
        dsimp only [B_Q]
        have h1 : 0 ≤ T / Real.sqrt (X : ℝ) := by positivity
        have h2 : 0 ≤ Real.sqrt (T / (M : ℝ)) := Real.sqrt_nonneg _
        linarith
      refine hcell.trans ?_
      have hC_nn : 0 ≤ 6400 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
          (X : ℝ) ^ (1 - 2 * σ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hamp_le hC_nn
      linarith
  have hR_card : (R_set.card : ℝ) ≤ 3 * Real.log (4 * (X : ℝ)) := by
    dsimp only [R_set]
    rw [Finset.card_range]
    exact nat_log_two_2X_add_one_le hX16
  calc (∑ ω ∈ S,
          ‖∑ uv ∈ (I ×ˢ Finset.Ico 1 (2 * X)).filter
                (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
              ((f uv.1 * g uv.2 : ℝ) : ℂ) *
                ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)
      ≤ ∑ ω ∈ S, ∑ r ∈ R_set, ‖cellSum r ω‖ :=
        Finset.sum_le_sum fun ω _ => by rw [hdecomp ω]; exact norm_sum_le _ _
    _ = ∑ r ∈ R_set, ∑ ω ∈ S, ‖cellSum r ω‖ := Finset.sum_comm
    _ ≤ (R_set.card : ℝ) *
          (19200 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 - 2 * σ) * B_Q +
          (S.card : ℝ) * 64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ))) := by
        refine (Finset.sum_le_sum hr_bound).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * Real.log (4 * (X : ℝ))) *
          (19200 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 - 2 * σ) * B_Q +
          (S.card : ℝ) * 64 * A_f * A_g * (X : ℝ) ^ (-(2 * σ))) :=
        mul_le_mul_of_nonneg_right hR_card (by positivity)
    _ = 57600 * Real.sqrt (E_f * E_g) * (Real.log (4 * (X : ℝ))) ^ 4 *
          (X : ℝ) ^ (1 - 2 * σ) * B_Q +
        (S.card : ℝ) * 192 * A_f * A_g * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by ring

private lemma threeFactorBoxSheet_neg_eq_sum_triples
    {V X : ℕ} (hX1 : 1 ≤ X) (s : ℂ) (j k : ℕ) :
    -threeFactorBoxSheet V X s (j, k) =
      ∑ adm ∈ ((boxACell V j ×ˢ boxDCell V k) ×ˢ Finset.Ico 1 (2 * X)).filter
          (fun adm => X ≤ adm.1.1 * adm.1.2 * adm.2 ∧ adm.1.1 * adm.1.2 * adm.2 < 2 * X),
        ((ArithmeticFunction.vonMangoldt adm.1.1 * jetClearedMoebius V adm.1.2 : ℝ) : ℂ) *
          ((adm.1.1 * adm.1.2 * adm.2 : ℕ) : ℂ) ^ (-s) := by
  unfold threeFactorBoxSheet
  dsimp only
  rw [neg_neg, Finset.sum_filter,
    Finset.sum_product (s := boxACell V j ×ˢ boxDCell V k) (t := Finset.Ico 1 (2 * X))]
  refine Finset.sum_congr rfl fun ⟨a, d⟩ had => ?_
  dsimp only
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
  have ha1 : 1 ≤ a := (Finset.mem_filter.mp ha).2.1
  have hd1 : 1 ≤ d := (Finset.mem_filter.mp hd).2.1
  have hb1 : 1 ≤ a * d := Nat.mul_pos ha1 hd1
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_Ico, Finset.mem_filter]
  constructor
  · rintro ⟨hm_lo, hm_hi⟩
    have hlt1 : X - 1 < m * (a * d) := (Nat.div_lt_iff_lt_mul hb1).mp (by omega)
    have hle2 : m * (a * d) ≤ 2 * X - 1 := (Nat.le_div_iff_mul_le hb1).mp (by omega)
    rw [mul_comm] at hlt1 hle2
    have hX_bm : X ≤ a * d * m := by omega
    have hbm_2X : a * d * m < 2 * X := by omega
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | _
      · rw [mul_zero] at hX_bm; omega
      · omega
    have hm_2X : m < 2 * X := lt_of_le_of_lt (Nat.le_mul_of_pos_left m hb1) hbm_2X
    exact ⟨⟨hm1, hm_2X⟩, hX_bm, hbm_2X⟩
  · rintro ⟨⟨_, _⟩, hX_bm, hbm_2X⟩
    have hlt1 : (X - 1) / (a * d) < m :=
      (Nat.div_lt_iff_lt_mul hb1).mpr (by rw [mul_comm]; omega)
    have hle2 : m ≤ (2 * X - 1) / (a * d) :=
      (Nat.le_div_iff_mul_le hb1).mpr (by rw [mul_comm]; omega)
    omega

private lemma sum_triples_eq_bilinear_prod
    {X : ℕ} (V j k : ℕ) (s : ℂ) :
    (∑ adm ∈ ((boxACell V j ×ˢ boxDCell V k) ×ˢ Finset.Ico 1 (2 * X)).filter
        (fun adm => X ≤ adm.1.1 * adm.1.2 * adm.2 ∧ adm.1.1 * adm.1.2 * adm.2 < 2 * X),
      ((ArithmeticFunction.vonMangoldt adm.1.1 * jetClearedMoebius V adm.1.2 : ℝ) : ℂ) *
        ((adm.1.1 * adm.1.2 * adm.2 : ℕ) : ℂ) ^ (-s)) =
    ∑ uv ∈ (((Finset.Ico (2 ^ j * 2 ^ k) (4 * (2 ^ j * 2 ^ k))).filter (fun u => u < 2 * X)) ×ˢ
        Finset.Ico 1 (2 * X)).filter
        (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
      (((∑ ad ∈ (boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = uv.1),
          ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2) * (1 : ℝ) : ℝ) : ℂ) *
        ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-s) := by
  set T_set := ((boxACell V j ×ˢ boxDCell V k) ×ˢ Finset.Ico 1 (2 * X)).filter
    (fun adm => X ≤ adm.1.1 * adm.1.2 * adm.2 ∧ adm.1.1 * adm.1.2 * adm.2 < 2 * X)
  set P_set := (((Finset.Ico (2 ^ j * 2 ^ k) (4 * (2 ^ j * 2 ^ k))).filter (fun u => u < 2 * X)) ×ˢ
    Finset.Ico 1 (2 * X)).filter
    (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X)
  have hmaps : ∀ adm ∈ T_set, (adm.1.1 * adm.1.2, adm.2) ∈ P_set := by
    rintro ⟨⟨a, d⟩, m⟩ hadm
    obtain ⟨hprod, hlo, hhi⟩ := Finset.mem_filter.mp hadm
    obtain ⟨had, hm⟩ := Finset.mem_product.mp hprod
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have had_lo : 2 ^ j * 2 ^ k ≤ a * d := Nat.mul_le_mul ha_lo hd_lo
    have had_hi : a * d < 4 * (2 ^ j * 2 ^ k) := by
      calc a * d < (2 * 2 ^ j) * (2 * 2 ^ k) := Nat.mul_lt_mul'' ha_hi hd_hi
        _ = 4 * (2 ^ j * 2 ^ k) := by ring
    have had_2X : a * d < 2 * X := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hm1) hhi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨had_lo, had_hi⟩, had_2X⟩, hm⟩,
        hlo, hhi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl ?_
  intro um hum
  rcases um with ⟨u, m⟩
  obtain ⟨hprod_um, hlo_um, hhi_um⟩ := Finset.mem_filter.mp hum
  obtain ⟨_, hm_ico⟩ := Finset.mem_product.mp hprod_um
  dsimp only
  rw [mul_one, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun adm => adm.1) (fun ad => (ad, m)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, d⟩, m'⟩ hmem
    obtain ⟨hadm_T, heq_pair⟩ := Finset.mem_filter.mp hmem
    have had := (Finset.mem_product.mp (Finset.mem_filter.mp hadm_T).1).1
    exact Finset.mem_filter.mpr ⟨had, (Prod.mk.inj heq_pair).1⟩
  · rintro ⟨a, d⟩ had
    obtain ⟨had_box, hprod_u⟩ := Finset.mem_filter.mp had
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨had_box, hm_ico⟩, ?_, ?_⟩, Prod.ext hprod_u rfl⟩
    · dsimp only; rwa [hprod_u]
    · dsimp only; rwa [hprod_u]
  · rintro ⟨⟨a, d⟩, m'⟩ hmem
    have heq := (Prod.mk.inj (Finset.mem_filter.mp hmem).2).2
    dsimp only at heq ⊢; subst heq; rfl
  · rintro ⟨a, d⟩ _; rfl
  · rintro ⟨⟨a, d⟩, m'⟩ hmem
    obtain ⟨hprod_u, hm_eq⟩ := Prod.mk.inj (Finset.mem_filter.mp hmem).2
    dsimp only at hprod_u hm_eq ⊢
    rw [hprod_u, hm_eq]

private lemma sum_triples_eq_bilinear_factor
    {X : ℕ} (I_left I_mid : Finset ℕ)
    (hleft1 : ∀ u ∈ I_left, 1 ≤ u) (hmid1 : ∀ y ∈ I_mid, 1 ≤ y)
    (w_left w_mid : ℕ → ℝ) (s : ℂ) :
    (∑ uym ∈ ((I_left ×ˢ I_mid) ×ˢ Finset.Ico 1 (2 * X)).filter
        (fun uym => X ≤ uym.1.1 * uym.1.2 * uym.2 ∧ uym.1.1 * uym.1.2 * uym.2 < 2 * X),
      ((w_left uym.1.1 * w_mid uym.1.2 : ℝ) : ℂ) *
        ((uym.1.1 * uym.1.2 * uym.2 : ℕ) : ℂ) ^ (-s)) =
    ∑ uv ∈ (I_left ×ˢ Finset.Ico 1 (2 * X)).filter
        (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
      ((w_left uv.1 * (∑ y ∈ I_mid.filter (fun y => y ∣ uv.2), w_mid y) : ℝ) : ℂ) *
        ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-s) := by
  set T_set := ((I_left ×ˢ I_mid) ×ˢ Finset.Ico 1 (2 * X)).filter
    (fun uym => X ≤ uym.1.1 * uym.1.2 * uym.2 ∧ uym.1.1 * uym.1.2 * uym.2 < 2 * X)
  set P_set := (I_left ×ˢ Finset.Ico 1 (2 * X)).filter
    (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X)
  have hmaps : ∀ uym ∈ T_set, (uym.1.1, uym.1.2 * uym.2) ∈ P_set := by
    rintro ⟨⟨u, y⟩, m⟩ huym
    obtain ⟨hprod, hlo, hhi⟩ := Finset.mem_filter.mp huym
    obtain ⟨huy, hm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hu, hy⟩ := Finset.mem_product.mp huy
    have hu1 : 1 ≤ u := hleft1 u hu
    have hy1 : 1 ≤ y := hmid1 y hy
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hym1 : 1 ≤ y * m := Nat.mul_pos hy1 hm1
    have hym_2X : y * m < 2 * X := by
      have : u * (y * m) < 2 * X := by rwa [← mul_assoc]
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hu1) this
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_Ico.mpr ⟨hym1, hym_2X⟩⟩, ?_, ?_⟩
    · dsimp only; rwa [← mul_assoc]
    · dsimp only; rwa [← mul_assoc]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
  obtain ⟨hprod_uv, hlo_uv, hhi_uv⟩ := Finset.mem_filter.mp huv
  obtain ⟨hu_mem, hv_ico⟩ := Finset.mem_product.mp hprod_uv
  obtain ⟨hv1, hv_2X⟩ := Finset.mem_Ico.mp hv_ico
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun uym => uym.1.2) (fun y => ((u, y), v / y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨u', y⟩, m⟩ hmem
    obtain ⟨huym_T, heq_pair⟩ := Finset.mem_filter.mp hmem
    have hy : y ∈ I_mid := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp huym_T).1).1).2
    have hprod_v : y * m = v := (Prod.mk.inj heq_pair).2
    exact Finset.mem_filter.mpr ⟨hy, ⟨m, hprod_v.symm⟩⟩
  · intro y hy
    obtain ⟨hy_mid, hy_dvd⟩ := Finset.mem_filter.mp hy
    have hy1 : 1 ≤ y := hmid1 y hy_mid
    have hmul_div : y * (v / y) = v := Nat.mul_div_cancel' hy_dvd
    have hq1 : 1 ≤ v / y := Nat.div_pos (Nat.le_of_dvd hv1 hy_dvd) hy1
    have hq_2X : v / y < 2 * X := lt_of_le_of_lt (Nat.div_le_self v y) hv_2X
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hy_mid⟩,
        Finset.mem_Ico.mpr ⟨hq1, hq_2X⟩⟩, ?_, ?_⟩, Prod.ext rfl hmul_div⟩
    · dsimp only; rw [mul_assoc, hmul_div]; exact hlo_uv
    · dsimp only; rw [mul_assoc, hmul_div]; exact hhi_uv
  · rintro ⟨⟨u', y⟩, m⟩ hmem
    obtain ⟨huym_T, heq_pair⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hu_eq, hprod_v⟩ := Prod.mk.inj heq_pair
    dsimp only at hu_eq hprod_v ⊢
    have hy : y ∈ I_mid := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp huym_T).1).1).2
    have hy1 : 1 ≤ y := hmid1 y hy
    subst hu_eq; subst hprod_v
    rw [Nat.mul_div_right m hy1]
  · intro y _; rfl
  · rintro ⟨⟨u', y⟩, m⟩ hmem
    obtain ⟨hu_eq, hprod_v⟩ := Prod.mk.inj (Finset.mem_filter.mp hmem).2
    dsimp only at hu_eq hprod_v ⊢
    rw [hu_eq, mul_assoc, hprod_v]

private lemma sqrt_le_add_one_tri {z : ℝ} (hz : 0 ≤ z) : Real.sqrt z ≤ z + 1 := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ z + 1)]
  exact Real.sqrt_le_sqrt (by nlinarith only [hz, sq_nonneg z])

private lemma sum_norm_largeThreeFactorBox_pairing1_le
    {σ C_BV : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hC_BV1 : 1 ≤ C_BV)
    {V B₀ X : ℕ} (hX16 : 16 ≤ X) (hB0_1 : 1 ≤ B₀)
    (hC_BV : ∀ d : ℕ, |jetClearedMoebius V d| ≤ C_BV)
    {T_hi : ℝ} (hThi1 : 1 ≤ T_hi) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T_hi)
    {j k : ℕ} (hlarge : ¬(4 * 2 ^ j * 2 ^ k ≤ B₀)) :
    (∑ ω ∈ S,
        ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
      1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ) *
        ((T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1) +
          Real.sqrt (((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * T_hi / (X : ℝ))) +
      (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hB0_pos : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.mpr hB0_1
  have hThi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_one hThi1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by linarith
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := lt_of_lt_of_le zero_lt_one hlog4X_ge1
  set A : ℕ := 2 ^ j
  set D : ℕ := 2 ^ k
  have hA1 : 1 ≤ A := Nat.one_le_pow j 2 zero_lt_two
  have hD1 : 1 ≤ D := Nat.one_le_pow k 2 zero_lt_two
  let I₁ := (Finset.Ico (A * D) (4 * (A * D))).filter (fun u => u < 2 * X)
  let f₁ : ℕ → ℝ := fun u =>
    ∑ ad ∈ (boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = u),
      ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2
  have hf₁_pt : ∀ u ∈ I₁, |f₁ u| ≤ C_BV * Real.log (4 * (X : ℝ)) := by
    intro u hu
    obtain ⟨hu_ico, hu_2X⟩ := Finset.mem_filter.mp hu
    have hu1 : 1 ≤ u := le_trans (Nat.mul_pos hA1 hD1) (Finset.mem_Ico.mp hu_ico).1
    have hinj_a :
        (∑ ad ∈ (boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = u),
            ArithmeticFunction.vonMangoldt ad.1) ≤
          ∑ a ∈ (boxACell V j).filter (fun a => a ∣ u), ArithmeticFunction.vonMangoldt a := by
      have hmaps : ∀ ad ∈ (boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = u),
          ad.1 ∈ (boxACell V j).filter (fun a => a ∣ u) := fun ad had =>
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp had).1).1,
          ⟨ad.2, (Finset.mem_filter.mp had).2.symm⟩⟩
      have hinj : Set.InjOn Prod.fst
          ((((boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = u) :
            Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
        rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
        dsimp only at heq
        subst heq
        have hp₁ := (Finset.mem_filter.mp h₁).2
        have hp₂ := (Finset.mem_filter.mp h₂).2
        have ha₁ : 1 ≤ a₁ :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).2.1
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha₁ (hp₁.trans hp₂.symm))
      rw [← Finset.sum_image (f := ArithmeticFunction.vonMangoldt) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    calc |f₁ u|
        ≤ ∑ ad ∈ (boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = u),
            ArithmeticFunction.vonMangoldt ad.1 * C_BV := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ad _ => ?_)
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_mul_of_nonneg_left (hC_BV ad.2) ArithmeticFunction.vonMangoldt_nonneg
      _ = C_BV * ∑ ad ∈ (boxACell V j ×ˢ boxDCell V k).filter (fun ad => ad.1 * ad.2 = u),
            ArithmeticFunction.vonMangoldt ad.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C_BV * Real.log (u : ℝ) :=
          mul_le_mul_of_nonneg_left
            (hinj_a.trans (sum_vonMangoldt_dvd_le_log hu1 _)) (by positivity)
      _ ≤ C_BV * Real.log (4 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.mpr hu1) (by
              have hle2 : (u : ℝ) ≤ ((2 * X : ℕ) : ℝ) := Nat.cast_le.mpr hu_2X.le
              push_cast at hle2
              linarith))
            (by positivity)
  have hI1_card : (I₁.card : ℝ) ≤ 3 * ((A * D : ℕ) : ℝ) := by
    have hle : I₁.card ≤ 3 * (A * D) := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Nat.card_Ico]; omega
    exact_mod_cast hle
  have hlog_pow1 : Real.log (4 * (X : ℝ)) ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlog4X_ge1 (by omega : 1 ≤ 3)
  have hlog_pow2 : (Real.log (4 * (X : ℝ))) ^ 2 ≤ (Real.log (4 * (X : ℝ))) ^ 6 :=
    pow_le_pow_right₀ hlog4X_ge1 (by omega : 2 ≤ 6)
  have hAf1 : (∑ u ∈ I₁, |f₁ u|) ≤
      (8 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) * ((A * D : ℕ) : ℝ) := by
    calc (∑ u ∈ I₁, |f₁ u|)
        ≤ ∑ _u ∈ I₁, C_BV * Real.log (4 * (X : ℝ)) := Finset.sum_le_sum hf₁_pt
      _ = (I₁.card : ℝ) * (C_BV * Real.log (4 * (X : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * ((A * D : ℕ) : ℝ)) * (C_BV * (Real.log (4 * (X : ℝ))) ^ 3) :=
          mul_le_mul hI1_card (mul_le_mul_of_nonneg_left hlog_pow1 (by positivity))
            (by positivity) (by positivity)
      _ ≤ (8 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) * ((A * D : ℕ) : ℝ) := by
          have : 0 ≤ C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((A * D : ℕ) : ℝ) := by positivity
          linarith
  have hEf1 : (∑ u ∈ I₁, (f₁ u) ^ 2) ≤
      (16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6) * ((A * D : ℕ) : ℝ) := by
    calc (∑ u ∈ I₁, (f₁ u) ^ 2)
        ≤ ∑ _u ∈ I₁, (C_BV * Real.log (4 * (X : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← sq_abs (f₁ u)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf₁_pt u hu) 2
      _ = (I₁.card : ℝ) * (C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      _ ≤ (3 * ((A * D : ℕ) : ℝ)) * (C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6) :=
          mul_le_mul hI1_card (mul_le_mul_of_nonneg_left hlog_pow2 (by positivity))
            (by positivity) (by positivity)
      _ ≤ (16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6) * ((A * D : ℕ) : ℝ) := by
          have : 0 ≤ C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * ((A * D : ℕ) : ℝ) := by positivity
          linarith
  have hEg1 : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ _v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), ((1 : ℝ)) ^ 2) ≤
        (1 : ℝ) * (L : ℝ) := fun {L} _ _ => by
    rw [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]
    have : ((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card ≤ L :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega)
    exact_mod_cast this
  have hAg1 : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ _v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), |(1 : ℝ)|) ≤
        (1 : ℝ) * (L : ℝ) := fun {L} hL1 hL2X => by
    simpa only [abs_one, one_pow] using hEg1 hL1 hL2X
  have hq1 := sum_norm_dyadicQPartition_finset_le hσ0 hσ1 hX16 (Nat.mul_pos hA1 hD1)
    I₁ (Finset.filter_subset _ _) f₁ (fun _ => 1)
    hEf1 hAf1 hEg1 hAg1
    (by positivity) zero_le_one (by positivity) zero_le_one
    hThi1 S hsep hmemT
  have hrw1 : ∀ ω : ℝ,
      ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖ =
      ‖∑ uv ∈ (I₁ ×ˢ Finset.Ico 1 (2 * X)).filter
            (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
          ((f₁ uv.1 * (1 : ℝ) : ℝ) : ℂ) *
            ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖ := fun ω => by
    rw [← norm_neg (threeFactorBoxSheet V X _ (j, k)), threeFactorBoxSheet_neg_eq_sum_triples hX1]
    exact congrArg norm (sum_triples_eq_bilinear_prod V j k _)
  simp_rw [hrw1]
  have hsqrt_E1 :
      Real.sqrt ((16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6) * 1) =
        4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 := by
    rw [mul_one, show 16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 =
      (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hAD_gt : (B₀ : ℝ) ≤ 4 * ((A * D : ℕ) : ℝ) := by
    have hlt : B₀ < 4 * (A * D) := by rw [← mul_assoc]; exact not_le.mp hlarge
    have hle : ((B₀ : ℕ) : ℝ) ≤ ((4 * (A * D) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle
  have hsqrt_AD :
      Real.sqrt (T_hi / ((A * D : ℕ) : ℝ)) ≤ 2 * Real.sqrt (T_hi / (B₀ : ℝ)) := by
    have hAD_pos : (0 : ℝ) < ((A * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA1 hD1)
    have hrat : T_hi / ((A * D : ℕ) : ℝ) ≤ 4 * (T_hi / (B₀ : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hAD_pos hB0_pos]
      nlinarith only [hAD_gt, hThi_pos]
    calc Real.sqrt (T_hi / ((A * D : ℕ) : ℝ))
        ≤ Real.sqrt (4 * (T_hi / (B₀ : ℝ))) := Real.sqrt_le_sqrt hrat
      _ = 2 * Real.sqrt (T_hi / (B₀ : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hamp1 :
      T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / ((A * D : ℕ) : ℝ)) +
        Real.sqrt (((A * D : ℕ) : ℝ) * T_hi / (X : ℝ)) + 1 ≤
        7 * ((T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1) +
          Real.sqrt ((A : ℝ) * (D : ℝ) * T_hi / (X : ℝ))) := by
    rw [Nat.cast_mul A D] at hsqrt_AD ⊢
    have : 0 ≤ T_hi / Real.sqrt (X : ℝ) := by positivity
    have : 0 ≤ Real.sqrt (T_hi / (B₀ : ℝ)) := Real.sqrt_nonneg _
    have : 0 ≤ Real.sqrt ((A : ℝ) * (D : ℝ) * T_hi / (X : ℝ)) := Real.sqrt_nonneg _
    linarith
  refine hq1.trans ?_
  rw [hsqrt_E1]
  have hC_nn : 0 ≤ 57600 * (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) *
      (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (1 - 2 * σ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hamp1 hC_nn
  linarith

private lemma sum_norm_largeThreeFactorBox_pairing2_le
    {σ C_BV : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hC_BV1 : 1 ≤ C_BV)
    {V B₀ X : ℕ} (hV2X : V * V < X) (hX16 : 16 ≤ X)
    (hC_BV : ∀ d : ℕ, |jetClearedMoebius V d| ≤ C_BV)
    {T_hi : ℝ} (hThi1 : 1 ≤ T_hi) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T_hi)
    {j k : ℕ} (hA_le_V : 2 ^ j ≤ V) :
    (∑ ω ∈ S,
        ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
      1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ) *
        ((T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1) +
          Real.sqrt (T_hi / ((2 ^ j : ℕ) : ℝ))) +
      (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hThi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_one hThi1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by linarith
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := lt_of_lt_of_le zero_lt_one hlog4X_ge1
  set A : ℕ := 2 ^ j
  have hA1 : 1 ≤ A := Nat.one_le_pow j 2 zero_lt_two
  have hV_le_sqrtX : (V : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg V)]
    exact Real.sqrt_le_sqrt (by have : V * V ≤ X := hV2X.le; exact_mod_cast (by rwa [sq]))
  have hA_le_sqrtX : (A : ℝ) ≤ Real.sqrt (X : ℝ) :=
    (Nat.cast_le.mpr hA_le_V).trans hV_le_sqrtX
  let g₂ : ℕ → ℝ := fun v =>
    ∑ d ∈ (boxDCell V k).filter (fun d => d ∣ v), jetClearedMoebius V d
  have hg₂_pt : ∀ {v : ℕ}, 1 ≤ v → |g₂ v| ≤ C_BV * ((v.divisors.card : ℕ) : ℝ) := by
    intro v hv1
    have hsub : (boxDCell V k).filter (fun d => d ∣ v) ⊆ v.divisors := fun d hd =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩
    calc |g₂ v|
        ≤ ∑ d ∈ (boxDCell V k).filter (fun d => d ∣ v), |jetClearedMoebius V d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (boxDCell V k).filter (fun d => d ∣ v), C_BV :=
          Finset.sum_le_sum fun d _ => hC_BV d
      _ = (((boxDCell V k).filter (fun d => d ∣ v)).card : ℝ) * C_BV := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((v.divisors.card : ℕ) : ℝ) * C_BV :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
      _ = C_BV * ((v.divisors.card : ℕ) : ℝ) := mul_comm _ _
  have hI2_sub : boxACell V j ⊆ Finset.Ico A (4 * A) :=
    (Finset.filter_subset _ _).trans (Finset.Ico_subset_Ico_right (by omega))
  have hI2_card : ((boxACell V j).card : ℝ) ≤ (A : ℝ) := by
    have : (boxACell V j).card ≤ A :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by rw [Nat.card_Ico]; dsimp only [A]; omega)
    exact_mod_cast this
  have hvm_box : ∀ a ∈ boxACell V j, ArithmeticFunction.vonMangoldt a ≤ Real.log (4 * (X : ℝ)) := by
    intro a ha
    obtain ⟨_, ha1, haV⟩ := Finset.mem_filter.mp ha
    have hV_ltX : V < X := lt_of_le_of_lt (Nat.le_mul_self V) hV2X
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr ha1)
        (by have : (a : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (le_trans haV hV_ltX.le); linarith))
  have hAf2 : (∑ a ∈ boxACell V j, |ArithmeticFunction.vonMangoldt a|) ≤
      Real.log (4 * (X : ℝ)) * (A : ℝ) := by
    calc (∑ a ∈ boxACell V j, |ArithmeticFunction.vonMangoldt a|)
        ≤ ∑ _a ∈ boxACell V j, Real.log (4 * (X : ℝ)) :=
          Finset.sum_le_sum fun a ha => by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact hvm_box a ha
      _ = ((boxACell V j).card : ℝ) * Real.log (4 * (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * Real.log (4 * (X : ℝ)) := mul_le_mul_of_nonneg_right hI2_card (by positivity)
      _ = Real.log (4 * (X : ℝ)) * (A : ℝ) := mul_comm _ _
  have hEf2 : (∑ a ∈ boxACell V j, (ArithmeticFunction.vonMangoldt a) ^ 2) ≤
      (Real.log (4 * (X : ℝ))) ^ 3 * (A : ℝ) := by
    have hsq_le3 : (Real.log (4 * (X : ℝ))) ^ 2 ≤ (Real.log (4 * (X : ℝ))) ^ 3 :=
      pow_le_pow_right₀ hlog4X_ge1 (by omega : 2 ≤ 3)
    calc (∑ a ∈ boxACell V j, (ArithmeticFunction.vonMangoldt a) ^ 2)
        ≤ ∑ _a ∈ boxACell V j, (Real.log (4 * (X : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun a ha =>
            pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg (hvm_box a ha) 2
      _ = ((boxACell V j).card : ℝ) * (Real.log (4 * (X : ℝ))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 :=
          mul_le_mul hI2_card hsq_le3 (by positivity) (by positivity)
      _ = (Real.log (4 * (X : ℝ))) ^ 3 * (A : ℝ) := mul_comm _ _
  have hAg2 : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), |g₂ v|) ≤
        (8 * C_BV * (Real.log (4 * (X : ℝ))) ^ 2) * (L : ℝ) := by
    intro L hL1 hL2X
    have hsub_icc : (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X) ⊆ Finset.Icc 1 (2 * L) := by
      intro v hv
      obtain ⟨hv_lo, hv_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_Icc.mpr ⟨le_trans hL1 hv_lo, hv_hi.le⟩
    have hdiv := sum_card_divisors_Icc_le_tri (N := 2 * L) (B := 4 * X)
      (by omega) (by omega) (by push_cast; exact hlog4X_ge1)
    push_cast at hdiv
    calc (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), |g₂ v|)
        ≤ ∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X),
            C_BV * ((v.divisors.card : ℕ) : ℝ) :=
          Finset.sum_le_sum fun v hv =>
            hg₂_pt (le_trans hL1 (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).1)
      _ ≤ ∑ v ∈ Finset.Icc 1 (2 * L), C_BV * ((v.divisors.card : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ => by positivity
      _ = C_BV * ∑ v ∈ Finset.Icc 1 (2 * L), ((v.divisors.card : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_BV * (4 * (2 * (L : ℝ)) * (Real.log (4 * (X : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (8 * C_BV * (Real.log (4 * (X : ℝ))) ^ 2) * (L : ℝ) := by ring
  have hEg2 : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), (g₂ v) ^ 2) ≤
        (16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3) * (L : ℝ) := by
    intro L hL1 hL2X
    have hsub_icc : (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X) ⊆ Finset.Icc 1 (2 * L) := by
      intro v hv
      obtain ⟨hv_lo, hv_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_Icc.mpr ⟨le_trans hL1 hv_lo, hv_hi.le⟩
    have hsq_div := _root_.RHTower.Sieve.sum_card_divisors_sq_le (2 * L)
    have hinv_le : _root_.RHTower.Sieve.invSum (2 * L) ≤ 2 * Real.log (4 * (X : ℝ)) := by
      have h1 := _root_.RHTower.Sieve.invSum_le_one_add_log (by omega : 0 < 2 * L)
      have h2 : Real.log ((2 * L : ℕ) : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by
            calc ((2 * L : ℕ) : ℝ) ≤ ((4 * X : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              _ = 4 * (X : ℝ) := by push_cast; ring)
      linarith
    have hcube : _root_.RHTower.Sieve.invSum (2 * L) ^ 3 ≤ 8 * (Real.log (4 * (X : ℝ))) ^ 3 :=
      (pow_le_pow_left₀ (_root_.RHTower.Sieve.invSum_nonneg _) hinv_le 3).trans_eq (by ring)
    calc (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), (g₂ v) ^ 2)
        ≤ ∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X),
            C_BV ^ 2 * ((v.divisors.card : ℕ) : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [← sq_abs (g₂ v), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hg₂_pt (le_trans hL1 (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).1)) 2
      _ ≤ ∑ v ∈ Finset.Icc 1 (2 * L), C_BV ^ 2 * ((v.divisors.card : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ => by positivity
      _ = C_BV ^ 2 * ∑ v ∈ Finset.Icc 1 (2 * L), ((v.divisors.card : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_BV ^ 2 * (((2 * L : ℕ) : ℝ) * _root_.RHTower.Sieve.invSum (2 * L) ^ 3) :=
          mul_le_mul_of_nonneg_left hsq_div (by positivity)
      _ ≤ C_BV ^ 2 * (((2 * L : ℕ) : ℝ) * (8 * (Real.log (4 * (X : ℝ))) ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg _)) (by positivity)
      _ = (16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3) * (L : ℝ) := by push_cast; ring
  have hq2 := sum_norm_dyadicQPartition_finset_le hσ0 hσ1 hX16 hA1
    (boxACell V j) hI2_sub ArithmeticFunction.vonMangoldt g₂
    hEf2 hAf2 hEg2 hAg2
    (by positivity) (by positivity) (by positivity) (by positivity)
    hThi1 S hsep hmemT
  have hrw2 : ∀ ω : ℝ,
      ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖ =
      ‖∑ uv ∈ (boxACell V j ×ˢ Finset.Ico 1 (2 * X)).filter
            (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
          ((ArithmeticFunction.vonMangoldt uv.1 * g₂ uv.2 : ℝ) : ℂ) *
            ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖ := fun ω => by
    rw [← norm_neg (threeFactorBoxSheet V X _ (j, k)), threeFactorBoxSheet_neg_eq_sum_triples hX1]
    exact congrArg norm (sum_triples_eq_bilinear_factor (boxACell V j) (boxDCell V k)
      (fun a ha => (Finset.mem_filter.mp ha).2.1)
      (fun d hd => (Finset.mem_filter.mp hd).2.1)
      ArithmeticFunction.vonMangoldt (jetClearedMoebius V) _)
  simp_rw [hrw2]
  have hsqrt_E2 :
      Real.sqrt ((Real.log (4 * (X : ℝ))) ^ 3 * (16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3)) =
        4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 := by
    rw [show (Real.log (4 * (X : ℝ))) ^ 3 * (16 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 3) =
      (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hAT_le : Real.sqrt ((A : ℝ) * T_hi / (X : ℝ)) ≤ T_hi / Real.sqrt (X : ℝ) + 1 := by
    have hrat : (A : ℝ) * T_hi / (X : ℝ) ≤ T_hi / Real.sqrt (X : ℝ) := by
      rw [div_le_div_iff₀ hX_pos (Real.sqrt_pos.mpr hX_pos)]
      have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have hmul := mul_le_mul_of_nonneg_right hA_le_sqrtX
        (mul_nonneg hThi_pos.le (Real.sqrt_nonneg (X : ℝ)))
      have hrhs : Real.sqrt (X : ℝ) * (T_hi * Real.sqrt (X : ℝ)) =
          T_hi * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      rw [hrhs, hsqX, ← mul_assoc] at hmul
      exact hmul
    exact (Real.sqrt_le_sqrt hrat).trans (sqrt_le_add_one_tri (by positivity))
  have hamp2 :
      T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (A : ℝ)) +
        Real.sqrt ((A : ℝ) * T_hi / (X : ℝ)) + 1 ≤
        7 * ((T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1) +
          Real.sqrt (T_hi / (A : ℝ))) := by
    have : 0 ≤ T_hi / Real.sqrt (X : ℝ) := by positivity
    have : 0 ≤ Real.sqrt (T_hi / (B₀ : ℝ)) := Real.sqrt_nonneg _
    have : 0 ≤ Real.sqrt (T_hi / (A : ℝ)) := Real.sqrt_nonneg _
    linarith
  refine hq2.trans ?_
  rw [hsqrt_E2]
  have hC_nn : 0 ≤ 57600 * (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) *
      (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (1 - 2 * σ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hamp2 hC_nn
  have hlog3_ge1 : 1 ≤ (Real.log (4 * (X : ℝ))) ^ 3 := one_le_pow₀ hlog4X_ge1
  have herr_le :
      (S.card : ℝ) * 192 * Real.log (4 * (X : ℝ)) * (8 * C_BV * (Real.log (4 * (X : ℝ))) ^ 2) *
        Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) =
      (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ)) := by ring
  linarith

private lemma sum_norm_largeThreeFactorBox_pairing3_le
    {σ C_BV : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hC_BV1 : 1 ≤ C_BV)
    {V B₀ X : ℕ} (hV2X : V * V < X) (hX16 : 16 ≤ X)
    (hC_BV : ∀ d : ℕ, |jetClearedMoebius V d| ≤ C_BV)
    {T_hi : ℝ} (hThi1 : 1 ≤ T_hi) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T_hi)
    {j k : ℕ} (hD_le_32V : 2 ^ k ≤ 32 * V) :
    (∑ ω ∈ S,
        ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
      1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ) *
        ((T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1) +
          Real.sqrt (T_hi / ((2 ^ k : ℕ) : ℝ))) +
      (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hThi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_one hThi1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by linarith
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := lt_of_lt_of_le zero_lt_one hlog4X_ge1
  set D : ℕ := 2 ^ k
  have hD1 : 1 ≤ D := Nat.one_le_pow k 2 zero_lt_two
  have hV_le_sqrtX : (V : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg V)]
    exact Real.sqrt_le_sqrt (by have : V * V ≤ X := hV2X.le; exact_mod_cast (by rwa [sq]))
  have hD_le_32sqrtX : (D : ℝ) ≤ 32 * Real.sqrt (X : ℝ) := by
    calc (D : ℝ) ≤ ((32 * V : ℕ) : ℝ) := Nat.cast_le.mpr hD_le_32V
      _ = 32 * (V : ℝ) := by push_cast; ring
      _ ≤ 32 * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_left hV_le_sqrtX (by norm_num)
  let g₃ : ℕ → ℝ := fun v =>
    ∑ a ∈ (boxACell V j).filter (fun a => a ∣ v), ArithmeticFunction.vonMangoldt a
  have hg₃_pt : ∀ {v : ℕ}, 1 ≤ v → v < 2 * X →
      0 ≤ g₃ v ∧ g₃ v ≤ Real.log (4 * (X : ℝ)) := by
    intro v hv1 hv2X
    refine ⟨Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg,
      (sum_vonMangoldt_dvd_le_log hv1 _).trans ?_⟩
    exact Real.log_le_log (Nat.cast_pos.mpr hv1) (by
      have hle2 : (v : ℝ) ≤ ((2 * X : ℕ) : ℝ) := Nat.cast_le.mpr hv2X.le
      push_cast at hle2
      linarith)
  have hI3_sub : boxDCell V k ⊆ Finset.Ico D (4 * D) :=
    (Finset.filter_subset _ _).trans (Finset.Ico_subset_Ico_right (by omega))
  have hI3_card : ((boxDCell V k).card : ℝ) ≤ (D : ℝ) := by
    have : (boxDCell V k).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by rw [Nat.card_Ico]; dsimp only [D]; omega)
    exact_mod_cast this
  have hAf3 : (∑ d ∈ boxDCell V k, |jetClearedMoebius V d|) ≤ C_BV * (D : ℝ) := by
    calc (∑ d ∈ boxDCell V k, |jetClearedMoebius V d|)
        ≤ ∑ _d ∈ boxDCell V k, C_BV := Finset.sum_le_sum fun d _ => hC_BV d
      _ = ((boxDCell V k).card : ℝ) * C_BV := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * C_BV := mul_le_mul_of_nonneg_right hI3_card (by positivity)
      _ = C_BV * (D : ℝ) := mul_comm _ _
  have hEf3 : (∑ d ∈ boxDCell V k, (jetClearedMoebius V d) ^ 2) ≤ C_BV ^ 2 * (D : ℝ) := by
    calc (∑ d ∈ boxDCell V k, (jetClearedMoebius V d) ^ 2)
        ≤ ∑ _d ∈ boxDCell V k, C_BV ^ 2 := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← sq_abs (jetClearedMoebius V d)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC_BV d) 2
      _ = ((boxDCell V k).card : ℝ) * C_BV ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * C_BV ^ 2 := mul_le_mul_of_nonneg_right hI3_card (by positivity)
      _ = C_BV ^ 2 * (D : ℝ) := mul_comm _ _
  have hlog_pow1 : Real.log (4 * (X : ℝ)) ≤ 8 * (Real.log (4 * (X : ℝ))) ^ 3 := by
    have h1 : Real.log (4 * (X : ℝ)) ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hlog4X_ge1 (by omega : 1 ≤ 3)
    have h2 : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by positivity
    linarith
  have hlog_pow2 : (Real.log (4 * (X : ℝ))) ^ 2 ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 6 := by
    have h1 : (Real.log (4 * (X : ℝ))) ^ 2 ≤ (Real.log (4 * (X : ℝ))) ^ 6 :=
      pow_le_pow_right₀ hlog4X_ge1 (by omega : 2 ≤ 6)
    have h2 : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 6 := by positivity
    linarith
  have hAg3 : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), |g₃ v|) ≤
        (8 * (Real.log (4 * (X : ℝ))) ^ 3) * (L : ℝ) := by
    intro L hL1 _
    have hcard_L : (((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card : ℝ) ≤ (L : ℝ) := by
      have : ((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card ≤ L :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega)
      exact_mod_cast this
    calc (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), |g₃ v|)
        ≤ ∑ _v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), Real.log (4 * (X : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv_ico, hv2X⟩ := Finset.mem_filter.mp hv
          have hv1 : 1 ≤ v := le_trans hL1 (Finset.mem_Ico.mp hv_ico).1
          rw [abs_of_nonneg (hg₃_pt hv1 hv2X).1]
          exact (hg₃_pt hv1 hv2X).2
      _ = (((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card : ℝ) *
            Real.log (4 * (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (8 * (Real.log (4 * (X : ℝ))) ^ 3) :=
          mul_le_mul hcard_L hlog_pow1 (by positivity) (by positivity)
      _ = (8 * (Real.log (4 * (X : ℝ))) ^ 3) * (L : ℝ) := mul_comm _ _
  have hEg3 : ∀ {L : ℕ}, 1 ≤ L → L < 2 * X →
      (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), (g₃ v) ^ 2) ≤
        (16 * (Real.log (4 * (X : ℝ))) ^ 6) * (L : ℝ) := by
    intro L hL1 _
    have hcard_L : (((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card : ℝ) ≤ (L : ℝ) := by
      have : ((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card ≤ L :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega)
      exact_mod_cast this
    calc (∑ v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X), (g₃ v) ^ 2)
        ≤ ∑ _v ∈ (Finset.Ico L (2 * L)).filter (fun v => v < 2 * X),
            (Real.log (4 * (X : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv_ico, hv2X⟩ := Finset.mem_filter.mp hv
          have hv1 : 1 ≤ v := le_trans hL1 (Finset.mem_Ico.mp hv_ico).1
          exact pow_le_pow_left₀ (hg₃_pt hv1 hv2X).1 (hg₃_pt hv1 hv2X).2 2
      _ = (((Finset.Ico L (2 * L)).filter (fun v => v < 2 * X)).card : ℝ) *
            (Real.log (4 * (X : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (16 * (Real.log (4 * (X : ℝ))) ^ 6) :=
          mul_le_mul hcard_L hlog_pow2 (by positivity) (by positivity)
      _ = (16 * (Real.log (4 * (X : ℝ))) ^ 6) * (L : ℝ) := mul_comm _ _
  have hq3 := sum_norm_dyadicQPartition_finset_le hσ0 hσ1 hX16 hD1
    (boxDCell V k) hI3_sub (jetClearedMoebius V) g₃
    hEf3 hAf3 hEg3 hAg3
    (by positivity) (by positivity) (by positivity) (by positivity)
    hThi1 S hsep hmemT
  have hswap_triples : ∀ s : ℂ,
      (∑ adm ∈ ((boxACell V j ×ˢ boxDCell V k) ×ˢ Finset.Ico 1 (2 * X)).filter
          (fun adm => X ≤ adm.1.1 * adm.1.2 * adm.2 ∧ adm.1.1 * adm.1.2 * adm.2 < 2 * X),
        ((ArithmeticFunction.vonMangoldt adm.1.1 * jetClearedMoebius V adm.1.2 : ℝ) : ℂ) *
          ((adm.1.1 * adm.1.2 * adm.2 : ℕ) : ℂ) ^ (-s)) =
      ∑ dam ∈ ((boxDCell V k ×ˢ boxACell V j) ×ˢ Finset.Ico 1 (2 * X)).filter
          (fun dam => X ≤ dam.1.1 * dam.1.2 * dam.2 ∧ dam.1.1 * dam.1.2 * dam.2 < 2 * X),
        ((jetClearedMoebius V dam.1.1 * ArithmeticFunction.vonMangoldt dam.1.2 : ℝ) : ℂ) *
          ((dam.1.1 * dam.1.2 * dam.2 : ℕ) : ℂ) ^ (-s) := fun s => by
    refine Finset.sum_nbij' (fun adm => ((adm.1.2, adm.1.1), adm.2))
      (fun dam => ((dam.1.2, dam.1.1), dam.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, d⟩, m⟩ hmem
      obtain ⟨hprod, hlo, hhi⟩ := Finset.mem_filter.mp hmem
      obtain ⟨had, hm⟩ := Finset.mem_product.mp hprod
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd, ha⟩, hm⟩, ?_, ?_⟩
      · dsimp only; rwa [mul_comm d a]
      · dsimp only; rwa [mul_comm d a]
    · rintro ⟨⟨d, a⟩, m⟩ hmem
      obtain ⟨hprod, hlo, hhi⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hda, hm⟩ := Finset.mem_product.mp hprod
      obtain ⟨hd, ha⟩ := Finset.mem_product.mp hda
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hd⟩, hm⟩, ?_, ?_⟩
      · dsimp only; rwa [mul_comm a d]
      · dsimp only; rwa [mul_comm a d]
    · rintro ⟨⟨a, d⟩, m⟩ _; rfl
    · rintro ⟨⟨d, a⟩, m⟩ _; rfl
    · rintro ⟨⟨a, d⟩, m⟩ _
      dsimp only; rw [mul_comm (ArithmeticFunction.vonMangoldt a), mul_comm a d]
  have hrw3 : ∀ ω : ℝ,
      ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖ =
      ‖∑ uv ∈ (boxDCell V k ×ˢ Finset.Ico 1 (2 * X)).filter
            (fun uv => X ≤ uv.1 * uv.2 ∧ uv.1 * uv.2 < 2 * X),
          ((jetClearedMoebius V uv.1 * g₃ uv.2 : ℝ) : ℂ) *
            ((uv.1 * uv.2 : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖ := fun ω => by
    rw [← norm_neg (threeFactorBoxSheet V X _ (j, k)), threeFactorBoxSheet_neg_eq_sum_triples hX1,
      hswap_triples]
    exact congrArg norm (sum_triples_eq_bilinear_factor (boxDCell V k) (boxACell V j)
      (fun d hd => (Finset.mem_filter.mp hd).2.1)
      (fun a ha => (Finset.mem_filter.mp ha).2.1)
      (jetClearedMoebius V) ArithmeticFunction.vonMangoldt _)
  simp_rw [hrw3]
  have hsqrt_E3 :
      Real.sqrt (C_BV ^ 2 * (16 * (Real.log (4 * (X : ℝ))) ^ 6)) =
        4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 := by
    rw [show C_BV ^ 2 * (16 * (Real.log (4 * (X : ℝ))) ^ 6) =
      (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hDT_le : Real.sqrt ((D : ℝ) * T_hi / (X : ℝ)) ≤ 6 * (T_hi / Real.sqrt (X : ℝ) + 1) := by
    have hrat : (D : ℝ) * T_hi / (X : ℝ) ≤ 36 * (T_hi / Real.sqrt (X : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hX_pos (Real.sqrt_pos.mpr hX_pos)]
      have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have hD36 : (D : ℝ) ≤ 36 * Real.sqrt (X : ℝ) :=
        hD_le_32sqrtX.trans (by have := Real.sqrt_nonneg (X : ℝ); linarith)
      have hmul := mul_le_mul_of_nonneg_right hD36
        (mul_nonneg hThi_pos.le (Real.sqrt_nonneg (X : ℝ)))
      have hrhs : 36 * Real.sqrt (X : ℝ) * (T_hi * Real.sqrt (X : ℝ)) =
          36 * T_hi * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      rw [hrhs, hsqX, ← mul_assoc] at hmul
      exact hmul
    calc Real.sqrt ((D : ℝ) * T_hi / (X : ℝ))
        ≤ Real.sqrt (36 * (T_hi / Real.sqrt (X : ℝ))) := Real.sqrt_le_sqrt hrat
      _ = 6 * Real.sqrt (T_hi / Real.sqrt (X : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 36 = 6 by
            rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ 6 * (T_hi / Real.sqrt (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sqrt_le_add_one_tri (by positivity)) (by norm_num)
  have hamp3 :
      T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (D : ℝ)) +
        Real.sqrt ((D : ℝ) * T_hi / (X : ℝ)) + 1 ≤
        7 * ((T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1) +
          Real.sqrt (T_hi / (D : ℝ))) := by
    have : 0 ≤ T_hi / Real.sqrt (X : ℝ) := by positivity
    have : 0 ≤ Real.sqrt (T_hi / (B₀ : ℝ)) := Real.sqrt_nonneg _
    have : 0 ≤ Real.sqrt (T_hi / (D : ℝ)) := Real.sqrt_nonneg _
    linarith
  refine hq3.trans ?_
  rw [hsqrt_E3]
  have hC_nn : 0 ≤ 57600 * (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) *
      (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (1 - 2 * σ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hamp3 hC_nn
  linarith

private lemma sum_norm_largeThreeFactorBox_finset_le
    {σ C_BV : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hC_BV1 : 1 ≤ C_BV)
    {V B₀ X : ℕ} (_hV1 : 1 ≤ V) (hV2X : V * V < X) (hX16 : 16 ≤ X) (hB0_1 : 1 ≤ B₀)
    (hC_BV : ∀ d : ℕ, |jetClearedMoebius V d| ≤ C_BV)
    {T_hi : ℝ} (hThi1 : 1 ≤ T_hi) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmemT : ∀ x ∈ S, |x| ≤ T_hi)
    {j k : ℕ} (hlarge : ¬(4 * 2 ^ j * 2 ^ k ≤ B₀)) :
    (∑ ω ∈ S,
        ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
      1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ) *
        (T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) +
          T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1) +
      (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hThi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_one hThi1
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) :=
    lt_of_lt_of_le (by norm_num) (two_le_log_four_mul_tri hX16)
  rcases (boxACell V j).eq_empty_or_nonempty with hA_emp | ⟨a₀, ha₀⟩
  · have hz : ∀ ω : ℝ,
        threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k) = 0 := fun ω => by
      unfold threeFactorBoxSheet; dsimp only; rw [hA_emp, Finset.empty_product, Finset.sum_empty, neg_zero]
    simp only [hz, norm_zero, Finset.sum_const_zero]
    positivity
  rcases (boxDCell V k).eq_empty_or_nonempty with hD_emp | ⟨d₀, hd₀⟩
  · have hz : ∀ ω : ℝ,
        threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k) = 0 := fun ω => by
      unfold threeFactorBoxSheet; dsimp only; rw [hD_emp, Finset.product_empty, Finset.sum_empty, neg_zero]
    simp only [hz, norm_zero, Finset.sum_const_zero]
    positivity
  have hA_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.one_le_pow j 2 zero_lt_two)
  have hD_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.one_le_pow k 2 zero_lt_two)
  have hA_le_V : 2 ^ j ≤ V :=
    le_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp ha₀).1).1 (Finset.mem_filter.mp ha₀).2.2
  have hD_le_32V : 2 ^ k ≤ 32 * V :=
    le_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hd₀).1).1 (Finset.mem_filter.mp hd₀).2.2
  set W : ℝ := T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) + 1
  set K_main : ℝ := 1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ)
  set E_err : ℝ := (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ))
  set x₁ : ℝ := Real.sqrt (((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * T_hi / (X : ℝ))
  set x₂ : ℝ := Real.sqrt (T_hi / ((2 ^ j : ℕ) : ℝ))
  set x₃ : ℝ := Real.sqrt (T_hi / ((2 ^ k : ℕ) : ℝ))
  have hKmain_nn : 0 ≤ K_main := by dsimp only [K_main]; positivity
  have hbnd1 :
      (∑ ω ∈ S, ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
        K_main * (W + x₁) + E_err :=
    sum_norm_largeThreeFactorBox_pairing1_le hσ0 hσ1 hC_BV1 hX16 hB0_1 hC_BV hThi1 S hsep hmemT hlarge
  have hbnd2 :
      (∑ ω ∈ S, ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
        K_main * (W + x₂) + E_err :=
    sum_norm_largeThreeFactorBox_pairing2_le hσ0 hσ1 hC_BV1 hV2X hX16 hC_BV hThi1 S hsep hmemT hA_le_V
  have hbnd3 :
      (∑ ω ∈ S, ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (j, k)‖) ≤
        K_main * (W + x₃) + E_err :=
    sum_norm_largeThreeFactorBox_pairing3_le hσ0 hσ1 hC_BV1 hV2X hX16 hC_BV hThi1 S hsep hmemT hD_le_32V
  have hgm := geometric_mean_three_sqrt_min hA_pos hD_pos hX_pos hThi_pos
  change min x₁ (min x₂ x₃) ≤ T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) at hgm
  have hfinish : ∀ {x : ℝ}, x ≤ min x₁ (min x₂ x₃) →
      K_main * (W + x) + E_err ≤
        K_main * (T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) +
          T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1) + E_err := by
    intro x hx
    have h1 : W + x ≤ T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) +
        T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1 := by
      dsimp only [W]; linarith [hx.trans hgm]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hKmain_nn) le_rfl
  rcases le_total x₁ (min x₂ x₃) with h1 | h23
  · exact hbnd1.trans (hfinish (le_min le_rfl h1))
  · rcases le_total x₂ x₃ with h2 | h3
    · exact hbnd2.trans (hfinish (le_min ((le_min le_rfl h2).trans h23) (le_min le_rfl h2)))
    · exact hbnd3.trans (hfinish (le_min ((le_min h3 le_rfl).trans h23) (le_min h3 le_rfl)))

/-- **Three-factor dyadic simplex decomposition of `threeFactorSmoothZetaSheet` (`0 < σ < 1 / 2`):**
for all `1 ≤ V`, `16 ≤ X` with `V² < X`, every cutoff `1 ≤ B₀ ≤ X`, every shell `1 ≤ T₋ ≤ T₊`
with `3 T₊ ≤ 4 π (X / B₀)`, and every `1`-separated `S ⊆ [-T₊, T₊]`:
1. `threeFactorSmoothZetaSheet` splits identically into `threeFactorSmallBoxSheet + threeFactorLargeBoxSheet`;
2. `threeFactorSmallBoxSheet` is bounded pointwise across `T₋ ≤ |ω| ≤ T₊` by
   `C_KL3 (log(4 X))³ (X^{1 - 2σ} / T₋ + B₀ X^{-2σ})` via direct single-fiber Kuzmin–Landau;
3. `threeFactorLargeBoxSheet` summed over `ω ∈ S` is bounded by taking the minimum of the three
   bilinear groupings `(a d) × m`, `a × (d m)`, and `d × (a m)` on each box, yielding the uniform
   geometric-mean minimax factor `T₊^{1/2} X^{-1/6}`. -/
theorem threeFactorSmoothZetaSheet_small_and_large_box_bounds
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_KL3 C_tri C_perr3 : ℝ, 0 < C_KL3 ∧ 0 < C_tri ∧ 0 < C_perr3 ∧
      ∀ {V B₀ X : ℕ}, 1 ≤ V → V * V < X → 16 ≤ X → 1 ≤ B₀ → B₀ ≤ X →
        (∀ s : ℂ,
          threeFactorSmoothZetaSheet V s X =
            threeFactorSmallBoxSheet V B₀ X s + threeFactorLargeBoxSheet V B₀ X s) ∧
        (∀ {T_lo T_hi : ℝ}, 1 ≤ T_lo → T_lo ≤ T_hi →
          3 * T_hi ≤ 4 * Real.pi * ((X : ℝ) / (B₀ : ℝ)) →
          (∀ {ω : ℝ}, T_lo ≤ |ω| → |ω| ≤ T_hi →
            ‖threeFactorSmallBoxSheet V B₀ X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖ ≤
              C_KL3 * (Real.log (4 * (X : ℝ))) ^ 3 *
                ((X : ℝ) ^ (1 - 2 * σ) / T_lo + (B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ)))) ∧
          (∀ (S : Finset ℝ),
            (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) →
            (∀ x ∈ S, |x| ≤ T_hi) →
            (∑ ω ∈ S,
                ‖threeFactorLargeBoxSheet V B₀ X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖) ≤
              C_tri * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) *
                (T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) +
                  T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1) +
              (S.card : ℝ) * C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (-(2 * σ)))) := by
  obtain ⟨C_BV, hC_BV1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  set C_KL3 : ℝ := 192 * Real.pi * C_BV + 4 * C_BV
  set C_tri : ℝ := 80000000 * C_BV
  set C_perr3 : ℝ := 400000 * C_BV
  refine ⟨C_KL3, C_tri, C_perr3, by dsimp only [C_KL3]; positivity,
    by dsimp only [C_tri]; positivity, by dsimp only [C_perr3]; positivity, ?_⟩
  intro V B₀ X hV1 hV2X hX16 hB0_1 hB0_X
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hB0_pos : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.mpr hB0_1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_tri hX16
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by linarith
  -- Partition `Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V)` fiberwise by `(Nat.log 2 a, Nat.log 2 d)`.
  have hbox_partition : ∀ (F : ℕ × ℕ → ℂ),
      (∑ ad ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V), F ad) =
        ∑ jk ∈ allThreeFactorBoxes V, ∑ ad ∈ boxACell V jk.1 ×ˢ boxDCell V jk.2, F ad := by
    intro F
    have hmaps : ∀ ad ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V),
        (Nat.log 2 ad.1, Nat.log 2 ad.2) ∈ allThreeFactorBoxes V := by
      rintro ⟨a, d⟩ had
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
      obtain ⟨_, haV⟩ := Finset.mem_Icc.mp ha
      obtain ⟨_, hdV⟩ := Finset.mem_Icc.mp hd
      have hja : Nat.log 2 a ≤ Nat.log 2 (32 * V) := Nat.log_mono_right (by omega)
      have hkd : Nat.log 2 d ≤ Nat.log 2 (32 * V) := Nat.log_mono_right hdV
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hja),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
    congr 1
    ext ⟨a, d⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, boxACell, boxDCell,
      Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha1, haV⟩, ⟨hd1, hdV⟩⟩, rfl, rfl⟩
      have ha_lo : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
      have ha_hi : a < 2 * 2 ^ Nat.log 2 a := by
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two a
      have hd_lo : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
      have hd_hi : d < 2 * 2 ^ Nat.log 2 d := by
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two d
      exact ⟨⟨⟨ha_lo, ha_hi⟩, ha1, haV⟩, ⟨⟨hd_lo, hd_hi⟩, hd1, hdV⟩⟩
    · rintro ⟨⟨⟨ha_lo, ha_hi⟩, ha1, haV⟩, ⟨⟨hd_lo, hd_hi⟩, hd1, hdV⟩⟩
      have hj : Nat.log 2 a = j :=
        (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
          ⟨ha_lo, by simpa [pow_succ, mul_comm] using ha_hi⟩
      have hk : Nat.log 2 d = k :=
        (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
          ⟨hd_lo, by simpa [pow_succ, mul_comm] using hd_hi⟩
      exact ⟨⟨⟨ha1, haV⟩, ⟨hd1, hdV⟩⟩, hj, hk⟩
  -- 1. Exact splitting identity `threeFactorSmoothZetaSheet = threeFactorSmallBoxSheet + threeFactorLargeBoxSheet`.
  have hsplit_sheet : ∀ s : ℂ,
      threeFactorSmoothZetaSheet V s X =
        threeFactorSmallBoxSheet V B₀ X s + threeFactorLargeBoxSheet V B₀ X s := by
    intro s
    rw [threeFactorSmoothZetaSheet_eq_sum_triples hV1 hX1 s, hbox_partition, ← Finset.sum_neg_distrib]
    unfold threeFactorSmallBoxSheet threeFactorLargeBoxSheet threeFactorBoxSheet
    exact (Finset.sum_filter_add_sum_filter_not (allThreeFactorBoxes V)
      (fun jk => 4 * 2 ^ jk.1 * 2 ^ jk.2 ≤ B₀) _).symm
  refine ⟨hsplit_sheet, ?_⟩
  intro T_lo T_hi hTlo1 hTlo_hi h3Thi
  have hTlo_pos : 0 < T_lo := lt_of_lt_of_le zero_lt_one hTlo1
  have hThi1 : 1 ≤ T_hi := le_trans hTlo1 hTlo_hi
  have hThi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_one hThi1
  refine ⟨?_, ?_⟩
  · -- 2. Pointwise Kuzmin–Landau bound on `threeFactorSmallBoxSheet`.
    intro ω hω_lo hω_hi
    have hω_pos : 0 < |ω| := lt_of_lt_of_le hTlo_pos hω_lo
    have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
    set s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    -- Every `(a, d)` in any small box satisfies `a * d ≤ B₀ ≤ X`.
    have hsmall_fiber : ∀ {a d : ℕ}, 1 ≤ a → 1 ≤ d → a * d ≤ B₀ →
        ‖∑ m ∈ Finset.Ico ((X - 1) / (a * d) + 1) ((2 * X - 1) / (a * d) + 1),
            ((a * d * m : ℕ) : ℂ) ^ (-s)‖ ≤
          (12 * Real.pi / (((a * d : ℕ) : ℝ) * T_lo)) * (X : ℝ) ^ (1 - 2 * σ) +
            (X : ℝ) ^ (-(2 * σ)) := by
      intro a d ha1 hd1 had_B0
      set b : ℕ := a * d
      have hb1 : 1 ≤ b := Nat.mul_pos ha1 hd1
      have hbX : b ≤ X := le_trans had_B0 hB0_X
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      obtain ⟨hM1_ge1, hM12, hM2_2M1, hM1_lo, hM1_hi⟩ := fiber_bounds_plain_tri hb1 hbX
      set M₁ := (X - 1) / b + 1
      set M₂ := (2 * X - 1) / b + 1
      have htM1 : 3 * |ω| ≤ 4 * Real.pi * (M₁ : ℝ) := by
        have hb_le : (b : ℝ) ≤ (B₀ : ℝ) := Nat.cast_le.mpr had_B0
        have hquot : (X : ℝ) / (B₀ : ℝ) ≤ (X : ℝ) / (b : ℝ) :=
          div_le_div_of_nonneg_left hX_pos.le hb_pos hb_le
        calc 3 * |ω| ≤ 3 * T_hi := mul_le_mul_of_nonneg_left hω_hi (by norm_num)
          _ ≤ 4 * Real.pi * ((X : ℝ) / (B₀ : ℝ)) := h3Thi
          _ ≤ 4 * Real.pi * ((X : ℝ) / (b : ℝ)) := mul_le_mul_of_nonneg_left hquot (by positivity)
          _ ≤ 4 * Real.pi * (M₁ : ℝ) := mul_le_mul_of_nonneg_left hM1_lo (by positivity)
      have hfactor :
          (∑ m ∈ Finset.Ico M₁ M₂, ((b * m : ℕ) : ℂ) ^ (-s)) =
            (b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := le_trans hM1_ge1 (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm_c := Complex.mul_cpow_ofReal_nonneg hb_pos.le hm_pos.le (-s)
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hm_c
        rw [Nat.cast_mul, hm_c]
      rw [hfactor, norm_mul]
      have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
        simp [s]
      rw [hb_norm]
      have hkl := norm_dirichletBlock_plain_minus_im_le (by positivity : 0 ≤ 2 * σ) hω_ne
        M₁ M₂ hM1_ge1 hM12 hM2_2M1 htM1
      have hprod_rpow : (b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) := by
        have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
        rw [← Real.mul_rpow hb_pos.le hM1_pos.le]
        exact Real.rpow_le_rpow_of_nonpos hX_pos ((div_le_iff₀' hb_pos).mp hM1_lo) (by linarith)
      have hM1_div : 6 * Real.pi * (M₁ : ℝ) / |ω| ≤ 12 * Real.pi * (X : ℝ) / ((b : ℝ) * T_lo) := by
        calc 6 * Real.pi * (M₁ : ℝ) / |ω|
            ≤ 6 * Real.pi * (2 * (X : ℝ) / (b : ℝ)) / |ω| :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_hi (by positivity)) hω_pos.le
          _ ≤ 6 * Real.pi * (2 * (X : ℝ) / (b : ℝ)) / T_lo :=
              div_le_div_of_nonneg_left (by positivity) hTlo_pos hω_lo
          _ = 12 * Real.pi * (X : ℝ) / ((b : ℝ) * T_lo) := by
              rw [mul_div_assoc', div_div]; ring
      have hX_comb : (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) = (X : ℝ) ^ (1 - 2 * σ) := by
        rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      calc (b : ℝ) ^ (-(2 * σ)) * ‖∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)‖
          ≤ (b : ℝ) ^ (-(2 * σ)) * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) :=
            mul_le_mul_of_nonneg_left hkl (Real.rpow_nonneg hb_pos.le _)
        _ = (6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) := by ring
        _ ≤ (12 * Real.pi * (X : ℝ) / ((b : ℝ) * T_lo) + 1) * (X : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul (by linarith) hprod_rpow (by positivity) (by positivity)
        _ = (12 * Real.pi / ((b : ℝ) * T_lo)) * ((X : ℝ) * (X : ℝ) ^ (-(2 * σ))) +
              (X : ℝ) ^ (-(2 * σ)) := by ring
        _ = (12 * Real.pi / ((b : ℝ) * T_lo)) * (X : ℝ) ^ (1 - 2 * σ) +
              (X : ℝ) ^ (-(2 * σ)) := by rw [hX_comb]
    -- Bound the sum over all small boxes by injecting into `(Icc 1 V ×ˢ Icc 1 (32 V)).filter (ad.1 * ad.2 ≤ B₀)`.
    let P_small := (Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V)).filter (fun ad => ad.1 * ad.2 ≤ B₀)
    have hsmall_collapse :
        threeFactorSmallBoxSheet V B₀ X s =
          -(∑ ad ∈ (Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V)).filter
                (fun ad => 4 * 2 ^ Nat.log 2 ad.1 * 2 ^ Nat.log 2 ad.2 ≤ B₀),
              ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
                ∑ m ∈ Finset.Ico ((X - 1) / (ad.1 * ad.2) + 1) ((2 * X - 1) / (ad.1 * ad.2) + 1),
                  ((ad.1 * ad.2 * m : ℕ) : ℂ) ^ (-s)) := by
      unfold threeFactorSmallBoxSheet threeFactorBoxSheet
      rw [Finset.sum_neg_distrib]
      refine congrArg Neg.neg ?_
      let g_ad : ℕ × ℕ → ℂ := fun ad =>
        if 4 * 2 ^ Nat.log 2 ad.1 * 2 ^ Nat.log 2 ad.2 ≤ B₀ then
          ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
            ∑ m ∈ Finset.Ico ((X - 1) / (ad.1 * ad.2) + 1) ((2 * X - 1) / (ad.1 * ad.2) + 1),
              ((ad.1 * ad.2 * m : ℕ) : ℂ) ^ (-s)
        else 0
      have hrhs_eq :
          (∑ ad ∈ (Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V)).filter
              (fun ad => 4 * 2 ^ Nat.log 2 ad.1 * 2 ^ Nat.log 2 ad.2 ≤ B₀),
            ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
              ∑ m ∈ Finset.Ico ((X - 1) / (ad.1 * ad.2) + 1) ((2 * X - 1) / (ad.1 * ad.2) + 1),
                ((ad.1 * ad.2 * m : ℕ) : ℂ) ^ (-s)) =
          ∑ ad ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V), g_ad ad := by
        rw [Finset.sum_filter]
      rw [hrhs_eq, hbox_partition g_ad, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
      split_ifs with hcond
      · refine Finset.sum_congr rfl fun ⟨a, d⟩ had => ?_
        obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
        obtain ⟨ha_ico, ha1, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hd_ico, hd1, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp ha_ico
        obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ico.mp hd_ico
        have hj : Nat.log 2 a = j :=
          (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
            ⟨ha_lo, by simpa [pow_succ, mul_comm] using ha_hi⟩
        have hk : Nat.log 2 d = k :=
          (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
            ⟨hd_lo, by simpa [pow_succ, mul_comm] using hd_hi⟩
        dsimp only [g_ad]
        rw [hj, hk, if_pos hcond, Finset.mul_sum]
      · symm
        refine Finset.sum_eq_zero fun ⟨a, d⟩ had => ?_
        obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
        obtain ⟨ha_ico, ha1, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hd_ico, hd1, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp ha_ico
        obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ico.mp hd_ico
        have hj : Nat.log 2 a = j :=
          (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
            ⟨ha_lo, by simpa [pow_succ, mul_comm] using ha_hi⟩
        have hk : Nat.log 2 d = k :=
          (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
            ⟨hd_lo, by simpa [pow_succ, mul_comm] using hd_hi⟩
        dsimp only [g_ad]
        rw [hj, hk, if_neg hcond]
    rw [hsmall_collapse, norm_neg]
    have hsub_P :
        (Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V)).filter
          (fun ad => 4 * 2 ^ Nat.log 2 ad.1 * 2 ^ Nat.log 2 ad.2 ≤ B₀) ⊆ P_small := by
      rintro ⟨a, d⟩ had
      obtain ⟨hmem, h4⟩ := Finset.mem_filter.mp had
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hmem
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have ha_hi : a < 2 * 2 ^ Nat.log 2 a := by
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two a
      have hd_hi : d < 2 * 2 ^ Nat.log 2 d := by
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two d
      have had_lt : a * d < 4 * 2 ^ Nat.log 2 a * 2 ^ Nat.log 2 d := by
        calc a * d < (2 * 2 ^ Nat.log 2 a) * (2 * 2 ^ Nat.log 2 d) := Nat.mul_lt_mul'' ha_hi hd_hi
          _ = 4 * 2 ^ Nat.log 2 a * 2 ^ Nat.log 2 d := by ring
      exact Finset.mem_filter.mpr ⟨hmem, le_trans had_lt.le h4⟩
    -- Sum the two Kuzmin–Landau terms over `P_small`.
    have hsum1_le :
        (∑ ad ∈ P_small,
            ArithmeticFunction.vonMangoldt ad.1 * C_BV *
              ((12 * Real.pi / (((ad.1 * ad.2 : ℕ) : ℝ) * T_lo)) * (X : ℝ) ^ (1 - 2 * σ))) ≤
          192 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / T_lo) := by
      have hsub_all : P_small ⊆ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V) := Finset.filter_subset _ _
      have hV_leX : V ≤ X := le_of_lt (lt_of_le_of_lt (Nat.le_mul_self V) hV2X)
      have h32V_le : (32 * (V : ℝ)) ≤ (4 * (X : ℝ)) ^ 2 := by
        have hV_r : (V : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hV_leX
        have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
        nlinarith only [hV_r, hX16_r]
      have hinv_V : _root_.RHTower.Sieve.invSum V ≤ 2 * Real.log (4 * (X : ℝ)) := by
        have h1 := _root_.RHTower.Sieve.invSum_le_one_add_log (by omega : 0 < V)
        have h2 : Real.log (V : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr hV1) (by have : (V : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hV_leX; linarith)
        linarith
      have hinv_32V : _root_.RHTower.Sieve.invSum (32 * V) ≤ 4 * Real.log (4 * (X : ℝ)) := by
        have h1 := _root_.RHTower.Sieve.invSum_le_one_add_log (by omega : 0 < 32 * V)
        have h2 : Real.log ((32 * V : ℕ) : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) := by
          calc Real.log ((32 * V : ℕ) : ℝ) ≤ Real.log ((4 * (X : ℝ)) ^ 2) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by push_cast; exact h32V_le)
            _ = 2 * Real.log (4 * (X : ℝ)) := by rw [Real.log_pow]; norm_num
        linarith
      have hsum_a : (∑ a ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt a / (a : ℝ)) ≤
          2 * (Real.log (4 * (X : ℝ))) ^ 2 := by
        calc (∑ a ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt a / (a : ℝ))
            ≤ ∑ a ∈ Finset.Icc 1 V, Real.log (4 * (X : ℝ)) * (1 / (a : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              obtain ⟨ha1, haV⟩ := Finset.mem_Icc.mp ha
              rw [div_eq_mul_one_div]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (Nat.cast_pos.mpr ha1)
                  (by have : (a : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (le_trans haV hV_leX); linarith))
          _ = Real.log (4 * (X : ℝ)) * _root_.RHTower.Sieve.invSum V := by
              rw [← Finset.mul_sum]; rfl
          _ ≤ Real.log (4 * (X : ℝ)) * (2 * Real.log (4 * (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_V (by positivity)
          _ = 2 * (Real.log (4 * (X : ℝ))) ^ 2 := by ring
      calc (∑ ad ∈ P_small,
              ArithmeticFunction.vonMangoldt ad.1 * C_BV *
                ((12 * Real.pi / (((ad.1 * ad.2 : ℕ) : ℝ) * T_lo)) * (X : ℝ) ^ (1 - 2 * σ)))
          ≤ ∑ ad ∈ Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V),
              (12 * Real.pi * C_BV * ((X : ℝ) ^ (1 - 2 * σ) / T_lo)) *
                ((ArithmeticFunction.vonMangoldt ad.1 / (ad.1 : ℝ)) * (1 / (ad.2 : ℝ))) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun ad _ _ => by
              have := @ArithmeticFunction.vonMangoldt_nonneg ad.1; positivity).trans ?_
            refine Finset.sum_le_sum fun ⟨a, d⟩ _ => le_of_eq ?_
            push_cast; ring
        _ = (12 * Real.pi * C_BV * ((X : ℝ) ^ (1 - 2 * σ) / T_lo)) *
              ((∑ a ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt a / (a : ℝ)) *
                _root_.RHTower.Sieve.invSum (32 * V)) := by
            unfold _root_.RHTower.Sieve.invSum
            rw [← Finset.mul_sum, Finset.sum_product]
            dsimp only
            rw [← Finset.sum_mul_sum]
        _ ≤ (12 * Real.pi * C_BV * ((X : ℝ) ^ (1 - 2 * σ) / T_lo)) *
              ((2 * (Real.log (4 * (X : ℝ))) ^ 2) * (4 * Real.log (4 * (X : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsum_a hinv_32V (_root_.RHTower.Sieve.invSum_nonneg _) (by positivity))
              (by positivity)
        _ ≤ 192 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / T_lo) := by
            have : 0 ≤ Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / T_lo) := by
              positivity
            linarith
    have hsum2_le :
        (∑ ad ∈ P_small, ArithmeticFunction.vonMangoldt ad.1 * C_BV * (X : ℝ) ^ (-(2 * σ))) ≤
          C_BV * Real.log (4 * (X : ℝ)) * (B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
      let S_div := (Finset.Icc 1 B₀).sigma (fun b => b.divisorsAntidiagonal)
      let S_div_filt := S_div.filter (fun x => x.2.1 ≤ V ∧ x.2.2 ≤ 32 * V)
      have hbij_filt :
          (∑ ad ∈ P_small, ArithmeticFunction.vonMangoldt ad.1) =
            ∑ x ∈ S_div_filt, ArithmeticFunction.vonMangoldt x.2.1 := by
        refine Finset.sum_bij'
          (fun ad _ => (⟨ad.1 * ad.2, ad⟩ : Σ _b : ℕ, ℕ × ℕ))
          (fun x _ => x.2)
          (fun ad had => by
            rcases Finset.mem_filter.mp had with ⟨hprod, hleB⟩
            rcases Finset.mem_product.mp hprod with ⟨ha, hd⟩
            rw [Finset.mem_Icc] at ha hd
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha.1 hd.1, hleB⟩,
                Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos ha.1 hd.1).ne'⟩⟩, ha.2, hd.2⟩)
          (fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨hsig, h1V, h2V⟩
            rcases Finset.mem_sigma.mp hsig with ⟨hb, hanti⟩
            rw [Finset.mem_Icc] at hb
            have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
            have hx1 : 1 ≤ x.2.1 := by
              rcases eq_or_ne x.2.1 0 with h0 | _
              · exfalso; rw [h0, zero_mul] at hprod; omega
              · omega
            have hx2 : 1 ≤ x.2.2 := by
              rcases eq_or_ne x.2.2 0 with h0 | _
              · exfalso; rw [h0, mul_zero] at hprod; omega
              · omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨hx1, h1V⟩, Finset.mem_Icc.mpr ⟨hx2, h2V⟩⟩, by omega⟩)
          (fun _ _ => rfl)
          (fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨hsig, _⟩
            rcases Finset.mem_sigma.mp hsig with ⟨_, hanti⟩
            have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
            cases x with | mk b pair => dsimp only at hprod ⊢; subst hprod; rfl)
          (fun _ _ => rfl)
      have hdiv_sum :
          (∑ x ∈ S_div, ArithmeticFunction.vonMangoldt x.2.1) ≤
            (B₀ : ℝ) * Real.log (4 * (X : ℝ)) := by
        dsimp only [S_div]
        rw [Finset.sum_sigma]
        calc (∑ b ∈ Finset.Icc 1 B₀, ∑ p ∈ b.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1)
            = ∑ b ∈ Finset.Icc 1 B₀, Real.log (b : ℝ) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
              have hconv : (∑ p ∈ b.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1) =
                  ((ArithmeticFunction.vonMangoldt *
                    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b) := by
                rw [ArithmeticFunction.mul_apply]
                refine Finset.sum_congr rfl fun p hp => ?_
                have hp2_ne : p.2 ≠ 0 := by
                  intro h0
                  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
                  rw [h0, mul_zero] at hprod; omega
                simp [ArithmeticFunction.zeta_apply, hp2_ne]
              rw [hconv, ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
          _ ≤ ∑ _b ∈ Finset.Icc 1 B₀, Real.log (4 * (X : ℝ)) := by
              refine Finset.sum_le_sum fun b hb => ?_
              obtain ⟨hb1, hbB⟩ := Finset.mem_Icc.mp hb
              exact Real.log_le_log (Nat.cast_pos.mpr hb1)
                (by have : (b : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (le_trans hbB hB0_X); linarith)
          _ = (B₀ : ℝ) * Real.log (4 * (X : ℝ)) := by
              simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hle_tot : (∑ ad ∈ P_small, ArithmeticFunction.vonMangoldt ad.1) ≤
          (B₀ : ℝ) * Real.log (4 * (X : ℝ)) := by
        rw [hbij_filt]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hdiv_sum
      calc (∑ ad ∈ P_small, ArithmeticFunction.vonMangoldt ad.1 * C_BV * (X : ℝ) ^ (-(2 * σ)))
          = (∑ ad ∈ P_small, ArithmeticFunction.vonMangoldt ad.1) * (C_BV * (X : ℝ) ^ (-(2 * σ))) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((B₀ : ℝ) * Real.log (4 * (X : ℝ))) * (C_BV * (X : ℝ) ^ (-(2 * σ))) :=
            mul_le_mul_of_nonneg_right hle_tot (by positivity)
        _ = C_BV * Real.log (4 * (X : ℝ)) * (B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by ring
    have hlog_le3 : Real.log (4 * (X : ℝ)) ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hlog4X_ge1 (by omega : 1 ≤ 3)
    calc ‖∑ ad ∈ (Finset.Icc 1 V ×ˢ Finset.Icc 1 (32 * V)).filter
              (fun ad => 4 * 2 ^ Nat.log 2 ad.1 * 2 ^ Nat.log 2 ad.2 ≤ B₀),
            ((ArithmeticFunction.vonMangoldt ad.1 * jetClearedMoebius V ad.2 : ℝ) : ℂ) *
              ∑ m ∈ Finset.Ico ((X - 1) / (ad.1 * ad.2) + 1) ((2 * X - 1) / (ad.1 * ad.2) + 1),
                ((ad.1 * ad.2 * m : ℕ) : ℂ) ^ (-s)‖
        ≤ ∑ ad ∈ P_small,
            ArithmeticFunction.vonMangoldt ad.1 * C_BV *
              ((12 * Real.pi / (((ad.1 * ad.2 : ℕ) : ℝ) * T_lo)) * (X : ℝ) ^ (1 - 2 * σ) +
                (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum fun ad had => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun ad _ _ => by
              have := @ArithmeticFunction.vonMangoldt_nonneg ad.1; positivity)
          have hmemP := hsub_P had
          obtain ⟨hprod, had_B0⟩ := Finset.mem_filter.mp hmemP
          obtain ⟨ha, hd⟩ := Finset.mem_product.mp hprod
          have ha1 : 1 ≤ ad.1 := (Finset.mem_Icc.mp ha).1
          have hd1 : 1 ≤ ad.2 := (Finset.mem_Icc.mp hd).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hC_BV V hV1 ad.2) ArithmeticFunction.vonMangoldt_nonneg)
            (hsmall_fiber ha1 hd1 had_B0) (norm_nonneg _)
            (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ = (∑ ad ∈ P_small,
            ArithmeticFunction.vonMangoldt ad.1 * C_BV *
              ((12 * Real.pi / (((ad.1 * ad.2 : ℕ) : ℝ) * T_lo)) * (X : ℝ) ^ (1 - 2 * σ))) +
          (∑ ad ∈ P_small,
            ArithmeticFunction.vonMangoldt ad.1 * C_BV * (X : ℝ) ^ (-(2 * σ))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 192 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / T_lo) +
            C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * (B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
          refine add_le_add hsum1_le (hsum2_le.trans ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le3 (by positivity)) hB0_pos.le)
            (Real.rpow_nonneg hX_pos.le _)
      _ ≤ C_KL3 * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (1 - 2 * σ) / T_lo + (B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
          dsimp only [C_KL3]
          have h1 : 0 ≤ C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / T_lo) := by
            positivity
          have h2 : 0 ≤ Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 *
              ((B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by positivity
          have h3 : 0 ≤ C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
            positivity
          linarith
  · -- 3. Three-pairing geometric-mean bound on `threeFactorLargeBoxSheet`.
    intro S hsep hmemT
    have hV_leX : V ≤ X := le_of_lt (lt_of_le_of_lt (Nat.le_mul_self V) hV2X)
    set L_boxes := (allThreeFactorBoxes V).filter (fun jk => ¬(4 * 2 ^ jk.1 * 2 ^ jk.2 ≤ B₀))
    have hL_card : (L_boxes.card : ℝ) ≤ 25 * (Real.log (4 * (X : ℝ))) ^ 3 := by
      have hsub : (L_boxes.card : ℝ) ≤ ((allThreeFactorBoxes V).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have h1 := nat_log_two_32V_add_one_le hV1 hV_leX hX16
      have hall_card : ((allThreeFactorBoxes V).card : ℝ) ≤ 25 * (Real.log (4 * (X : ℝ))) ^ 2 := by
        unfold allThreeFactorBoxes
        rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
        calc (((Nat.log 2 (32 * V) + 1 : ℕ) : ℝ) * ((Nat.log 2 (32 * V) + 1 : ℕ) : ℝ))
            ≤ (5 * Real.log (4 * (X : ℝ))) * (5 * Real.log (4 * (X : ℝ))) :=
              mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
          _ = 25 * (Real.log (4 * (X : ℝ))) ^ 2 := by ring
      have hsq_le3 : (Real.log (4 * (X : ℝ))) ^ 2 ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
        nlinarith [sq_nonneg (Real.log (4 * (X : ℝ)))]
      exact hsub.trans (hall_card.trans (by
        have : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 2 := sq_nonneg _; linarith))
    set B_tri : ℝ := T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) +
      T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1
    have hBtri_nn : 0 ≤ B_tri := by dsimp only [B_tri]; positivity
    calc (∑ ω ∈ S,
            ‖threeFactorLargeBoxSheet V B₀ X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖)
        ≤ ∑ ω ∈ S, ∑ jk ∈ L_boxes,
            ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) jk‖ := by
          refine Finset.sum_le_sum fun ω _ => ?_
          unfold threeFactorLargeBoxSheet
          exact norm_sum_le L_boxes _
      _ = ∑ jk ∈ L_boxes, ∑ ω ∈ S,
            ‖threeFactorBoxSheet V X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) jk‖ := Finset.sum_comm
      _ ≤ (L_boxes.card : ℝ) *
            (1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ) * B_tri +
              (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ))) := by
          refine (Finset.sum_le_sum fun jk hjk => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
          exact sum_norm_largeThreeFactorBox_finset_le hσ0 hσ1 hC_BV1 hV1 hV2X hX16 hB0_1
            (hC_BV V hV1) hThi1 S hsep hmemT (j := jk.1) (k := jk.2) (Finset.mem_filter.mp hjk).2
      _ ≤ (25 * (Real.log (4 * (X : ℝ))) ^ 3) *
            (1612800 * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (1 - 2 * σ) * B_tri +
              (S.card : ℝ) * 1536 * C_BV * (Real.log (4 * (X : ℝ))) ^ 4 * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hL_card (by positivity)
      _ ≤ C_tri * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) * B_tri +
            (S.card : ℝ) * C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (-(2 * σ)) := by
          dsimp only [C_tri, C_perr3]
          have h1 : 0 ≤ C_BV * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) * B_tri := by
            positivity
          have h2 : 0 ≤ (S.card : ℝ) * C_BV * (Real.log (4 * (X : ℝ))) ^ 7 *
              (X : ℝ) ^ (-(2 * σ)) := by positivity
          linarith


/-! ### Part 4: Full-Mode `ζ`-Free Sparse Resonance Across `max α (2α - 1 / 3) < θ ≤ 1` and All-`α` Sublinear Sparse Resonance Above `2 / 3` -/

private lemma tendsto_log_pow_div_rpow_zero_tri (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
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

private lemma card_oneSeparated_le_diam_tri {S : Finset ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ x ∈ S, |x| ≤ R) :
    (S.card : ℝ) ≤ 2 * R + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 :=
      ⟨S.card - 1, by have := Finset.card_pos.mpr hne; omega⟩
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

private lemma card_highShell_div_rpow_le_tri
    {σ K α θ ε b v C_opt C_bilin C_perr C_KL3 C_tri C_perr3 : ℝ}
    (_hσ0 : 0 < σ) (hK : 0 < K) (hα0 : 0 < α) (hθ_pos : 0 < θ) (hε_pos : 0 < ε)
    (hb_def : b = 1 - θ - ε) (hαε_le_θ : α + ε ≤ θ)
    (hCopt_pos : 0 < C_opt) (hCbilin_pos : 0 < C_bilin) (hCperr_pos : 0 < C_perr)
    (hCKL3_pos : 0 < C_KL3) (hCtri_pos : 0 < C_tri)
    (hCopt : ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 256 * U * V ≤ X →
      |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
      let s := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
      ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
        C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)))
    (hbilin : ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 16 ≤ X →
      ∀ {T : ℝ}, 1 ≤ T → ∀ (S : Finset ℝ),
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → (∀ x ∈ S, |x| ≤ T) →
        (∑ ω ∈ S, ‖jetClearedDyadicTypeIIMode U V (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) ≤
          C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) *
            (T / Real.sqrt (X : ℝ) + Real.sqrt (T / (U : ℝ)) + Real.sqrt (T / (V : ℝ)) + 1) +
          (S.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)))
    (htri3 : ∀ {V B₀ X : ℕ}, 1 ≤ V → V * V < X → 16 ≤ X → 1 ≤ B₀ → B₀ ≤ X →
      (∀ s : ℂ, threeFactorSmoothZetaSheet V s X =
        threeFactorSmallBoxSheet V B₀ X s + threeFactorLargeBoxSheet V B₀ X s) ∧
      (∀ {T_lo T_hi : ℝ}, 1 ≤ T_lo → T_lo ≤ T_hi →
        3 * T_hi ≤ 4 * Real.pi * ((X : ℝ) / (B₀ : ℝ)) →
        (∀ {ω : ℝ}, T_lo ≤ |ω| → |ω| ≤ T_hi →
          ‖threeFactorSmallBoxSheet V B₀ X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖ ≤
            C_KL3 * (Real.log (4 * (X : ℝ))) ^ 3 *
              ((X : ℝ) ^ (1 - 2 * σ) / T_lo + (B₀ : ℝ) * (X : ℝ) ^ (-(2 * σ)))) ∧
        (∀ (S : Finset ℝ),
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → (∀ x ∈ S, |x| ≤ T_hi) →
          (∑ ω ∈ S, ‖threeFactorLargeBoxSheet V B₀ X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖) ≤
            C_tri * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) *
              (T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B₀ : ℝ)) +
                T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1) +
            (S.card : ℝ) * C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (-(2 * σ)))))
    {X : ℕ} (hX16 : 16 ≤ X)
    (hXv2 : 2 ≤ (X : ℝ) ^ v) (hXb2 : 2 ≤ (X : ℝ) ^ b) (hX1b2 : 2 ≤ (X : ℝ) ^ (1 - b))
    (hX2v2 : 2 ≤ (X : ℝ) ^ (1 - 2 * v)) (hX256 : 256 ≤ (X : ℝ) ^ (1 - v))
    (hXkl_v : 24 / Real.pi ≤ (X : ℝ) ^ (1 - θ - v)) (hXkl_b : 3 / (4 * Real.pi) ≤ (X : ℝ) ^ ε)
    (hI_small : C_opt * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ (1 - α - v)) ≤ K / 4)
    (hKL_small : C_KL3 * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ ε +
      (Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ (1 - α - b)) ≤ K / 4)
    (hP_small : (C_perr + C_perr3) * ((Real.log (4 * (X : ℝ))) ^ 7 / (X : ℝ) ^ (1 - α)) ≤ K / 4)
    (S_X : Finset ℝ)
    (hsep_X : ∀ x ∈ S_X, ∀ y ∈ S_X, x ≠ y → 1 ≤ |x - y|)
    (hmem_X : ∀ x ∈ S_X, |x| ≤ (X : ℝ) ^ θ)
    (hlarge_X : ∀ ω ∈ S_X,
      K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    (((S_X.filter (fun ω => ¬(|ω| ≤ (X : ℝ) ^ (α + ε)))).card : ℝ) / (X : ℝ) ^ θ) ≤
      (16 * (C_bilin + C_tri) / K) *
        ((((Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ (1 / 2 - α) +
            (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ ((θ + v) / 2 - α)) +
          (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ ((θ + b) / 2 - α)) +
          (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ (θ / 2 + 1 / 6 - α) +
          (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ (θ - α)) := by
  let S_hi : Finset ℝ := S_X.filter (fun ω => ¬(|ω| ≤ (X : ℝ) ^ (α + ε)))
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have := two_le_log_four_mul_tri hX16; linarith
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := lt_of_lt_of_le zero_lt_one hlog4X_ge1
  set V_X : ℕ := max 1 ⌊(X : ℝ) ^ v⌋₊
  set B_X : ℕ := max 1 ⌊(X : ℝ) ^ b⌋₊
  have hVX1 : 1 ≤ V_X := le_max_left 1 _
  have hBX1 : 1 ≤ B_X := le_max_left 1 _
  have hVX_pos : (0 : ℝ) < (V_X : ℝ) := Nat.cast_pos.mpr hVX1
  have hBX_pos : (0 : ℝ) < (B_X : ℝ) := Nat.cast_pos.mpr hBX1
  have hVX_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
    dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.floor_le (by positivity))
  have hVX_ge : (1 / 4 : ℝ) * (X : ℝ) ^ v ≤ (V_X : ℝ) := by
    have h1 : (X : ℝ) ^ v - 1 ≤ (⌊(X : ℝ) ^ v⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ v); linarith
    have h2 : (⌊(X : ℝ) ^ v⌋₊ : ℝ) ≤ (V_X : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hBX_le : (B_X : ℝ) ≤ (X : ℝ) ^ b := by
    dsimp only [B_X]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.floor_le (by positivity))
  have hBX_ge : (1 / 4 : ℝ) * (X : ℝ) ^ b ≤ (B_X : ℝ) := by
    have h1 : (X : ℝ) ^ b - 1 ≤ (⌊(X : ℝ) ^ b⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ b); linarith
    have h2 : (⌊(X : ℝ) ^ b⌋₊ : ℝ) ≤ (B_X : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hBX_le_X : B_X ≤ X := by
    have hr : (B_X : ℝ) ≤ (X : ℝ) := by
      calc (B_X : ℝ) ≤ (X : ℝ) ^ b := hBX_le
        _ ≤ (X : ℝ) ^ (1 - b) * (X : ℝ) ^ b :=
            le_mul_of_one_le_left (Real.rpow_nonneg hX_pos.le b) (by linarith)
        _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        _ = (X : ℝ) := Real.rpow_one _
    exact Nat.cast_le.mp hr
  have hV2_lt_X : V_X * V_X < X := by
    have hV2_le : ((V_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 * v) := by
      rw [Nat.cast_mul, show (2 : ℝ) * v = v + v by ring, Real.rpow_add hX_pos]
      exact mul_le_mul hVX_le hVX_le (Nat.cast_nonneg _) (by positivity)
    have hr : ((V_X * V_X : ℕ) : ℝ) < (X : ℝ) := by
      have hprod : 2 * (X : ℝ) ^ (2 * v) ≤ (X : ℝ) := by
        calc 2 * (X : ℝ) ^ (2 * v)
            ≤ (X : ℝ) ^ (1 - 2 * v) * (X : ℝ) ^ (2 * v) :=
              mul_le_mul_of_nonneg_right hX2v2 (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
          _ = (X : ℝ) := Real.rpow_one _
      have hv2_pos : 0 < (X : ℝ) ^ (2 * v) := Real.rpow_pos_of_pos hX_pos _
      linarith
    exact Nat.cast_lt.mp hr
  have hVX_lt_X : V_X < X := lt_of_le_of_lt (Nat.le_mul_self V_X) hV2_lt_X
  have h256_nat : 256 * 1 * V_X ≤ X := by
    have hr : (((256 * 1 * V_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
      calc (((256 * 1 * V_X : ℕ) : ℝ)) = 256 * (V_X : ℝ) := by push_cast; ring
        _ ≤ (X : ℝ) ^ (1 - v) * (X : ℝ) ^ v :=
            mul_le_mul hX256 hVX_le (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        _ = (X : ℝ) := Real.rpow_one _
    exact Nat.cast_le.mp hr
  set T_lo : ℝ := (X : ℝ) ^ (α + ε)
  set T_hi : ℝ := (X : ℝ) ^ θ
  have hTlo1 : 1 ≤ T_lo := Real.one_le_rpow hX_ge1 (by linarith)
  have hThi1 : 1 ≤ T_hi := Real.one_le_rpow hX_ge1 hθ_pos.le
  have hTlo_hi : T_lo ≤ T_hi := Real.rpow_le_rpow_of_exponent_le hX_ge1 hαε_le_θ
  have h3Thi_kl : 3 * T_hi ≤ 4 * Real.pi * ((X : ℝ) / (B_X : ℝ)) := by
    have hpi_pos := Real.pi_pos
    have h1 : (1 : ℝ) ≤ (4 * Real.pi / 3) * (X : ℝ) ^ ε := by
      have hm := mul_le_mul_of_nonneg_left hXkl_b (by positivity : 0 ≤ 4 * Real.pi / 3)
      have hid : (4 * Real.pi / 3) * (3 / (4 * Real.pi)) = 1 := by field_simp [hpi_pos.ne']
      rwa [hid] at hm
    have hpow_id : (X : ℝ) ^ θ * (X : ℝ) ^ ε = (X : ℝ) / (X : ℝ) ^ b := by
      calc (X : ℝ) ^ θ * (X : ℝ) ^ ε
          = (X : ℝ) ^ (1 - b) := by rw [← Real.rpow_add hX_pos]; congr 1; rw [hb_def]; ring
        _ = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ b := Real.rpow_sub hX_pos 1 b
        _ = (X : ℝ) / (X : ℝ) ^ b := by rw [Real.rpow_one]
    calc 3 * T_hi
        ≤ 3 * ((X : ℝ) ^ θ * ((4 * Real.pi / 3) * (X : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (Real.rpow_nonneg hX_pos.le θ) h1) (by norm_num)
      _ = 4 * Real.pi * ((X : ℝ) ^ θ * (X : ℝ) ^ ε) := by ring
      _ = 4 * Real.pi * ((X : ℝ) / (X : ℝ) ^ b) := by rw [hpow_id]
      _ ≤ 4 * Real.pi * ((X : ℝ) / (B_X : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hX_pos.le hBX_pos hBX_le) (by positivity)
  obtain ⟨hsplit_tri, hsmall_kl_all⟩ := htri3 hVX1 hV2_lt_X hX16 hBX1 hBX_le_X
  obtain ⟨hsmall_kl, hlarge_tri⟩ := hsmall_kl_all hTlo1 hTlo_hi h3Thi_kl
  have hpt_high : ∀ ω ∈ S_hi,
      (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖jetClearedDyadicTypeIIMode V_X V_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ +
          ‖threeFactorLargeBoxSheet V_X B_X X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖ := by
    intro ω hω
    obtain ⟨hω_S, hω_gt⟩ := Finset.mem_filter.mp hω
    have hω_lo : T_lo ≤ |ω| := (not_le.mp hω_gt).le
    have hω_hi : |ω| ≤ T_hi := hmem_X ω hω_S
    set s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    have hω_kl_v : |-ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((1 * V_X : ℕ) : ℝ)) := by
      rw [abs_neg, Nat.one_mul]
      refine hω_hi.trans ?_
      have hpi_pos := Real.pi_pos
      have h1 : (1 : ℝ) ≤ (Real.pi / 24) * (X : ℝ) ^ (1 - θ - v) := by
        have hm := mul_le_mul_of_nonneg_left hXkl_v (by positivity : 0 ≤ Real.pi / 24)
        have hid : (Real.pi / 24) * (24 / Real.pi) = 1 := by field_simp [hpi_pos.ne']
        rwa [hid] at hm
      have hpow_id : (X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ - v) = (X : ℝ) / (X : ℝ) ^ v := by
        calc (X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ - v)
            = (X : ℝ) ^ (1 - v) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
          _ = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ v := Real.rpow_sub hX_pos 1 v
          _ = (X : ℝ) / (X : ℝ) ^ v := by rw [Real.rpow_one]
      calc (X : ℝ) ^ θ
          ≤ (X : ℝ) ^ θ * ((Real.pi / 24) * (X : ℝ) ^ (1 - θ - v)) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hX_pos.le θ) h1
        _ = (Real.pi / 24) * ((X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ - v)) := by ring
        _ = (Real.pi / 24) * ((X : ℝ) / (X : ℝ) ^ v) := by rw [hpow_id]
        _ ≤ (Real.pi / 24) * ((X : ℝ) / (V_X : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hX_pos.le hVX_pos hVX_le) (by positivity)
    have htypeI_le :
        ‖jetClearedDyadicTypeIMode 1 V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
          (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      have hrew_s : s₀ = ((2 * σ : ℝ) : ℂ) + ((-ω : ℝ) : ℂ) * Complex.I := by
        dsimp only [s₀]; push_cast; ring
      rw [hrew_s]
      refine (hCopt (-ω) le_rfl hVX1 h256_nat hω_kl_v).trans ?_
      rw [Nat.one_mul]
      calc C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (V_X : ℝ) * (X : ℝ) ^ (-(2 * σ))
          ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ v * (X : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hVX_le (by positivity))
              (Real.rpow_nonneg hX_pos.le _)
        _ = (C_opt * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ (1 - α - v))) *
              (X : ℝ) ^ (1 - 2 * σ - α) := by
            have : (X : ℝ) ^ v * (X : ℝ) ^ (-(2 * σ)) =
                (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α - v) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
            rw [mul_assoc (C_opt * _), this]; ring
        _ ≤ (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hI_small (Real.rpow_nonneg hX_pos.le _)
    have hsmall_le :
        ‖threeFactorSmallBoxSheet V_X B_X X s₀‖ ≤ (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      refine (hsmall_kl hω_lo hω_hi).trans ?_
      have h1 : (X : ℝ) ^ (1 - 2 * σ) / T_lo =
          (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ ε := by
        dsimp only [T_lo]
        rw [← Real.rpow_sub hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
      have h2 : (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤
          (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α - b) := by
        calc (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))
            ≤ (X : ℝ) ^ b * (X : ℝ) ^ (-(2 * σ)) :=
              mul_le_mul_of_nonneg_right hBX_le (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α - b) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
      calc C_KL3 * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (1 - 2 * σ) / T_lo + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ)))
          ≤ C_KL3 * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ ε +
              (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α - b)) :=
            mul_le_mul_of_nonneg_left (by rw [h1]; linarith) (by positivity)
        _ = (C_KL3 * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ ε +
              (Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ (1 - α - b))) *
              (X : ℝ) ^ (1 - 2 * σ - α) := by ring
        _ ≤ (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hKL_small (Real.rpow_nonneg hX_pos.le _)
    have hdecomp := (jetClearedDyadicTypeIIMode_one_left_eq_high_add_threeFactor hVX1 hVX_lt_X s₀).2
    rw [hsplit_tri s₀] at hdecomp
    have hfull := hlarge_X ω hω_S
    change K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
      ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ at hfull
    rw [hdecomp] at hfull
    have ht1 := norm_add_le
      ((jetClearedDyadicTypeIMode 1 V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X) +
        jetClearedDyadicTypeIIMode V_X V_X s₀ X)
      (threeFactorSmallBoxSheet V_X B_X X s₀ + threeFactorLargeBoxSheet V_X B_X X s₀)
    have ht2 := norm_add_le
      (jetClearedDyadicTypeIMode 1 V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X)
      (jetClearedDyadicTypeIIMode V_X V_X s₀ X)
    have ht3 := norm_add_le
      (threeFactorSmallBoxSheet V_X B_X X s₀)
      (threeFactorLargeBoxSheet V_X B_X X s₀)
    linarith
  have hsep_hi : ∀ x ∈ S_hi, ∀ y ∈ S_hi, x ≠ y → 1 ≤ |x - y| :=
    fun x hx y hy => hsep_X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  have hmem_hi : ∀ x ∈ S_hi, |x| ≤ T_hi :=
    fun x hx => hmem_X x (Finset.mem_filter.mp hx).1
  have hsum_lo :
      (S_hi.card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α)) ≤
        (∑ ω ∈ S_hi, ‖jetClearedDyadicTypeIIMode V_X V_X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) +
        (∑ ω ∈ S_hi, ‖threeFactorLargeBoxSheet V_X B_X X (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖) := by
    rw [← Finset.sum_add_distrib]
    calc (S_hi.card : ℝ) * ((K / 2) * (X : ℝ) ^ (1 - 2 * σ - α))
        = ∑ _ω ∈ S_hi, (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hpt_high
  have hb_II := hbilin hVX1 hVX1 hX16 hThi1 S_hi hsep_hi hmem_hi
  have hb_tri := hlarge_tri S_hi hsep_hi hmem_hi
  have hlog8_le10 : (Real.log (4 * (X : ℝ))) ^ 8 ≤ (Real.log (4 * (X : ℝ))) ^ 10 :=
    pow_le_pow_right₀ hlog4X_ge1 (by omega : 8 ≤ 10)
  have hlog5_le7 : (Real.log (4 * (X : ℝ))) ^ 5 ≤ (Real.log (4 * (X : ℝ))) ^ 7 :=
    pow_le_pow_right₀ hlog4X_ge1 (by omega : 5 ≤ 7)
  have hperr_le :
      (S_hi.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) +
        (S_hi.card : ℝ) * C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (-(2 * σ)) ≤
      (S_hi.card : ℝ) * ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α)) := by
    have hpow_p : (X : ℝ) ^ (-(2 * σ)) =
        (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_sub hX_pos]; congr 1; ring
    have h1 :
        C_perr * (Real.log (4 * (X : ℝ))) ^ 5 + C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 ≤
          (C_perr + C_perr3) * (Real.log (4 * (X : ℝ))) ^ 7 := by
      calc C_perr * (Real.log (4 * (X : ℝ))) ^ 5 + C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7
          ≤ C_perr * (Real.log (4 * (X : ℝ))) ^ 7 + C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left hlog5_le7 hCperr_pos.le) le_rfl
        _ = (C_perr + C_perr3) * (Real.log (4 * (X : ℝ))) ^ 7 := by ring
    calc (S_hi.card : ℝ) * C_perr * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (-(2 * σ)) +
          (S_hi.card : ℝ) * C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (-(2 * σ))
        = (S_hi.card : ℝ) *
            (C_perr * (Real.log (4 * (X : ℝ))) ^ 5 + C_perr3 * (Real.log (4 * (X : ℝ))) ^ 7) *
            (X : ℝ) ^ (-(2 * σ)) := by ring
      _ ≤ (S_hi.card : ℝ) *
            ((C_perr + C_perr3) * (Real.log (4 * (X : ℝ))) ^ 7) * (X : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
            (Real.rpow_nonneg hX_pos.le _)
      _ = (S_hi.card : ℝ) *
            (((C_perr + C_perr3) * ((Real.log (4 * (X : ℝ))) ^ 7 / (X : ℝ) ^ (1 - α))) *
              (X : ℝ) ^ (1 - 2 * σ - α)) := by rw [hpow_p]; ring
      _ ≤ (S_hi.card : ℝ) * ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hP_small (Real.rpow_nonneg hX_pos.le _))
            (Nat.cast_nonneg _)
  have hsqrt_V : Real.sqrt (T_hi / (V_X : ℝ)) ≤ 2 * (X : ℝ) ^ ((θ - v) / 2) := by
    have hrat : T_hi / (V_X : ℝ) ≤ 4 * (X : ℝ) ^ (θ - v) := by
      dsimp only [T_hi]
      rw [Real.rpow_sub hX_pos, mul_div_assoc', div_le_div_iff₀ hVX_pos (Real.rpow_pos_of_pos hX_pos v)]
      have hm := mul_le_mul_of_nonneg_left hVX_ge (Real.rpow_nonneg hX_pos.le θ)
      have heq : (X : ℝ) ^ θ * ((1 / 4 : ℝ) * (X : ℝ) ^ v) = (1 / 4 : ℝ) * ((X : ℝ) ^ θ * (X : ℝ) ^ v) := by ring
      rw [heq] at hm
      linarith only [hm]
    calc Real.sqrt (T_hi / (V_X : ℝ))
        ≤ Real.sqrt (4 * (X : ℝ) ^ (θ - v)) := Real.sqrt_le_sqrt hrat
      _ = 2 * Real.sqrt ((X : ℝ) ^ (θ - v)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ = 2 * (X : ℝ) ^ ((θ - v) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 2; ring
  have hsqrt_B : Real.sqrt (T_hi / (B_X : ℝ)) ≤ 2 * (X : ℝ) ^ ((θ - b) / 2) := by
    have hrat : T_hi / (B_X : ℝ) ≤ 4 * (X : ℝ) ^ (θ - b) := by
      dsimp only [T_hi]
      rw [Real.rpow_sub hX_pos, mul_div_assoc', div_le_div_iff₀ hBX_pos (Real.rpow_pos_of_pos hX_pos b)]
      have hm := mul_le_mul_of_nonneg_left hBX_ge (Real.rpow_nonneg hX_pos.le θ)
      have heq : (X : ℝ) ^ θ * ((1 / 4 : ℝ) * (X : ℝ) ^ b) = (1 / 4 : ℝ) * ((X : ℝ) ^ θ * (X : ℝ) ^ b) := by ring
      rw [heq] at hm
      linarith only [hm]
    calc Real.sqrt (T_hi / (B_X : ℝ))
        ≤ Real.sqrt (4 * (X : ℝ) ^ (θ - b)) := Real.sqrt_le_sqrt hrat
      _ = 2 * Real.sqrt ((X : ℝ) ^ (θ - b)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ = 2 * (X : ℝ) ^ ((θ - b) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 2; ring
  set E_sum : ℝ :=
    (X : ℝ) ^ (θ - 1 / 2) + (X : ℝ) ^ ((θ - v) / 2) + (X : ℝ) ^ ((θ - b) / 2) +
      (X : ℝ) ^ (θ / 2 - 1 / 6) + 1
  have hThi_sqrtX : T_hi / Real.sqrt (X : ℝ) = (X : ℝ) ^ (θ - 1 / 2) := by
    dsimp only [T_hi]; rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hX_pos]
  have hThi_gm : T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) = (X : ℝ) ^ (θ / 2 - 1 / 6) := by
    dsimp only [T_hi]; rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; congr 1; ring
  have hamp_II :
      T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (V_X : ℝ)) +
        Real.sqrt (T_hi / (V_X : ℝ)) + 1 ≤ 4 * E_sum := by
    rw [hThi_sqrtX]; dsimp only [E_sum]
    have : 0 ≤ (X : ℝ) ^ (θ - 1 / 2) := Real.rpow_nonneg hX_pos.le _
    have : 0 ≤ (X : ℝ) ^ ((θ - b) / 2) := Real.rpow_nonneg hX_pos.le _
    have : 0 ≤ (X : ℝ) ^ (θ / 2 - 1 / 6) := Real.rpow_nonneg hX_pos.le _
    linarith
  have hamp_tri :
      T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B_X : ℝ)) +
        T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1 ≤ 4 * E_sum := by
    rw [hThi_sqrtX, hThi_gm]; dsimp only [E_sum]
    have : 0 ≤ (X : ℝ) ^ (θ - 1 / 2) := Real.rpow_nonneg hX_pos.le _
    have : 0 ≤ (X : ℝ) ^ ((θ - v) / 2) := Real.rpow_nonneg hX_pos.le _
    have : 0 ≤ (X : ℝ) ^ ((θ - b) / 2) := Real.rpow_nonneg hX_pos.le _
    have : 0 ≤ (X : ℝ) ^ (θ / 2 - 1 / 6) := Real.rpow_nonneg hX_pos.le _
    linarith
  have hmain_II :
      C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) *
        (T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (V_X : ℝ)) +
          Real.sqrt (T_hi / (V_X : ℝ)) + 1) ≤
      4 * C_bilin * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) * E_sum := by
    have h1 : C_bilin * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (1 - 2 * σ) ≤
        C_bilin * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog8_le10 hCbilin_pos.le)
        (Real.rpow_nonneg hX_pos.le _)
    exact (mul_le_mul h1 hamp_II (by positivity) (by positivity)).trans_eq (by ring)
  have hmain_tri :
      C_tri * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) *
        (T_hi / Real.sqrt (X : ℝ) + Real.sqrt (T_hi / (B_X : ℝ)) +
          T_hi ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 6 : ℝ)) + 1) ≤
      4 * C_tri * (Real.log (4 * (X : ℝ))) ^ 10 * (X : ℝ) ^ (1 - 2 * σ) * E_sum :=
    (mul_le_mul_of_nonneg_left hamp_tri (by positivity)).trans_eq (by ring)
  have hquarter_card :
      (S_hi.card : ℝ) * ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α)) ≤
        4 * (C_bilin + C_tri) * (Real.log (4 * (X : ℝ))) ^ 10 *
          (X : ℝ) ^ (1 - 2 * σ) * E_sum := by
    linarith only [hsum_lo, hb_II, hb_tri, hperr_le, hmain_II, hmain_tri]
  have hden_pos : 0 < (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) * (X : ℝ) ^ θ := by positivity
  have hmul_inv := mul_le_mul_of_nonneg_right hquarter_card (inv_pos.mpr hden_pos).le
  have hlhs_eq :
      ((S_hi.card : ℝ) * ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α))) *
        ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) * (X : ℝ) ^ θ)⁻¹ =
      (S_hi.card : ℝ) / (X : ℝ) ^ θ := by
    have hne1 : (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≠ 0 := by positivity
    have hne2 : (X : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hX_pos θ).ne'
    field_simp [hne1, hne2]
  have hrpow_scale :
      (X : ℝ) ^ (1 - 2 * σ) / ((X : ℝ) ^ (1 - 2 * σ - α) * (X : ℝ) ^ θ) =
        (X : ℝ) ^ (α - θ) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
  have hp1 : (X : ℝ) ^ (α - θ) * (X : ℝ) ^ (θ - 1 / 2) = 1 / (X : ℝ) ^ (1 / 2 - α) := by
    rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]; congr 1; ring
  have hp2 : (X : ℝ) ^ (α - θ) * (X : ℝ) ^ ((θ - v) / 2) = 1 / (X : ℝ) ^ ((θ + v) / 2 - α) := by
    rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]; congr 1; ring
  have hp3 : (X : ℝ) ^ (α - θ) * (X : ℝ) ^ ((θ - b) / 2) = 1 / (X : ℝ) ^ ((θ + b) / 2 - α) := by
    rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]; congr 1; ring
  have hp4 : (X : ℝ) ^ (α - θ) * (X : ℝ) ^ (θ / 2 - 1 / 6) =
      1 / (X : ℝ) ^ (θ / 2 + 1 / 6 - α) := by
    rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]; congr 1; ring
  have hp5 : (X : ℝ) ^ (α - θ) * 1 = 1 / (X : ℝ) ^ (θ - α) := by
    rw [mul_one, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]; congr 1; ring
  have hrhs_eq :
      (4 * (C_bilin + C_tri) * (Real.log (4 * (X : ℝ))) ^ 10 *
        (X : ℝ) ^ (1 - 2 * σ) * E_sum) *
        ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) * (X : ℝ) ^ θ)⁻¹ =
      (16 * (C_bilin + C_tri) / K) *
        ((((Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ (1 / 2 - α) +
            (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ ((θ + v) / 2 - α)) +
          (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ ((θ + b) / 2 - α)) +
          (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ (θ / 2 + 1 / 6 - α) +
          (Real.log (4 * (X : ℝ))) ^ 10 / (X : ℝ) ^ (θ - α)) := by
    calc (4 * (C_bilin + C_tri) * (Real.log (4 * (X : ℝ))) ^ 10 *
          (X : ℝ) ^ (1 - 2 * σ) * E_sum) *
          ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) * (X : ℝ) ^ θ)⁻¹
        = (16 * (C_bilin + C_tri) / K) * (Real.log (4 * (X : ℝ))) ^ 10 *
            (((X : ℝ) ^ (1 - 2 * σ) / ((X : ℝ) ^ (1 - 2 * σ - α) * (X : ℝ) ^ θ)) * E_sum) := by
          rw [mul_assoc (K / 4), mul_inv, inv_div]; ring
      _ = (16 * (C_bilin + C_tri) / K) * (Real.log (4 * (X : ℝ))) ^ 10 *
            ((X : ℝ) ^ (α - θ) * (X : ℝ) ^ (θ - 1 / 2) +
              (X : ℝ) ^ (α - θ) * (X : ℝ) ^ ((θ - v) / 2) +
              (X : ℝ) ^ (α - θ) * (X : ℝ) ^ ((θ - b) / 2) +
              (X : ℝ) ^ (α - θ) * (X : ℝ) ^ (θ / 2 - 1 / 6) +
              (X : ℝ) ^ (α - θ) * 1) := by
          rw [hrpow_scale]; dsimp only [E_sum]; ring
      _ = _ := by rw [hp1, hp2, hp3, hp4, hp5]; ring
  rwa [hlhs_eq, hrhs_eq] at hmul_inv

/-- **Full-mode (`D_Λ - S_dyad`) `ζ`-free sparse resonance across `max α (2α - 1 / 3) < θ ≤ 1`:**
proved unconditionally without `riemannZeta`, `zeroReSup`, or PNT, for **every** `0 < σ < 1 / 2`,
`K > 0`, `0 < α < 1 / 2`, and **every** `max α (2α - 1 / 3) < θ ≤ 1`, any family of `1`-separated
sets `S X ⊆ [-X^θ, X^θ]` on which `‖D_Λ(2σ - iω, X) - S_dyad(2σ - iω, X)‖ ≥ K X^{1 - 2σ - α}`
satisfies `(S X).card / X^θ → 0` as `X → ∞`. -/
theorem tendsto_zero_largeValues_fullMode_sub_two_alpha_sub_third
    {σ K α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hK : 0 < K)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ_lo : max α (2 * α - 1 / 3) < θ) (hθ1 : θ ≤ 1)
    (S : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ X : ℕ, ∀ x ∈ S X, |x| ≤ (X : ℝ) ^ θ)
    (hlarge : ∀ X : ℕ, 16 ≤ X →
      ∀ ω ∈ S X,
        K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
  by_cases hsuper : 2 * α < θ
  · have hmax_4α : max α (4 * α - 1) < θ := max_lt (by linarith) (by linarith)
    exact tendsto_zero_largeValues_fullMode_sub_two_alpha
      hσ0 hσ1 hK hα0 hα_half hmax_4α hθ1 S hsep hmem hlarge
  · have hθ_le_2α : θ ≤ 2 * α := not_lt.mp hsuper
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt hθ_le_2α (by linarith)
    obtain ⟨hα_lt_θ, h2α_third_lt_θ⟩ := max_lt_iff.mp hθ_lo
    have hθ_pos : 0 < θ := lt_of_lt_of_le hα0 hα_lt_θ.le
    set δ₀ : ℝ := min (min (θ - α) (1 / 2 - α)) (min (1 - θ) (θ - (2 * α - 1 / 3)))
    have hδ0_pos : 0 < δ₀ :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have hδ_le1 : δ₀ ≤ θ - α := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le2 : δ₀ ≤ 1 / 2 - α := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le3 : δ₀ ≤ 1 - θ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le4 : δ₀ ≤ θ - (2 * α - 1 / 3) := (min_le_right _ _).trans (min_le_right _ _)
    set ε : ℝ := δ₀ / 2
    set b : ℝ := 1 - θ - ε
    set v : ℝ := min (1 / 2) (1 - θ) - ε
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hlow_exp : 0 < θ - (α + ε) := by dsimp only [ε]; linarith
    have hv_pos : 0 < v := by
      have hmin_ge : 2 * ε ≤ min (1 / 2) (1 - θ) :=
        le_min (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
      dsimp only [v]; linarith
    have h2v_lt1 : 0 < 1 - 2 * v := by
      have hm : min (1 / 2 : ℝ) (1 - θ) ≤ 1 / 2 := min_le_left _ _
      dsimp only [v]; linarith
    have hb_pos : 0 < b := by dsimp only [b, ε]; linarith
    have h1b_pos : 0 < 1 - b := by dsimp only [b]; linarith
    have h1θv_pos : 0 < 1 - θ - v := by
      have hm : min (1 / 2 : ℝ) (1 - θ) ≤ 1 - θ := min_le_right _ _
      dsimp only [v]; linarith
    have h1v_pos : 0 < 1 - v := by linarith
    have h1αv_pos : 0 < 1 - α - v := by linarith
    have h1αb_pos : 0 < 1 - α - b := by dsimp only [b]; linarith
    have hV_exp_pos : 0 < (θ + v) / 2 - α := by
      rcases le_total (1 / 2 : ℝ) (1 - θ) with hcase | hcase
      · have hv_eq : v = 1 / 2 - ε := by dsimp only [v]; rw [min_eq_left hcase]
        rw [hv_eq]; dsimp only [ε]; linarith
      · have hv_eq : v = 1 - θ - ε := by dsimp only [v]; rw [min_eq_right hcase]
        rw [hv_eq]; dsimp only [ε]; linarith
    have hB_exp_pos : 0 < (θ + b) / 2 - α := by dsimp only [b, ε]; linarith
    have hGM_exp_pos : 0 < θ / 2 + 1 / 6 - α := by linarith
    let S_low (X : ℕ) : Finset ℝ := (S X).filter (fun ω => |ω| ≤ (X : ℝ) ^ (α + ε))
    let S_high (X : ℕ) : Finset ℝ := (S X).filter (fun ω => ¬(|ω| ≤ (X : ℝ) ^ (α + ε)))
    have hcard_split : ∀ X : ℕ,
        ((S X).card : ℝ) = ((S_low X).card : ℝ) + ((S_high X).card : ℝ) := fun X => by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S X)
        (fun ω => |ω| ≤ (X : ℝ) ^ (α + ε))).symm
    have hlow_zero : Tendsto (fun X : ℕ => ((S_low X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
      have hm1 : Tendsto (fun X : ℕ =>
          2 * (X : ℝ) ^ (-(θ - (α + ε))) + (X : ℝ) ^ (-θ)) atTop (𝓝 0) := by
        have h1 := ((tendsto_rpow_neg_atTop hlow_exp).comp
          tendsto_natCast_atTop_atTop).const_mul 2
        have h2 := (tendsto_rpow_neg_atTop hθ_pos).comp tendsto_natCast_atTop_atTop
        have hsum := h1.add h2
        simpa only [Function.comp_def, mul_zero, add_zero] using hsum
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hm1
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hc := card_oneSeparated_le_diam_tri (Real.rpow_nonneg hX_pos.le (α + ε))
        (fun x hx y hy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        (fun x hx => (Finset.mem_filter.mp hx).2)
      refine (div_le_div_of_nonneg_right hc (Real.rpow_nonneg hX_pos.le θ)).trans (le_of_eq ?_)
      rw [add_div, mul_div_assoc, ← Real.rpow_sub hX_pos,
        show α + ε - θ = -(θ - (α + ε)) by ring, one_div, ← Real.rpow_neg hX_pos.le]
    have hhigh_zero : Tendsto (fun X : ℕ => ((S_high X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
      obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
        norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
      obtain ⟨C_bilin, C_perr, hCbilin_pos, hCperr_pos, hbilin⟩ :=
        sum_norm_jetClearedDyadicTypeIIMode_finset_le_bilinear hσ0 hσ1
      obtain ⟨C_KL3, C_tri, C_perr3, hCKL3_pos, hCtri_pos, _hCperr3_pos, htri3⟩ :=
        threeFactorSmoothZetaSheet_small_and_large_box_bounds hσ0 hσ1
      have hm1 := tendsto_log_pow_div_rpow_zero_tri 10 (by linarith : 0 < 1 / 2 - α)
      have hm2 := tendsto_log_pow_div_rpow_zero_tri 10 hV_exp_pos
      have hm3 := tendsto_log_pow_div_rpow_zero_tri 10 hB_exp_pos
      have hm4 := tendsto_log_pow_div_rpow_zero_tri 10 hGM_exp_pos
      have hm5 := tendsto_log_pow_div_rpow_zero_tri 10 (by linarith : 0 < θ - α)
      have hmaj := ((((hm1.add hm2).add hm3).add hm4).add hm5).const_mul
        (16 * (C_bilin + C_tri) / K)
      simp only [add_zero, mul_zero] at hmaj
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hmaj
      have hv_top : Tendsto (fun X : ℕ => (X : ℝ) ^ v) atTop atTop :=
        (tendsto_rpow_atTop hv_pos).comp tendsto_natCast_atTop_atTop
      have hb_top : Tendsto (fun X : ℕ => (X : ℝ) ^ b) atTop atTop :=
        (tendsto_rpow_atTop hb_pos).comp tendsto_natCast_atTop_atTop
      have h1b_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - b)) atTop atTop :=
        (tendsto_rpow_atTop h1b_pos).comp tendsto_natCast_atTop_atTop
      have h2v_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - 2 * v)) atTop atTop :=
        (tendsto_rpow_atTop h2v_lt1).comp tendsto_natCast_atTop_atTop
      have h1v_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - v)) atTop atTop :=
        (tendsto_rpow_atTop h1v_pos).comp tendsto_natCast_atTop_atTop
      have hkl_v_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - θ - v)) atTop atTop :=
        (tendsto_rpow_atTop h1θv_pos).comp tendsto_natCast_atTop_atTop
      have hkl_b_top : Tendsto (fun X : ℕ => (X : ℝ) ^ ε) atTop atTop :=
        (tendsto_rpow_atTop hε_pos).comp tendsto_natCast_atTop_atTop
      have hI_lim := (tendsto_log_pow_div_rpow_zero_tri 3 h1αv_pos).const_mul C_opt
      rw [mul_zero] at hI_lim
      have hKL_lim := ((tendsto_log_pow_div_rpow_zero_tri 3 hε_pos).add
        (tendsto_log_pow_div_rpow_zero_tri 3 h1αb_pos)).const_mul C_KL3
      simp only [add_zero, mul_zero] at hKL_lim
      have hP_lim := (tendsto_log_pow_div_rpow_zero_tri 7 (by linarith : 0 < 1 - α)).const_mul
        (C_perr + C_perr3)
      rw [mul_zero] at hP_lim
      filter_upwards [eventually_ge_atTop 16,
        hv_top.eventually_ge_atTop 2,
        hb_top.eventually_ge_atTop 2,
        h1b_top.eventually_ge_atTop 2,
        h2v_top.eventually_ge_atTop 2,
        h1v_top.eventually_ge_atTop 256,
        hkl_v_top.eventually_ge_atTop (24 / Real.pi),
        hkl_b_top.eventually_ge_atTop (3 / (4 * Real.pi)),
        hI_lim.eventually (Iic_mem_nhds (by positivity : 0 < K / 4)),
        hKL_lim.eventually (Iic_mem_nhds (by positivity : 0 < K / 4)),
        hP_lim.eventually (Iic_mem_nhds (by positivity : 0 < K / 4))]
        with X hX16 hXv2 hXb2 hX1b2 hX2v2 hX256 hXkl_v hXkl_b hI_small hKL_small hP_small
      exact card_highShell_div_rpow_le_tri hσ0 hK hα0 hθ_pos hε_pos rfl (by linarith)
        hCopt_pos hCbilin_pos hCperr_pos hCKL3_pos hCtri_pos hCopt hbilin htri3
        hX16 hXv2 hXb2 hX1b2 hX2v2 hX256 hXkl_v hXkl_b hI_small hKL_small hP_small
        (S X) (hsep X) (hmem X) (hlarge X hX16)
    have hadd := hlow_zero.add hhigh_zero
    rw [add_zero] at hadd
    exact hadd.congr fun X => by rw [← add_div, ← hcard_split X]

/-- **All-`α` sublinear-bandwidth `ζ`-free sparse resonance above `2 / 3` (`0 < σ < 1 / 2`):**
for every fixed sublinear bandwidth `2 / 3 < θ ≤ 1`, full-mode (`D_Λ - S_dyad`) `1`-separated
large-values sets `S X ⊆ [-X^θ, X^θ]` satisfy `(S X).card / X^θ → 0` unconditionally (without
`riemannZeta`, `zeroReSup`, or PNT) across **all** `0 < α < 1 / 2` simultaneously, breaking the
`4α - 1 → 1` critical-line bandwidth barrier of `tendsto_zero_largeValues_fullMode_sub_two_alpha`. -/
theorem tendsto_zero_largeValues_fullMode_all_alpha_above_two_thirds
    {σ K α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hK : 0 < K)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ_two_thirds : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    (S : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ X : ℕ, ∀ x ∈ S X, |x| ≤ (X : ℝ) ^ θ)
    (hlarge : ∀ X : ℕ, 16 ≤ X →
      ∀ ω ∈ S X,
        K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) :=
  tendsto_zero_largeValues_fullMode_sub_two_alpha_sub_third hσ0 hσ1 hK hα0 hα_half
    (max_lt (by linarith) (by linarith)) hθ1 S hsep hmem hlarge

#print axioms jetClearedDyadicTypeIMode_one_left_eq
#print axioms jetClearedDyadicTypeIIMode_one_left_eq_high_add_threeFactor
#print axioms threeFactorSmoothZetaSheet_eq_sum_triples
#print axioms sum_norm_generalBilinearCell_finset_le
#print axioms threeFactorSmoothZetaSheet_small_and_large_box_bounds
#print axioms tendsto_zero_largeValues_fullMode_sub_two_alpha_sub_third
#print axioms tendsto_zero_largeValues_fullMode_all_alpha_above_two_thirds

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
