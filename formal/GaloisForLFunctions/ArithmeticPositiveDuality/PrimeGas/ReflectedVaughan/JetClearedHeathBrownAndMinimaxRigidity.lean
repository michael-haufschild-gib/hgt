import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.ThreeFactorSimplexSplittingAndSublinearSparseResonance
import GaloisForLFunctions.RHTower.Sieve.HeathBrownIdentity
import GaloisForLFunctions.RHTower.ZetaLogDerivResidue
import GaloisForLFunctions.RHTower.AnalyticDividedDifference

/-!
# All-Order Jet-Cleared Heath-Brown Binomial Identity, Principal-Pole Zero-Jet Regularization, and Infinite-Order Equilateral Simplex Minimax Rigidity

This module generalizes the `(1, V)` three-factor simplex decomposition of
`ThreeFactorSimplexSplittingAndSublinearSparseResonance` to arbitrary finite Heath-Brown order
`K ≥ 1` with the two-octave double-jet-cleared Barban–Vehov Möbius weight `jetClearedMoebius Z`
and establishes its exact analytic and combinatorial boundaries:

1. **All-order rough-core extinction and telescoping / binomial jet-cleared Heath-Brown identities
   (`jetClearedDualFactor_vanishesBelow`, `jetClearedDualFactor_pow_vanishesBelow`,
   `vonMangoldt_mul_jetClearedDualFactor_pow_vanishesBelow`,
   `vonMangoldt_eq_jetClearedHeathBrown_telescoping`,
   `vonMangoldt_eq_jetClearedHeathBrown_binomial`,
   `dyadicVonMangoldtMode_eq_jetClearedHeathBrown_sheets`)**:
   - Because `jetClearedDualFactor Z = 1 - ζ * jetClearedMoebius Z` vanishes on `[0, Z]` for every
     `Z ≥ 1`, both `(jetClearedDualFactor Z)^K` and `Λ * (jetClearedDualFactor Z)^K` vanish
     identically below `(Z + 1)^K`.
   - Below `(Z + 1)^K`, `Λ(n)` expands identically both into the `K`-sheet geometric telescoping sum
     `∑_{m < K} (log * μ̂_Z * g_Z^m)(n)` and into the `K`-term signed binomial sum
     `∑_{1 ≤ j ≤ K} (-1)^{j - 1} (K.choose j) (log * ζ^{j - 1} * μ̂_Z^j)(n)`, eliminating the rough
     core completely on `[X, 2 X)` whenever `2 X ≤ (Z + 1)^K` while its `m = 0` sheet coincides
     identically with `jetClearedDyadicTypeIMode 1 Z s X`.

2. **Principal-pole zero-jet regularization of all higher Heath-Brown defect sheets at `s = 1`
   (`analyticAt_jetClearedMoebiusDirichletPoly`,
   `jetClearedMoebiusDirichletPoly_one_and_derivs`,
   `tendsto_zeta_mul_jetClearedMoebiusDirichletPoly_one_and_defect_zero`,
   `tendsto_jetClearedHeathBrownDefectSheet_one`)**:
   - Whereas classical sharp-cutoff Heath-Brown (`truncatedMoebius Z`) has `M_Z(1) ≠ 0` and creates
     order-`(j + 1)` poles at `s = 1` on individual binomial sheets, double-jet annihilation gives
     `F_Z(1) = 0` and `deriv F_Z 1 = 1` for `F_Z(s) = ∑_{d = 1}^{32 Z} μ̂_Z(d) d^{-s}`.
   - Consequently `ζ(s) F_Z(s) → 1` and `G_Z(s) = 1 - ζ(s) F_Z(s) → 0` as `s → 1` (`s ≠ 1`), so
     every higher defect sheet `(-ζ'(s) F_Z(s)) G_Z(s)^m` is pole-free at `s = 1`: it converges to
     `-(γ + F_Z''(1) / 2)` for `m = 1` and to `0` for every `m ≥ 2`.

3. **Jensen subset-grouping dominance and infinite-order equilateral simplex minimax rigidity
   (`jensen_multilinear_holder_mv_ge_bilinear_split`,
   `equilateral_threeFactor_minimax_rigidity`)**:
   - Multilinear `(2 ℓ₁, …, 2 ℓ_r)`-Hölder moment elevation (`∑ 1 / (2 ℓ_i) = 1`) combined with
     Montgomery–Vaughan mean-value bounds on `D_{N_i}^{ℓ_i}` never improves upon `W = 1 / 2`
     bilinear subset-grouping, and at the `3`-factor equilateral configuration
     `ν = (1 / 3, 1 / 3, 1 / 3, 0, …, 0)` (occurring in every `K ≥ 3` decomposition), **both**
     every bilinear subset split `A ⊔ B` and **every** integer Hölder tuple `(ℓ₁, …, ℓ_r) ≥ 1`
     satisfy `E_MV(θ, α) ≥ (1 / 2) max(θ, 2 / 3) + (1 / 2) max(θ, 1 / 3) + α - 1 / 2` (attained at
     `r = 3`, `ℓ = ![1, 2, 2]`), which is `< θ` on `0 < α < 1 / 2, 0 < θ ≤ 1` if and only if
     `max(α, 2α - 1 / 3) < θ`. Thus `K = 3` already saturates the infinite-`K` Heath-Brown +
     multilinear Montgomery–Vaughan envelope.

4. **Optimal linear `α < θ ≤ 1` sparse-resonance sublinearity across `0 < α ≤ 1 / 3`
   (`tendsto_zero_largeValues_fullMode_optimal_linear_le_third`)**:
   - Throughout `0 < α ≤ 1 / 3` (`2α - 1 / 3 ≤ α`), full-mode `1`-separated large-values sets
     `S(X) ⊆ [-X^θ, X^θ]` satisfy `|S(X)| / X^θ → 0` unconditionally across the optimal linear
     bandwidth range `α < θ ≤ 1`.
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

/-! ### Part 1: All-Order Rough-Core Extinction and Telescoping / Binomial Jet-Cleared Heath-Brown Identities -/

private lemma af_sum_apply {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  letI := Classical.decEq ι
  refine Finset.induction_on s (by simp) fun a t hat ih => ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat, ArithmeticFunction.add_apply, ih]

private lemma af_neg_one_pow_mul_apply (r : ℕ) (F : ArithmeticFunction ℝ) (n : ℕ) :
    ((-1 : ArithmeticFunction ℝ) ^ r * F) n = (-1 : ℝ) ^ r * F n := by
  induction r with
  | zero => simp
  | succ k ih =>
      have hneg : (-1 : ArithmeticFunction ℝ) ^ (k + 1) * F = -((-1 : ArithmeticFunction ℝ) ^ k * F) := by
        rw [pow_succ']; ring
      rw [hneg, ArithmeticFunction.neg_apply, ih, pow_succ']
      ring

private lemma af_natCast_mul_apply (c : ℕ) (F : ArithmeticFunction ℝ) (n : ℕ) :
    ((c : ArithmeticFunction ℝ) * F) n = (c : ℝ) * F n := by
  induction c with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, add_mul, one_mul, one_mul, ArithmeticFunction.add_apply, ih]

/-- For every `Z ≥ 1`, `jetClearedDualFactor Z = 1 - ζ * jetClearedMoebius Z` vanishes identically
on `n < Z + 1`. -/
theorem jetClearedDualFactor_vanishesBelow {Z : ℕ} (hZ : 1 ≤ Z) :
    _root_.RHTower.Sieve.VanishesBelow (jetClearedDualFactor Z) (Z + 1) := by
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (jetClearedDualFactor Z).map_zero
  · obtain ⟨_, _, hprops⟩ := jetClearedDualFactor_properties
    exact (hprops hZ).2.1 (Nat.pos_of_ne_zero hn0) (by omega)

/-- For every `Z ≥ 1` and `K : ℕ`, the `K`-fold Dirichlet convolution power
`(jetClearedDualFactor Z)^K` vanishes identically on `n < (Z + 1)^K`. -/
theorem jetClearedDualFactor_pow_vanishesBelow {Z : ℕ} (hZ : 1 ≤ Z) (K : ℕ) :
    _root_.RHTower.Sieve.VanishesBelow ((jetClearedDualFactor Z) ^ K) ((Z + 1) ^ K) :=
  _root_.RHTower.Sieve.vanishesBelow_pow (jetClearedDualFactor_vanishesBelow hZ)

/-- For every `Z ≥ 1` and `K : ℕ`, the `K`-fold Heath-Brown rough core
`Λ * (jetClearedDualFactor Z)^K` vanishes identically on `n < (Z + 1)^K`. -/
theorem vonMangoldt_mul_jetClearedDualFactor_pow_vanishesBelow {Z : ℕ} (hZ : 1 ≤ Z) (K : ℕ) :
    _root_.RHTower.Sieve.VanishesBelow
      ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) * (jetClearedDualFactor Z) ^ K)
      ((Z + 1) ^ K) := by
  simpa using _root_.RHTower.Sieve.vanishesBelow_mul
    _root_.RHTower.Sieve.vonMangoldt_vanishesBelow_one
    (jetClearedDualFactor_pow_vanishesBelow hZ K)

/-- **All-order telescoping jet-cleared Heath-Brown identity:**
globally in `ArithmeticFunction ℝ`, `Λ = ∑_{m < K} (log * μ̂_Z * g_Z^m) + Λ * g_Z^K`, and for
`Z ≥ 1` and `n < (Z + 1)^K` the rough core vanishes so `Λ(n)` equals the exact `K`-sheet sum. -/
theorem vonMangoldt_eq_jetClearedHeathBrown_telescoping (Z K : ℕ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      (∑ m ∈ Finset.range K,
        ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) +
        ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z) ^ K ∧
    (1 ≤ Z → ∀ n : ℕ, n < (Z + 1) ^ K →
      ArithmeticFunction.vonMangoldt n =
        ∑ m ∈ Finset.range K,
          (ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) n) := by
  set M := jetClearedMoebius Z
  set E := jetClearedDualFactor Z
  set Zeta := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hE : 1 - E = Zeta * M := by
    dsimp only [E, M, Zeta]
    unfold jetClearedDualFactor
    ring
  have hVM :
      (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) * (1 - E) =
        ArithmeticFunction.log * M := by
    rw [hE, ← mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
  have hgeom : (1 - E) * (∑ m ∈ Finset.range K, E ^ m) = 1 - E ^ K :=
    mul_neg_geom_sum E K
  have hglob :
      (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
        (∑ m ∈ Finset.range K, ArithmeticFunction.log * M * E ^ m) +
          ArithmeticFunction.vonMangoldt * E ^ K := by
    calc
      (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ)
          = ArithmeticFunction.vonMangoldt * (1 - E ^ K) +
              ArithmeticFunction.vonMangoldt * E ^ K := by ring
      _ = ArithmeticFunction.vonMangoldt * ((1 - E) * (∑ m ∈ Finset.range K, E ^ m)) +
            ArithmeticFunction.vonMangoldt * E ^ K := by rw [hgeom]
      _ = (ArithmeticFunction.vonMangoldt * (1 - E)) * (∑ m ∈ Finset.range K, E ^ m) +
            ArithmeticFunction.vonMangoldt * E ^ K := by ring
      _ = (ArithmeticFunction.log * M) * (∑ m ∈ Finset.range K, E ^ m) +
            ArithmeticFunction.vonMangoldt * E ^ K := by rw [hVM]
      _ = (∑ m ∈ Finset.range K, ArithmeticFunction.log * M * E ^ m) +
            ArithmeticFunction.vonMangoldt * E ^ K := by rw [Finset.mul_sum]
  refine ⟨hglob, fun hZ n hn => ?_⟩
  have hval := congrArg (fun F : ArithmeticFunction ℝ => F n) hglob
  rw [ArithmeticFunction.add_apply, af_sum_apply,
    vonMangoldt_mul_jetClearedDualFactor_pow_vanishesBelow hZ K n hn, add_zero] at hval
  exact hval

/-- Compressed `K`-term signed binomial jet-cleared Heath-Brown packet
`∑_{1 ≤ j ≤ K} (-1)^{j - 1} (K.choose j) (log * ζ^{j - 1} * μ̂_Z^j)`. -/
def jetClearedHeathBrownBinomialPacket (Z K : ℕ) : ArithmeticFunction ℝ :=
  ∑ j ∈ Finset.Icc 1 K,
    (-1 : ArithmeticFunction ℝ) ^ (j - 1) *
      (K.choose j : ArithmeticFunction ℝ) *
      (ArithmeticFunction.log *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        (jetClearedMoebius Z) ^ j)

/-- **All-order compressed binomial jet-cleared Heath-Brown identity:**
`jetClearedHeathBrownBinomialPacket Z K` equals the geometric telescoping packet identically in
`ArithmeticFunction ℝ`, and for `Z ≥ 1` and `n < (Z + 1)^K`,
`Λ(n) = ∑_{1 ≤ j ≤ K} (-1)^{j - 1} (K.choose j) (log * ζ^{j - 1} * μ̂_Z^j)(n)`. -/
theorem vonMangoldt_eq_jetClearedHeathBrown_binomial (Z K : ℕ) :
    jetClearedHeathBrownBinomialPacket Z K =
      (∑ m ∈ Finset.range K,
        ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) ∧
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      jetClearedHeathBrownBinomialPacket Z K +
        ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z) ^ K ∧
    (1 ≤ Z → ∀ n : ℕ, n < (Z + 1) ^ K →
      ArithmeticFunction.vonMangoldt n =
        ∑ j ∈ Finset.Icc 1 K,
          (-1 : ℝ) ^ (j - 1) * (K.choose j : ℝ) *
            (ArithmeticFunction.log *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
              (jetClearedMoebius Z) ^ j) n) := by
  set M := jetClearedMoebius Z
  set E := jetClearedDualFactor Z
  set Zeta := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  set VM := (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ)
  have hexp :
      E ^ K =
        ∑ m ∈ Finset.range (K + 1),
          (-1 : ArithmeticFunction ℝ) ^ (m + K) * Zeta ^ (K - m) * M ^ (K - m) *
            (K.choose m : ArithmeticFunction ℝ) := by
    dsimp only [E, M, Zeta]
    unfold jetClearedDualFactor
    rw [sub_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [one_pow, mul_pow]
    ring
  let S : ArithmeticFunction ℝ :=
    ∑ m ∈ Finset.range K,
      (-1 : ArithmeticFunction ℝ) ^ (m + K) * Zeta ^ (K - m) * M ^ (K - m) *
        (K.choose m : ArithmeticFunction ℝ)
  have hlast :
      (-1 : ArithmeticFunction ℝ) ^ (K + K) * Zeta ^ (K - K) * M ^ (K - K) *
        (K.choose K : ArithmeticFunction ℝ) = 1 := by
    have hsign : (-1 : ArithmeticFunction ℝ) ^ (K + K) = 1 := by
      rw [show K + K = 2 * K by omega, pow_mul,
        show (-1 : ArithmeticFunction ℝ) ^ 2 = 1 by ring, one_pow]
    rw [hsign]
    simp
  have hEK : E ^ K = S + 1 := by
    dsimp only [S]
    rw [hexp, Finset.sum_range_succ, hlast]
  have hnegS : -S = 1 - E ^ K := by rw [hEK]; ring
  have hgeom_eq :
      VM * (-S) = ∑ m ∈ Finset.range K, ArithmeticFunction.log * M * E ^ m := by
    have h1 : VM * (1 - E) = ArithmeticFunction.log * M := by
      have : 1 - E = Zeta * M := by dsimp only [E, M, Zeta]; unfold jetClearedDualFactor; ring
      rw [this, ← mul_assoc]
      dsimp only [VM, Zeta]
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
    rw [hnegS, ← mul_neg_geom_sum E K, ← mul_assoc, h1, Finset.mul_sum]
  have hbin_eq_VMS : jetClearedHeathBrownBinomialPacket Z K = VM * (-S) := by
    have hVMS :
        VM * (-S) =
          ∑ m ∈ Finset.range K,
            (-1 : ArithmeticFunction ℝ) ^ (m + K + 1) *
              (K.choose m : ArithmeticFunction ℝ) *
              (ArithmeticFunction.log * Zeta ^ (K - m - 1) * M ^ (K - m)) := by
      rw [mul_neg]
      dsimp only [S]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmK : m < K := Finset.mem_range.mp hm
      have hsucc : K - m = (K - m - 1) + 1 := by omega
      have hVMZ : VM * Zeta ^ (K - m) = ArithmeticFunction.log * Zeta ^ (K - m - 1) := by
        rw [hsucc, pow_succ']
        calc
          VM * (Zeta * Zeta ^ (K - m - 1)) = (VM * Zeta) * Zeta ^ (K - m - 1) := by ring
          _ = ArithmeticFunction.log * Zeta ^ (K - m - 1) := by
              dsimp only [VM, Zeta]; rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rw [show m + K + 1 = (m + K) + 1 by omega, pow_succ]
      calc
        -(VM * ((-1 : ArithmeticFunction ℝ) ^ (m + K) * Zeta ^ (K - m) * M ^ (K - m) *
              (K.choose m : ArithmeticFunction ℝ)))
            = (-1 : ArithmeticFunction ℝ) ^ (m + K) * (-1) *
                (K.choose m : ArithmeticFunction ℝ) * ((VM * Zeta ^ (K - m)) * M ^ (K - m)) := by
              ring
        _ = (-1 : ArithmeticFunction ℝ) ^ (m + K) * (-1) *
              (K.choose m : ArithmeticFunction ℝ) *
              (ArithmeticFunction.log * Zeta ^ (K - m - 1) * M ^ (K - m)) := by
              rw [hVMZ]
    rw [hVMS, jetClearedHeathBrownBinomialPacket]
    refine Finset.sum_nbij' (fun j => K - j) (fun m => K - m) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro m hm
      have hmK : m < K := Finset.mem_range.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
      omega
    · intro m hm
      have hmK : m < K := Finset.mem_range.mp hm
      omega
    · intro j hj
      obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
      have hsub : K - (K - j) = j := by omega
      have hch : K.choose (K - j) = K.choose j := Nat.choose_symm hjK
      have hsign :
          (-1 : ArithmeticFunction ℝ) ^ ((K - j) + K + 1) =
            (-1 : ArithmeticFunction ℝ) ^ (j - 1) := by
        rw [show (K - j) + K + 1 = (j - 1) + 2 * (K - j + 1) by omega, pow_add, pow_mul,
          show (-1 : ArithmeticFunction ℝ) ^ 2 = 1 by ring, one_pow, mul_one]
      rw [hsub, hch, hsign]
  have hpkt_eq :
      jetClearedHeathBrownBinomialPacket Z K =
        ∑ m ∈ Finset.range K, ArithmeticFunction.log * M * E ^ m :=
    hbin_eq_VMS.trans hgeom_eq
  have hteles := vonMangoldt_eq_jetClearedHeathBrown_telescoping Z K
  have hglob : VM = jetClearedHeathBrownBinomialPacket Z K + VM * E ^ K := by
    rw [hpkt_eq]
    exact hteles.1
  refine ⟨hpkt_eq, hglob, fun hZ n hn => ?_⟩
  rw [hteles.2 hZ n hn, ← af_sum_apply]
  have hpkt_n : (∑ m ∈ Finset.range K, ArithmeticFunction.log * jetClearedMoebius Z *
      (jetClearedDualFactor Z) ^ m) n = jetClearedHeathBrownBinomialPacket Z K n :=
    congrArg (fun F : ArithmeticFunction ℝ => F n) hpkt_eq.symm
  rw [hpkt_n]
  unfold jetClearedHeathBrownBinomialPacket
  rw [af_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, af_neg_one_pow_mul_apply, af_natCast_mul_apply, ← mul_assoc]

/-- **Dyadic octave `[X, 2 X)` specialization when `2 X ≤ (Z + 1)^K` (`Z ≥ 1, K ≥ 1`):**
the `K`-fold rough core vanishes identically on `[X, 2 X)`, the `m = 0` sheet coincides with
`jetClearedDyadicTypeIMode 1 Z s X`, and `dyadicVonMangoldtMode s X` splits cleanly into
`jetClearedDyadicTypeIMode 1 Z s X` plus the `1 ≤ m < K` defect sheets (and equivalently into the
`1 ≤ j ≤ K` signed binomial sheets). -/
theorem dyadicVonMangoldtMode_eq_jetClearedHeathBrown_sheets
    {Z K X : ℕ} (hZ : 1 ≤ Z) (hK : 1 ≤ K) (hcov : 2 * X ≤ (Z + 1) ^ K) (s : ℂ) :
    (∑ n ∈ Finset.Ico X (2 * X),
      ((((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
          (jetClearedDualFactor Z) ^ K) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) = 0 ∧
    CriticalBorn.dyadicVonMangoldtMode s X =
      jetClearedDyadicTypeIMode 1 Z s X +
        ∑ m ∈ Finset.Ico 1 K,
          ∑ n ∈ Finset.Ico X (2 * X),
            (((ArithmeticFunction.log * jetClearedMoebius Z *
                (jetClearedDualFactor Z) ^ m) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) ∧
    CriticalBorn.dyadicVonMangoldtMode s X =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℂ) ^ (j - 1) * (K.choose j : ℂ)) *
          ∑ n ∈ Finset.Ico X (2 * X),
            (((ArithmeticFunction.log *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
                (jetClearedMoebius Z) ^ j) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
  have hrough :
      (∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
            (jetClearedDualFactor Z) ^ K) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_lt : n < (Z + 1) ^ K := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hcov
    rw [vonMangoldt_mul_jetClearedDualFactor_pow_vanishesBelow hZ K n hn_lt,
      Complex.ofReal_zero, zero_mul]
  have hteles :
      CriticalBorn.dyadicVonMangoldtMode s X =
        jetClearedDyadicTypeIMode 1 Z s X +
          ∑ m ∈ Finset.Ico 1 K,
            ∑ n ∈ Finset.Ico X (2 * X),
              (((ArithmeticFunction.log * jetClearedMoebius Z *
                  (jetClearedDualFactor Z) ^ m) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    unfold CriticalBorn.dyadicVonMangoldtMode
    have hpt :
        ∀ n ∈ Finset.Ico X (2 * X),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
            ∑ m ∈ Finset.range K,
              (((ArithmeticFunction.log * jetClearedMoebius Z *
                  (jetClearedDualFactor Z) ^ m) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
      intro n hn
      have hn_lt : n < (Z + 1) ^ K := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hcov
      rw [(vonMangoldt_eq_jetClearedHeathBrown_telescoping Z K).2 hZ n hn_lt,
        Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    have hrange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, mul_one]
    rw [(jetClearedDyadicTypeIMode_one_left_eq Z s X).1]
  have hbinom :
      CriticalBorn.dyadicVonMangoldtMode s X =
        ∑ j ∈ Finset.Icc 1 K,
          ((-1 : ℂ) ^ (j - 1) * (K.choose j : ℂ)) *
            ∑ n ∈ Finset.Ico X (2 * X),
              (((ArithmeticFunction.log *
                  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
                  (jetClearedMoebius Z) ^ j) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    unfold CriticalBorn.dyadicVonMangoldtMode
    have hpt :
        ∀ n ∈ Finset.Ico X (2 * X),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
            ∑ j ∈ Finset.Icc 1 K,
              ((-1 : ℂ) ^ (j - 1) * (K.choose j : ℂ)) *
                ((((ArithmeticFunction.log *
                    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
                    (jetClearedMoebius Z) ^ j) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
      intro n hn
      have hn_lt : n < (Z + 1) ^ K := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hcov
      rw [(vonMangoldt_eq_jetClearedHeathBrown_binomial Z K).2.2 hZ n hn_lt,
        Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  exact ⟨hrough, hteles, hbinom⟩


/-! ### Part 2: Principal-Pole Zero-Jet Regularization of All Higher Heath-Brown Defect Sheets at `s = 1` -/

/-- Complex Dirichlet polynomial `F_Z(s) = ∑_{d = 1}^{32 Z} μ̂_Z(d) d^{-s}` of the jet-cleared
Barban–Vehov Möbius weight. -/
def jetClearedMoebiusDirichletPoly (Z : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 (32 * Z), ((jetClearedMoebius Z d : ℝ) : ℂ) * (d : ℂ) ^ (-s)

/-- Complex defect Dirichlet factor `G_Z(s) = 1 - ζ(s) F_Z(s)`. -/
def jetClearedDefectDirichletSeries (Z : ℕ) (s : ℂ) : ℂ :=
  1 - riemannZeta s * jetClearedMoebiusDirichletPoly Z s

private lemma nat_cpow_neg_eq_exp {d : ℕ} (hd : 1 ≤ d) (s : ℂ) :
    (d : ℂ) ^ (-s) = Complex.exp (((Real.log (d : ℝ)) : ℂ) * (-s)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hd_ne,
    show (d : ℂ) = ((d : ℝ) : ℂ) from (Complex.ofReal_natCast d).symm,
    ← Complex.ofReal_log hd_pos.le]

private lemma hasDerivAt_nat_cpow_neg {d : ℕ} (hd : 1 ≤ d) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (d : ℂ) ^ (-z))
      (-((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-s)) s := by
  have hfun : (fun z : ℂ => (d : ℂ) ^ (-z)) =
      (fun z : ℂ => Complex.exp (((Real.log (d : ℝ)) : ℂ) * (-z))) := by
    ext z; exact nat_cpow_neg_eq_exp hd z
  have hlin :
      HasDerivAt (fun z : ℂ => ((Real.log (d : ℝ)) : ℂ) * (-z))
        (-((Real.log (d : ℝ)) : ℂ)) s := by
    simpa using ((hasDerivAt_id s).neg.const_mul ((Real.log (d : ℝ)) : ℂ))
  have hcomp := (Complex.hasDerivAt_exp (((Real.log (d : ℝ)) : ℂ) * (-s))).comp s hlin
  rw [hfun]
  exact hcomp.congr_deriv (by rw [← nat_cpow_neg_eq_exp hd s]; ring)

private lemma hasDerivAt_jetClearedMoebiusDirichletPoly (Z : ℕ) (s : ℂ) :
    HasDerivAt (jetClearedMoebiusDirichletPoly Z)
      (-(∑ d ∈ Finset.Icc 1 (32 * Z),
          ((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-s))) s := by
  unfold jetClearedMoebiusDirichletPoly
  have hsum :
      HasDerivAt
        (fun z : ℂ => ∑ d ∈ Finset.Icc 1 (32 * Z),
          ((jetClearedMoebius Z d : ℝ) : ℂ) * (d : ℂ) ^ (-z))
        (∑ d ∈ Finset.Icc 1 (32 * Z),
          ((jetClearedMoebius Z d : ℝ) : ℂ) *
            (-((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-s))) s := by
    simpa only [Finset.sum_apply] using
      HasDerivAt.sum (u := Finset.Icc 1 (32 * Z)) fun d hd =>
        (hasDerivAt_nat_cpow_neg (Finset.mem_Icc.mp hd).1 s).const_mul
          ((jetClearedMoebius Z d : ℝ) : ℂ)
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma deriv_jetClearedMoebiusDirichletPoly_eq (Z : ℕ) :
    deriv (jetClearedMoebiusDirichletPoly Z) =
      fun s : ℂ =>
        -(∑ d ∈ Finset.Icc 1 (32 * Z),
            ((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-s)) := by
  ext s
  exact (hasDerivAt_jetClearedMoebiusDirichletPoly Z s).deriv

/-- `jetClearedMoebiusDirichletPoly Z` is entire (`AnalyticAt ℂ` at every `s ∈ ℂ`). -/
theorem analyticAt_jetClearedMoebiusDirichletPoly (Z : ℕ) (s : ℂ) :
    AnalyticAt ℂ (jetClearedMoebiusDirichletPoly Z) s := by
  have hdiff : Differentiable ℂ (jetClearedMoebiusDirichletPoly Z) := fun z =>
    (hasDerivAt_jetClearedMoebiusDirichletPoly Z z).differentiableAt
  exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)

/-- **Exact `s = 1` jet values of `jetClearedMoebiusDirichletPoly Z` (`Z ≥ 1`):**
`F_Z(1) = 0`, `deriv F_Z 1 = 1`, and
`deriv (deriv F_Z) 1 = ∑_{d = 1}^{32 Z} μ̂_Z(d) (log d)^2 / d`. -/
theorem jetClearedMoebiusDirichletPoly_one_and_derivs {Z : ℕ} (hZ : 1 ≤ Z) :
    jetClearedMoebiusDirichletPoly Z 1 = 0 ∧
    deriv (jetClearedMoebiusDirichletPoly Z) 1 = 1 ∧
    deriv (deriv (jetClearedMoebiusDirichletPoly Z)) 1 =
      (((∑ d ∈ Finset.Icc 1 (32 * Z),
        jetClearedMoebius Z d * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := jetClearedMoebius_doubleJet_annihilation hZ
  have hcpow1 : ∀ d : ℕ, (d : ℂ) ^ (-(1 : ℂ)) = (d : ℂ)⁻¹ := fun d => by
    rw [Complex.cpow_neg, Complex.cpow_one]
  have hval0 : jetClearedMoebiusDirichletPoly Z 1 = 0 := by
    unfold jetClearedMoebiusDirichletPoly
    have hc :
        (∑ d ∈ Finset.Icc 1 (32 * Z), ((jetClearedMoebius Z d : ℝ) : ℂ) * (d : ℂ) ^ (-(1 : ℂ))) =
          (((∑ d ∈ Finset.Icc 1 (32 * Z), jetClearedMoebius Z d / (d : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hcpow1]; push_cast; ring
    rw [hc, h0, Complex.ofReal_zero]
  have hval1 : deriv (jetClearedMoebiusDirichletPoly Z) 1 = 1 := by
    rw [congrFun (deriv_jetClearedMoebiusDirichletPoly_eq Z) 1]
    have hc :
        -(∑ d ∈ Finset.Icc 1 (32 * Z),
            ((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-(1 : ℂ))) =
          ((-(∑ d ∈ Finset.Icc 1 (32 * Z),
              jetClearedMoebius Z d * Real.log (d : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hcpow1]; ring
    rw [hc, h1, Complex.ofReal_one]
  have hval2 :
      deriv (deriv (jetClearedMoebiusDirichletPoly Z)) 1 =
        (((∑ d ∈ Finset.Icc 1 (32 * Z),
          jetClearedMoebius Z d * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)) : ℝ) : ℂ) := by
    rw [deriv_jetClearedMoebiusDirichletPoly_eq]
    have hd2 :
        HasDerivAt
          (fun z : ℂ =>
            -(∑ d ∈ Finset.Icc 1 (32 * Z),
                ((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-z)))
          (-(∑ d ∈ Finset.Icc 1 (32 * Z),
              (((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ)) *
                (-((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-(1 : ℂ))))) 1 := by
      have hinner :
          HasDerivAt
            (fun z : ℂ =>
              ∑ d ∈ Finset.Icc 1 (32 * Z),
                (((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ)) * (d : ℂ) ^ (-z))
            (∑ d ∈ Finset.Icc 1 (32 * Z),
              (((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ)) *
                (-((Real.log (d : ℝ)) : ℂ) * (d : ℂ) ^ (-(1 : ℂ)))) 1 := by
        simpa only [Finset.sum_apply] using
          HasDerivAt.sum (u := Finset.Icc 1 (32 * Z)) fun d hd =>
            (hasDerivAt_nat_cpow_neg (Finset.mem_Icc.mp hd).1 1).const_mul
              (((jetClearedMoebius Z d : ℝ) : ℂ) * ((Real.log (d : ℝ)) : ℂ))
      exact hinner.neg
    rw [hd2.deriv, ← Finset.sum_neg_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hcpow1]; push_cast; ring
  exact ⟨hval0, hval1, hval2⟩

/-- **Principal-pole annihilation of `ζ(s) F_Z(s)` and vanishing of `G_Z(s)` at `s = 1` (`Z ≥ 1`):**
`lim_{s → 1, s ≠ 1} ζ(s) F_Z(s) = 1` and `lim_{s → 1, s ≠ 1} (1 - ζ(s) F_Z(s)) = 0`. -/
theorem tendsto_zeta_mul_jetClearedMoebiusDirichletPoly_one_and_defect_zero
    {Z : ℕ} (hZ : 1 ≤ Z) :
    Tendsto (fun s : ℂ => riemannZeta s * jetClearedMoebiusDirichletPoly Z s)
      (𝓝[≠] 1) (𝓝 1) ∧
    Tendsto (jetClearedDefectDirichletSeries Z) (𝓝[≠] 1) (𝓝 0) := by
  obtain ⟨hF1, hdF1, _⟩ := jetClearedMoebiusDirichletPoly_one_and_derivs hZ
  set U := _root_.RHTower.zetaResidueUnit
  set Q := dslope (jetClearedMoebiusDirichletPoly Z) 1
  have hU_ana : AnalyticAt ℂ U 1 := _root_.RHTower.zetaResidueUnit_analyticAt
  have hQ_ana : AnalyticAt ℂ Q 1 :=
    _root_.RHTower.analyticAt_dslope_of_analyticAt
      (analyticAt_jetClearedMoebiusDirichletPoly Z 1)
      (analyticAt_jetClearedMoebiusDirichletPoly Z 1)
  have hQ1 : Q 1 = 1 := by
    dsimp only [Q]
    rw [dslope_same, hdF1]
  have hUQ_cont : ContinuousAt (fun s : ℂ => U s * Q s) 1 :=
    hU_ana.continuousAt.mul hQ_ana.continuousAt
  have hUQ1 : U 1 * Q 1 = 1 := by
    dsimp only [U]
    rw [_root_.RHTower.zetaResidueUnit_one, hQ1, mul_one]
  have hEq :
      (fun s : ℂ => riemannZeta s * jetClearedMoebiusDirichletPoly Z s) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun s : ℂ => U s * Q s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hUs : U s = (s - 1) * riemannZeta s := by
      simp only [U, _root_.RHTower.zetaResidueUnit, Function.update_of_ne hs1]
    have hQs : Q s = jetClearedMoebiusDirichletPoly Z s / (s - 1) := by
      dsimp only [Q]
      rw [dslope_of_ne _ hs1, slope_def_field, hF1, sub_zero]
    rw [hUs, hQs]
    field_simp [hsub]
  have ht1 :
      Tendsto (fun s : ℂ => riemannZeta s * jetClearedMoebiusDirichletPoly Z s)
        (𝓝[≠] 1) (𝓝 1) := by
    have htUQ : Tendsto (fun s : ℂ => U s * Q s) (𝓝[≠] 1) (𝓝 1) := by
      have h1 := hUQ_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(1 : ℂ)}ᶜ)))
      rwa [hUQ1] at h1
    exact htUQ.congr' hEq.symm
  have ht2 : Tendsto (jetClearedDefectDirichletSeries Z) (𝓝[≠] 1) (𝓝 0) := by
    unfold jetClearedDefectDirichletSeries
    have hsub := (tendsto_const_nhds (x := (1 : ℂ))).sub ht1
    rwa [sub_self] at hsub
  exact ⟨ht1, ht2⟩

/-- **Principal-pole zero-jet regularization of all higher Heath-Brown defect sheets (`Z ≥ 1`):**
`(-ζ'(s) F_Z(s)) (1 - ζ(s) F_Z(s))` converges at `s = 1` (`s ≠ 1`) to the finite value
`-(γ + F_Z''(1) / 2)`, and for every `m ≥ 2`, `(-ζ'(s) F_Z(s)) (1 - ζ(s) F_Z(s))^m → 0` as
`s → 1` (`s ≠ 1`). -/
theorem tendsto_jetClearedHeathBrownDefectSheet_one {Z : ℕ} (hZ : 1 ≤ Z) :
    Tendsto
      (fun s : ℂ =>
        (-deriv riemannZeta s * jetClearedMoebiusDirichletPoly Z s) *
          jetClearedDefectDirichletSeries Z s)
      (𝓝[≠] 1)
      (𝓝 (-((Real.eulerMascheroniConstant : ℂ) +
            (((∑ d ∈ Finset.Icc 1 (32 * Z),
              jetClearedMoebius Z d * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)) : ℝ) : ℂ) / 2))) ∧
    ∀ m : ℕ, 2 ≤ m →
      Tendsto
        (fun s : ℂ =>
          (-deriv riemannZeta s * jetClearedMoebiusDirichletPoly Z s) *
            (jetClearedDefectDirichletSeries Z s) ^ m)
        (𝓝[≠] 1) (𝓝 0) := by
  obtain ⟨hF1, hdF1, hddF1⟩ := jetClearedMoebiusDirichletPoly_one_and_derivs hZ
  set F := jetClearedMoebiusDirichletPoly Z
  set U := _root_.RHTower.zetaResidueUnit
  set Q := dslope F 1
  set H : ℂ → ℂ := fun z => 1 - U z * Q z
  have hU_ana : AnalyticAt ℂ U 1 := _root_.RHTower.zetaResidueUnit_analyticAt
  have hF_ana : AnalyticAt ℂ F 1 := analyticAt_jetClearedMoebiusDirichletPoly Z 1
  have hQ_ana : AnalyticAt ℂ Q 1 :=
    _root_.RHTower.analyticAt_dslope_of_analyticAt hF_ana hF_ana
  have hH_ana : AnalyticAt ℂ H 1 :=
    analyticAt_const.sub (hU_ana.mul hQ_ana)
  have hdH_ana : AnalyticAt ℂ (dslope H 1) 1 :=
    _root_.RHTower.analyticAt_dslope_of_analyticAt hH_ana hH_ana
  have hU1 : U 1 = 1 := _root_.RHTower.zetaResidueUnit_one
  have hdU1 : deriv U 1 = (Real.eulerMascheroniConstant : ℂ) :=
    _root_.RHTower.deriv_zetaResidueUnit_one
  have hQ1 : Q 1 = 1 := by dsimp only [Q]; rw [dslope_same, hdF1]
  have hdQ1 : deriv Q 1 = deriv (deriv F) 1 / 2 := by
    have hjet := _root_.HTGeometry.iteratedDeriv_dslope_self_eq_iteratedDeriv_succ_div hF_ana 1
    rw [iteratedDeriv_one, show (1 : ℕ) + 1 = 2 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      at hjet
    simpa [Q, show ((1 : ℂ) + 1) = 2 by norm_num] using hjet
  have hH1 : H 1 = 0 := by dsimp only [H]; rw [hU1, hQ1, mul_one, sub_self]
  have hdH1 :
      deriv H 1 =
        -((Real.eulerMascheroniConstant : ℂ) +
          (((∑ d ∈ Finset.Icc 1 (32 * Z),
            jetClearedMoebius Z d * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)) : ℝ) : ℂ) / 2) := by
    have hmul :
        HasDerivAt (fun z : ℂ => U z * Q z) (deriv U 1 * Q 1 + U 1 * deriv Q 1) 1 :=
      hU_ana.differentiableAt.hasDerivAt.mul hQ_ana.differentiableAt.hasDerivAt
    have hc1 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 1 := hasDerivAt_const (1 : ℂ) (1 : ℂ)
    have hsub : HasDerivAt H (0 - (deriv U 1 * Q 1 + U 1 * deriv Q 1)) 1 := hc1.sub hmul
    rw [hsub.deriv, hdU1, hQ1, hU1, hdQ1, hddF1]
    ring
  have hdslopeH1 : dslope H 1 1 = deriv H 1 := dslope_same H 1
  -- On `s ≠ 1`, `(-ζ'(s) F(s)) (1 - ζ(s) F(s)) = (U(s) - (s - 1) U'(s)) Q(s) (dslope H 1 s)`.
  have hEq1 :
      (fun s : ℂ => (-deriv riemannZeta s * F s) * jetClearedDefectDirichletSeries Z s)
        =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s : ℂ => (U s - (s - 1) * deriv U s) * Q s * dslope H 1 s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hUs : U s = (s - 1) * riemannZeta s := by
      simp only [U, _root_.RHTower.zetaResidueUnit, Function.update_of_ne hs1]
    have hdUs : deriv U s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      have hprod :
          HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
            (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
        ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
      have hev := _root_.RHTower.zetaResidueUnit_eventuallyEq hs1
      rw [hev.deriv_eq, hprod.deriv, one_mul]
    have hzeta_deriv : -(s - 1) ^ 2 * deriv riemannZeta s = U s - (s - 1) * deriv U s := by
      rw [hdUs, hUs]; ring
    have hFs : F s = (s - 1) * Q s := by
      dsimp only [Q]
      rw [dslope_of_ne _ hs1, slope_def_field, hF1, sub_zero, mul_div_cancel₀ _ hsub]
    have hGs : jetClearedDefectDirichletSeries Z s = (s - 1) * dslope H 1 s := by
      have hG_eq_H : jetClearedDefectDirichletSeries Z s = H s := by
        change 1 - riemannZeta s * F s = 1 - U s * Q s
        rw [hFs, hUs]
        ring
      rw [hG_eq_H, dslope_of_ne _ hs1, slope_def_field, hH1, sub_zero, mul_div_cancel₀ _ hsub]
    calc
      (-deriv riemannZeta s * F s) * jetClearedDefectDirichletSeries Z s
          = (-deriv riemannZeta s * ((s - 1) * Q s)) * ((s - 1) * dslope H 1 s) := by
            rw [hFs, hGs]
      _ = (-(s - 1) ^ 2 * deriv riemannZeta s) * Q s * dslope H 1 s := by ring
      _ = (U s - (s - 1) * deriv U s) * Q s * dslope H 1 s := by rw [hzeta_deriv]
  have hcont_base :
      ContinuousAt (fun s : ℂ => (U s - (s - 1) * deriv U s) * Q s * dslope H 1 s) 1 :=
    ((hU_ana.continuousAt.sub
      ((continuousAt_id.sub continuousAt_const).mul hU_ana.deriv.continuousAt)).mul
      hQ_ana.continuousAt).mul hdH_ana.continuousAt
  have hval_base :
      ((U 1 - (1 - 1) * deriv U 1) * Q 1 * dslope H 1 1) = deriv H 1 := by
    rw [hU1, hQ1, hdslopeH1]; ring
  have ht_m1 :
      Tendsto
        (fun s : ℂ => (-deriv riemannZeta s * F s) * jetClearedDefectDirichletSeries Z s)
        (𝓝[≠] 1) (𝓝 (deriv H 1)) := by
    have ht_reg :
        Tendsto (fun s : ℂ => (U s - (s - 1) * deriv U s) * Q s * dslope H 1 s)
          (𝓝[≠] 1) (𝓝 (deriv H 1)) := by
      have h1 := hcont_base.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(1 : ℂ)}ᶜ)))
      rwa [hval_base] at h1
    exact ht_reg.congr' hEq1.symm
  rw [hdH1] at ht_m1
  refine ⟨ht_m1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have htG0 := (tendsto_zeta_mul_jetClearedMoebiusDirichletPoly_one_and_defect_zero hZ).2
  have ht_pow0 :
      Tendsto (fun s : ℂ => (jetClearedDefectDirichletSeries Z s) ^ (k + 1))
        (𝓝[≠] 1) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero k)] using htG0.pow (k + 1)
  have hprod0 := ht_m1.mul ht_pow0
  rw [mul_zero] at hprod0
  refine hprod0.congr fun s => ?_
  dsimp only [F]
  rw [show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
  ring


/-! ### Part 3: Jensen Subset-Grouping Dominance and Infinite-Order Equilateral Simplex Minimax Rigidity -/

/-- **Jensen subset-grouping dominance for multilinear Hölder + Montgomery–Vaughan exponents:**
for every finite index set, positive Hölder reciprocals `w_i > 0`, real `θ`, and exponents `ν_i`:
1. when `∑_{i ∈ S} w_i = 1`, `∑_{i ∈ S} w_i max(θ, ν_i / (2 w_i)) ≥ max(θ, (1 / 2) ∑_{i ∈ S} ν_i)`;
2. when `A, B` are disjoint with `∑_{i ∈ A} w_i = 1 / 2` and `∑_{j ∈ B} w_j = 1 / 2`,
   `∑_{i ∈ A ∪ B} w_i max(θ, ν_i / (2 w_i)) ≥ (1 / 2) max(θ, ∑_{i ∈ A} ν_i) + (1 / 2) max(θ, ∑_{j ∈ B} ν_j)`. -/
theorem jensen_multilinear_holder_mv_ge_bilinear_split
    {ι : Type*} [DecidableEq ι] (θ : ℝ) (ν w : ι → ℝ) :
    (∀ (S : Finset ι), (∀ i ∈ S, 0 < w i) → (∑ i ∈ S, w i) = 1 →
      max θ ((1 / 2) * ∑ i ∈ S, ν i) ≤
        ∑ i ∈ S, w i * max θ (ν i / (2 * w i))) ∧
    (∀ (A B : Finset ι), Disjoint A B →
      (∀ i ∈ A ∪ B, 0 < w i) →
      (∑ i ∈ A, w i) = 1 / 2 → (∑ j ∈ B, w j) = 1 / 2 →
      (1 / 2) * max θ (∑ i ∈ A, ν i) + (1 / 2) * max θ (∑ j ∈ B, ν j) ≤
        ∑ i ∈ A ∪ B, w i * max θ (ν i / (2 * w i))) := by
  have hsub :
      ∀ (T : Finset ι), (∀ i ∈ T, 0 < w i) →
        max ((∑ i ∈ T, w i) * θ) ((1 / 2) * ∑ i ∈ T, ν i) ≤
          ∑ i ∈ T, w i * max θ (ν i / (2 * w i)) := by
    intro T hwT
    have hterm :
        ∀ i ∈ T, w i * max θ (ν i / (2 * w i)) = max (w i * θ) (ν i / 2) := by
      intro i hi
      have hwi : 0 < w i := hwT i hi
      rw [mul_max_of_nonneg _ _ hwi.le]
      congr 1
      field_simp [hwi.ne']
    rw [Finset.sum_congr rfl hterm]
    refine max_le ?_ ?_
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => le_max_left _ _
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (le_of_eq (by ring : (1 / 2) * ν i = ν i / 2)).trans (le_max_right _ _)
  refine ⟨fun S hwS hW => ?_, fun A B hdisj hwAB hWA hWB => ?_⟩
  · have h := hsub S hwS
    rwa [hW, one_mul] at h
  · rw [Finset.sum_union hdisj]
    have hA := hsub A (fun i hi => hwAB i (Finset.mem_union_left B hi))
    have hB := hsub B (fun j hj => hwAB j (Finset.mem_union_right A hj))
    rw [hWA, ← mul_max_of_nonneg θ (∑ i ∈ A, ν i) (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hA
    rw [hWB, ← mul_max_of_nonneg θ (∑ j ∈ B, ν j) (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hB
    exact add_le_add hA hB

/-- The `3`-factor equilateral simplex configuration `ν = (1 / 3, 1 / 3, 1 / 3, 0, …, 0)` in
`Fin r` (`r ≥ 3`). -/
def equilateralThreeFactorConfig (r : ℕ) (i : Fin r) : ℝ :=
  if (i : ℕ) < 3 then (1 / 3 : ℝ) else 0

private lemma three_excess_ge {a b c : ℕ} {θ : ℝ}
    (hθ : 0 ≤ θ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) ≤
      θ + (max 0 (1 / 6 - θ / (2 * (a : ℝ))) +
           max 0 (1 / 6 - θ / (2 * (b : ℝ))) +
           max 0 (1 / 6 - θ / (2 * (c : ℝ)))) := by
  have ha_ge : (2 : ℝ) ≤ 2 * (a : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha; linarith
  have hb_ge : (4 : ℝ) ≤ 2 * (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb; linarith
  have hc_ge : (4 : ℝ) ≤ 2 * (c : ℝ) := by
    have : (2 : ℝ) ≤ (c : ℝ) := Nat.ofNat_le_cast.mpr hc; linarith
  have h1 : max 0 (1 / 6 - θ / 2) ≤ max 0 (1 / 6 - θ / (2 * (a : ℝ))) := by
    have hdiv : θ / (2 * (a : ℝ)) ≤ θ / 2 := div_le_div_of_nonneg_left hθ (by norm_num) ha_ge
    exact max_le_max le_rfl (by linarith)
  have h2 : max 0 (1 / 6 - θ / 4) ≤ max 0 (1 / 6 - θ / (2 * (b : ℝ))) := by
    have hdiv : θ / (2 * (b : ℝ)) ≤ θ / 4 := div_le_div_of_nonneg_left hθ (by norm_num) hb_ge
    exact max_le_max le_rfl (by linarith)
  have h3 : max 0 (1 / 6 - θ / 4) ≤ max 0 (1 / 6 - θ / (2 * (c : ℝ))) := by
    have hdiv : θ / (2 * (c : ℝ)) ≤ θ / 4 := div_le_div_of_nonneg_left hθ (by norm_num) hc_ge
    exact max_le_max le_rfl (by linarith)
  have hsum_lhs :
      (1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) =
        θ + (max 0 (1 / 6 - θ / 2) + 2 * max 0 (1 / 6 - θ / 4)) := by
    by_cases hθ3 : θ ≤ 1 / 3
    · rw [max_eq_right (hθ3.trans (by norm_num)), max_eq_right hθ3,
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · by_cases hθ23 : θ ≤ 2 / 3
      · rw [max_eq_right hθ23, max_eq_left (le_of_not_ge hθ3),
          max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (le_of_not_ge hθ23), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
  linarith

/-- **Infinite-order equilateral `(1/3, 1/3, 1/3)` simplex minimax rigidity (`r ≥ 3`):**
1. Every bilinear subset split `A ⊆ Fin r` obeys
   `(1 / 2) max(θ, ∑_{i ∈ A} ν_i) + (1 / 2) max(θ, ∑_{j ∉ A} ν_j) + α - 1 / 2 ≥ (1 / 2) max(θ, 2 / 3) + (1 / 2) max(θ, 1 / 3) + α - 1 / 2`.
2. Every integer multilinear Hölder tuple `ℓ : Fin r → ℕ` (`∀ i, 1 ≤ ℓ i`,
   `∑_i 1 / (2 ℓ_i) = 1`, `0 ≤ θ`) obeys
   `(∑_i (1 / (2 ℓ_i)) max(θ, ℓ_i ν_i)) + α - 1 / 2 ≥ (1 / 2) max(θ, 2 / 3) + (1 / 2) max(θ, 1 / 3) + α - 1 / 2`,
   with exact equality at `r = 3`, `ℓ = ![1, 2, 2]`.
3. For `0 < α < 1 / 2` and `0 < θ ≤ 1`,
   `(1 / 2) max(θ, 2 / 3) + (1 / 2) max(θ, 1 / 3) + α - 1 / 2 < θ ↔ max α (2α - 1 / 3) < θ`. -/
theorem equilateral_threeFactor_minimax_rigidity (θ α : ℝ) :
    (∀ {r : ℕ} (_hr : 3 ≤ r) (A : Finset (Fin r)),
      (1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) + α - 1 / 2 ≤
        (1 / 2) * max θ (∑ i ∈ A, equilateralThreeFactorConfig r i) +
          (1 / 2) * max θ (∑ j ∈ Finset.univ \ A, equilateralThreeFactorConfig r j) +
          α - 1 / 2) ∧
    (0 ≤ θ → ∀ {r : ℕ} (_hr : 3 ≤ r) (ℓ : Fin r → ℕ),
      (∀ i : Fin r, 1 ≤ ℓ i) →
      (∑ i : Fin r, (1 : ℝ) / (2 * (ℓ i : ℝ))) = 1 →
      (1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) + α - 1 / 2 ≤
        (∑ i : Fin r,
          ((1 : ℝ) / (2 * (ℓ i : ℝ))) *
            max θ ((ℓ i : ℝ) * equilateralThreeFactorConfig r i)) +
          α - 1 / 2) ∧
    ((∑ i : Fin 3,
        ((1 : ℝ) / (2 * ((![1, 2, 2] i : ℕ) : ℝ))) *
          max θ (((![1, 2, 2] i : ℕ) : ℝ) * equilateralThreeFactorConfig 3 i)) +
        α - 1 / 2 =
      (1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) + α - 1 / 2) ∧
    (0 < α → α < 1 / 2 → 0 < θ → θ ≤ 1 →
      ((1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) + α - 1 / 2 < θ ↔
        max α (2 * α - 1 / 3) < θ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr A
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let i₂ : Fin r := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₁])
    have h02 : i₀ ≠ i₂ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₂])
    have h12 : i₁ ≠ i₂ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₁, i₂])
    let T₃ : Finset (Fin r) := {i₀, i₁, i₂}
    have hmemT : ∀ i : Fin r, i ∈ T₃ ↔ (i : ℕ) < 3 := by
      intro i
      simp only [T₃, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> dsimp [i₀, i₁, i₂] <;> omega
      · intro hlt
        rcases i with ⟨v, hv⟩
        interval_cases v
        · left; rfl
        · right; left; rfl
        · right; right; rfl
    have hcardT : T₃.card = 3 := by
      dsimp only [T₃]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hsum_eq : ∀ S : Finset (Fin r),
        (∑ i ∈ S, equilateralThreeFactorConfig r i) = ((S ∩ T₃).card : ℝ) * (1 / 3) := by
      intro S
      unfold equilateralThreeFactorConfig
      have hc : ∀ i ∈ S,
          (if (i : ℕ) < 3 then (1 / 3 : ℝ) else 0) = if i ∈ T₃ then (1 / 3 : ℝ) else 0 :=
        fun i _ => if_congr (hmemT i).symm rfl rfl
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter]
      have hfilt : S.filter (· ∈ T₃) = S ∩ T₃ := by
        ext i; simp [Finset.mem_filter, Finset.mem_inter]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hunion : (A ∩ T₃) ∪ ((Finset.univ \ A) ∩ T₃) = T₃ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (A ∩ T₃) ((Finset.univ \ A) ∩ T₃) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi2).1).2 (Finset.mem_inter.mp hi1).1
    have hcards : (A ∩ T₃).card + ((Finset.univ \ A) ∩ T₃).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardT]
    rw [hsum_eq A, hsum_eq (Finset.univ \ A)]
    set c := (A ∩ T₃).card
    have hc_le : c ≤ 3 := by omega
    have hcomp : ((Finset.univ \ A) ∩ T₃).card = 3 - c := by omega
    rw [hcomp]
    have h01_dom : max θ (2 / 3) + max θ (1 / 3) ≤ max θ 1 + max θ 0 := by
      by_cases h0 : θ ≤ 0
      · rw [max_eq_right (h0.trans (by norm_num)), max_eq_right (h0.trans (by norm_num)),
          max_eq_right (h0.trans (by norm_num)), max_eq_right h0]; norm_num
      · by_cases h13 : θ ≤ 1 / 3
        · rw [max_eq_right (h13.trans (by norm_num)), max_eq_right h13,
            max_eq_right (h13.trans (by norm_num)), max_eq_left (le_of_not_ge h0)]; linarith
        · by_cases h23 : θ ≤ 2 / 3
          · rw [max_eq_right h23, max_eq_left (le_of_not_ge h13),
              max_eq_right (h23.trans (by norm_num)), max_eq_left (by linarith)]; linarith
          · by_cases h1 : θ ≤ 1
            · rw [max_eq_left (le_of_not_ge h23), max_eq_left (by linarith),
                max_eq_right h1, max_eq_left (by linarith)]; linarith
            · rw [max_eq_left (by linarith), max_eq_left (by linarith),
                max_eq_left (le_of_not_ge h1), max_eq_left (by linarith)]
    interval_cases c <;> norm_num <;> linarith
  · intro hθ r hr ℓ hℓ1 hsum_w
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let i₂ : Fin r := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₁])
    have h02 : i₀ ≠ i₂ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₂])
    have h12 : i₁ ≠ i₂ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i₁, i₂])
    let T₃ : Finset (Fin r) := {i₀, i₁, i₂}
    let w : Fin r → ℝ := fun i => (1 : ℝ) / (2 * (ℓ i : ℝ))
    have hw_pos : ∀ i : Fin r, 0 < w i := fun i => by
      dsimp only [w]; have : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.mpr (hℓ1 i); positivity
    have hterm :
        ∀ i : Fin r,
          w i * max θ ((ℓ i : ℝ) * equilateralThreeFactorConfig r i) =
            w i * θ + max 0 (equilateralThreeFactorConfig r i / 2 - w i * θ) := by
      intro i
      have hwi := hw_pos i
      have hli : (0 : ℝ) < (ℓ i : ℝ) := Nat.cast_pos.mpr (hℓ1 i)
      rw [mul_max_of_nonneg _ _ hwi.le]
      have hprod : w i * ((ℓ i : ℝ) * equilateralThreeFactorConfig r i) =
          equilateralThreeFactorConfig r i / 2 := by
        dsimp only [w]; field_simp [hli.ne']
      rw [hprod]
      by_cases hle : w i * θ ≤ equilateralThreeFactorConfig r i / 2
      · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left (le_of_not_ge hle), max_eq_left (by linarith)]; ring
    have hsum_all :
        (∑ i : Fin r, w i * max θ ((ℓ i : ℝ) * equilateralThreeFactorConfig r i)) =
          θ + ∑ i : Fin r, max 0 (equilateralThreeFactorConfig r i / 2 - w i * θ) := by
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
        hsum_w, one_mul]
    have hT3_le_one : w i₀ + w i₁ + w i₂ ≤ 1 := by
      have hsub_sum :
          (∑ i ∈ T₃, w i) ≤ ∑ i ∈ (Finset.univ : Finset (Fin r)), w i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₃) fun i _ _ => (hw_pos i).le
      have hT3_exp : (∑ i ∈ T₃, w i) = w i₀ + w i₁ + w i₂ := by
        dsimp only [T₃]
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton, ← add_assoc]
      linarith
    have hnot_two_ones :
        (2 ≤ ℓ i₁ ∧ 2 ≤ ℓ i₂) ∨ (2 ≤ ℓ i₀ ∧ 2 ≤ ℓ i₂) ∨ (2 ≤ ℓ i₀ ∧ 2 ≤ ℓ i₁) := by
      by_contra hbad
      push Not at hbad
      have h0_ge := hℓ1 i₀
      have h1_ge := hℓ1 i₁
      have h2_ge := hℓ1 i₂
      have htwo : (ℓ i₀ = 1 ∧ ℓ i₁ = 1) ∨ (ℓ i₀ = 1 ∧ ℓ i₂ = 1) ∨ (ℓ i₁ = 1 ∧ ℓ i₂ = 1) := by
        omega
      rcases htwo with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · have hwa : w i₀ = 1 / 2 := by dsimp only [w]; rw [ha]; norm_num
        have hwb : w i₁ = 1 / 2 := by dsimp only [w]; rw [hb]; norm_num
        linarith [hw_pos i₂]
      · have hwa : w i₀ = 1 / 2 := by dsimp only [w]; rw [ha]; norm_num
        have hwc : w i₂ = 1 / 2 := by dsimp only [w]; rw [hc]; norm_num
        linarith [hw_pos i₁]
      · have hwb : w i₁ = 1 / 2 := by dsimp only [w]; rw [hb]; norm_num
        have hwc : w i₂ = 1 / 2 := by dsimp only [w]; rw [hc]; norm_num
        linarith [hw_pos i₀]
    have hexcess_sub :
        (∑ i ∈ T₃, max 0 (equilateralThreeFactorConfig r i / 2 - w i * θ)) ≤
          ∑ i : Fin r, max 0 (equilateralThreeFactorConfig r i / 2 - w i * θ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₃) fun _ _ _ => le_max_left 0 _
    have hT3_exc :
        (∑ i ∈ T₃, max 0 (equilateralThreeFactorConfig r i / 2 - w i * θ)) =
          max 0 (1 / 6 - θ / (2 * (ℓ i₀ : ℝ))) +
            max 0 (1 / 6 - θ / (2 * (ℓ i₁ : ℝ))) +
            max 0 (1 / 6 - θ / (2 * (ℓ i₂ : ℝ))) := by
      dsimp only [T₃, w]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, ← add_assoc]
      have hv0 : equilateralThreeFactorConfig r i₀ / 2 = 1 / 6 := by
        unfold equilateralThreeFactorConfig; dsimp [i₀]; norm_num
      have hv1 : equilateralThreeFactorConfig r i₁ / 2 = 1 / 6 := by
        unfold equilateralThreeFactorConfig; dsimp [i₁]; norm_num
      have hv2 : equilateralThreeFactorConfig r i₂ / 2 = 1 / 6 := by
        unfold equilateralThreeFactorConfig; dsimp [i₂]; norm_num
      rw [hv0, hv1, hv2]
      simp only [div_mul_eq_mul_div, one_mul]
    have hcore :
        (1 / 2) * max θ (2 / 3) + (1 / 2) * max θ (1 / 3) ≤
          θ + ∑ i ∈ T₃, max 0 (equilateralThreeFactorConfig r i / 2 - w i * θ) := by
      rw [hT3_exc]
      rcases hnot_two_ones with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
      · exact three_excess_ge hθ (hℓ1 i₀) h1 h2
      · have h := three_excess_ge hθ (hℓ1 i₁) h0 h2
        linarith
      · have h := three_excess_ge hθ (hℓ1 i₂) h0 h1
        linarith
    change _ ≤ (∑ i : Fin r, w i * max θ ((ℓ i : ℝ) * equilateralThreeFactorConfig r i)) + α - 1 / 2
    rw [hsum_all]
    linarith
  · rw [Fin.sum_univ_three]
    unfold equilateralThreeFactorConfig
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  · intro hα0 hα_half hθ0 hθ1
    constructor
    · intro hlt
      refine max_lt ?_ ?_
      · have h1 : (2 / 3 : ℝ) ≤ max θ (2 / 3) := le_max_right _ _
        have h2 : (1 / 3 : ℝ) ≤ max θ (1 / 3) := le_max_right _ _
        linarith
      · have h1 : (2 / 3 : ℝ) ≤ max θ (2 / 3) := le_max_right _ _
        have h2 : θ ≤ max θ (1 / 3) := le_max_left _ _
        linarith
    · intro hmax
      have hα_lt : α < θ := (le_max_left _ _).trans_lt hmax
      have h2α_lt : 2 * α - 1 / 3 < θ := (le_max_right _ _).trans_lt hmax
      by_cases h13 : θ ≤ 1 / 3
      · rw [max_eq_right (h13.trans (by norm_num)), max_eq_right h13]
        linarith
      · by_cases h23 : θ ≤ 2 / 3
        · rw [max_eq_right h23, max_eq_left (le_of_not_ge h13)]
          linarith
        · rw [max_eq_left (le_of_not_ge h23), max_eq_left (by linarith)]
          linarith


/-! ### Part 4: Optimal Linear `α < θ ≤ 1` Sparse-Resonance Sublinearity Across `0 < α ≤ 1 / 3` -/

/-- **Optimal linear `ζ`-free sparse resonance across the entire zero-density strip
`0 < α ≤ 1 / 3` (`0 < σ < 1 / 2`):**
for every `0 < α ≤ 1 / 3` and every `α < θ ≤ 1`, full-mode (`D_Λ - S_dyad`) `1`-separated
large-values sets `S X ⊆ [-X^θ, X^θ]` satisfy `(S X).card / X^θ → 0` unconditionally. -/
theorem tendsto_zero_largeValues_fullMode_optimal_linear_le_third
    {σ K α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hK : 0 < K)
    (hα0 : 0 < α) (hα_third : α ≤ 1 / 3)
    (hθ_gt_α : α < θ) (hθ1 : θ ≤ 1)
    (S : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hmem : ∀ X : ℕ, ∀ x ∈ S X, |x| ≤ (X : ℝ) ^ θ)
    (hlarge : ∀ X : ℕ, 16 ≤ X →
      ∀ ω ∈ S X,
        K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) :=
  tendsto_zero_largeValues_fullMode_sub_two_alpha_sub_third hσ0 hσ1 hK hα0 (by linarith)
    (max_lt hθ_gt_α (by linarith)) hθ1 S hsep hmem hlarge

#print axioms jetClearedDualFactor_vanishesBelow
#print axioms jetClearedDualFactor_pow_vanishesBelow
#print axioms vonMangoldt_mul_jetClearedDualFactor_pow_vanishesBelow
#print axioms vonMangoldt_eq_jetClearedHeathBrown_telescoping
#print axioms vonMangoldt_eq_jetClearedHeathBrown_binomial
#print axioms dyadicVonMangoldtMode_eq_jetClearedHeathBrown_sheets
#print axioms analyticAt_jetClearedMoebiusDirichletPoly
#print axioms jetClearedMoebiusDirichletPoly_one_and_derivs
#print axioms tendsto_zeta_mul_jetClearedMoebiusDirichletPoly_one_and_defect_zero
#print axioms tendsto_jetClearedHeathBrownDefectSheet_one
#print axioms jensen_multilinear_holder_mv_ge_bilinear_split
#print axioms equilateral_threeFactor_minimax_rigidity
#print axioms tendsto_zero_largeValues_fullMode_optimal_linear_le_third

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
