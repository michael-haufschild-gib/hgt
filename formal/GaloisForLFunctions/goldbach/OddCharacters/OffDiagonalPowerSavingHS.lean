import GaloisForLFunctions.goldbach.OddCharacters.PolylogEnergyAndIsotropicInertia
import Mathlib.Analysis.Complex.Hadamard

/-!
# Off-Diagonal Odd-Character Orthogonality and Power-Saving Hilbert–Schmidt Decay

In `PolylogEnergyAndIsotropicInertia`, triangle-inequality summation over all `φ(N) / 2` odd
characters without inter-character cancellation bounded `‖unconditionalHardyOperator‖` by
`O_{a, b}((1 + log N)²)` and the weighted Goldbach error by `O_{φ, a, b}(N^{2a} (1 + log N)²)`.

Here we exploit odd-character orthogonality across `χ mod N` (`twice_sum_odd_unitCharacter_mul_star`)
together with diagonal Hadamard three-lines interpolation across the unconditional Stage-2
zero-free strip:

1. **Exact right-half-plane off-diagonal congruence identity
   (`characterKernel_sub_diagonalSeries_eq_offDiagonal`):**
   For `Re s > 1 / 2` and `Re z > 1 / 2`, odd-character orthogonality cancels `diagonalSeries N`
   identically from `characterKernel N s z`, leaving only off-diagonal coprime congruence pairs
   `(k, m)` with `(k ≠ m ∧ k ≡ m [ZMOD N])` or `N ∣ k + m`.

2. **Uniform `O_η(N^{-(1 + η / 2)})` right-half-plane decay
   (`norm_characterKernel_sub_diagonalSeries_le_rpow`):**
   Every surviving pair with `k ≤ m` satisfies `m ≥ q N / 2` where `q ≥ 1` is the quotient
   `(m - k) / N` or `(k + m) / N`, yielding uniform `O_η(N^{-(1 + η / 2)})` decay across all
   heights `Im s, Im z ∈ ℝ` on `Re s, Re z ≥ 1 / 2 + η`.

3. **Diagonal single-variable Hadamard three-lines interpolation
   (`norm_dampedCharacterDiff_le_three_lines`):**
   Interpolating `ζ ↦ Φ_N(ζ + δ₁ + i t₁, ζ + δ₂ - i t₂) / ((1 + s)(1 + w))` between
   `σ₀ ∈ (stage2StripEdge, a)` and `1 / 2 + η` transfers polynomial `N^{-θ(1 + η / 2)}` decay
   into the critical strip on all four boundary edges `(a, a), (a, b), (b, a), (b, b)`.

4. **Polynomial Hilbert–Schmidt & operator-norm decay and `O_ε(N^ε)` Goldbach error scaling
   (`hsNormSq_unconditionalHardyOperator_le_rpow_neg`,
   `norm_unconditionalHardyOperator_le_rpow_neg`,
   `singularSeries_le_rpow_eps`, `unconditional_goldbach_error_le_rpow_eps`):**
   On every closed substrip `[a, b] ⊂ (stage2StripEdge, 1 / 2)`, both `hsNormSq` and the operator
   norm of `unconditionalHardyOperator` decay polynomially as `O(N^{-δ})` (`δ > 0`), and sending
   `a → (1 / 2)⁻` reduces the unconditional Hardy-operator Goldbach error bound to `O_{φ, ε}(N^ε)`
   for every `ε > 0`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex MeasureTheory Set Filter Finset ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open BezoutValuationIncidence
open scoped BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false

local instance instDecidableOddCharOffDiagHS (M : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

/-! ## Part I: Exact right-half-plane off-diagonal congruence expansion -/

/-- Off-diagonal odd-character arithmetic coefficient at modulus `N`: vanishes when `k = 0`, `m = 0`,
or `gcd(k, N) > 1` or `gcd(m, N) > 1`, and equals
`Λ(k) Λ(m) (1_{k ≠ m ∧ k ≡ m (mod N)} - 1_{k ≡ -m (mod N)})` on coprime positive pairs. -/
def offDiagonalCoeff (N k m : ℕ) : ℝ :=
  if k = 0 ∨ m = 0 then 0
  else if k.Coprime N ∧ m.Coprime N then
    (Λ k) * (Λ m) *
      ((if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
        (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0))
  else 0

/-- Single `(k, m)` Dirichlet term of `characterKernel N s z - diagonalSeries N (s + conj z)` on
`Re s > 1 / 2, Re z > 1 / 2`. -/
def offDiagonalTerm (N : ℕ) (s z : ℂ) (k m : ℕ) : ℂ :=
  ((offDiagonalCoeff N k m : ℝ) : ℂ) /
    ((k : ℂ) ^ ((1 / 2 : ℂ) + s) * (m : ℂ) ^ ((1 / 2 : ℂ) + conj z))

private lemma conj_natCast_cpow_eq (k : ℕ) (w : ℂ) :
    conj ((k : ℂ) ^ w) = (k : ℂ) ^ (conj w) := by
  have h := Complex.conj_cpow (k : ℂ) (conj w)
    (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast, Complex.conj_conj] at h
  exact h.symm

private lemma characterFeature_eq_neg_LSeries {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    characterFeature χ s = -LSeries (twistedMangoldt χ) ((1 / 2 : ℂ) + s) := by
  have hs1 : 1 < ((1 / 2 : ℂ) + s).re := by
    norm_num [Complex.add_re]
    linarith only [hs]
  change deriv χ.LFunction ((1 / 2 : ℂ) + s) / χ.LFunction ((1 / 2 : ℂ) + s) = _
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs1, χ.LFunction_eq_LSeries hs1,
    ← neg_eq_iff_eq_neg, ← neg_div]
  exact (χ.LSeries_twist_vonMangoldt_eq hs1).symm

/-- Nonnegative real majorant `k ↦ Λ(k) / k^σ` (`0` at `k = 0`), summable for every `σ > 1`. -/
private def mangoldtRealTerm (σ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (Λ k) / (k : ℝ) ^ σ

private lemma mangoldtRealTerm_nonneg (σ : ℝ) (k : ℕ) :
    0 ≤ mangoldtRealTerm σ k := by
  unfold mangoldtRealTerm
  split_ifs with hk
  · exact le_rfl
  · exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) σ)

private lemma summable_mangoldtRealTerm {σ : ℝ} (hσ : 1 < σ) :
    Summable (mangoldtRealTerm σ) := by
  have hs1 : 1 < ((σ : ℝ) : ℂ).re := by simpa using hσ
  have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).norm
  refine hL.congr fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [mangoldtRealTerm]
  · rw [LSeries.term_of_ne_zero hk.ne']
    change ‖((Λ k : ℝ) : ℂ) / (k : ℂ) ^ ((σ : ℝ) : ℂ)‖ = mangoldtRealTerm σ k
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hk, Complex.ofReal_re, mangoldtRealTerm, if_neg hk.ne']

private lemma norm_twistedMangoldt_term_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (k : ℕ) :
    ‖LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + s) k‖ ≤
      mangoldtRealTerm (1 / 2 + s.re) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [mangoldtRealTerm]
  · rw [LSeries.term_of_ne_zero hk.ne', mangoldtRealTerm, if_neg hk.ne',
      norm_div, twistedMangoldt, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos hk]
    have hre : ((1 / 2 : ℂ) + s).re = 1 / 2 + s.re := by norm_num [Complex.add_re]
    rw [hre]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    calc
      ‖χ (k : ZMod N)‖ * Λ k ≤ 1 * Λ k :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) vonMangoldt_nonneg
      _ = Λ k := one_mul _

private lemma norm_offDiagonalTerm_le_two_mul (N : ℕ) (s z : ℂ) (k m : ℕ) :
    ‖offDiagonalTerm N s z k m‖ ≤
      2 * mangoldtRealTerm (1 / 2 + s.re) k * mangoldtRealTerm (1 / 2 + z.re) m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [offDiagonalTerm, offDiagonalCoeff, mangoldtRealTerm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [offDiagonalTerm, offDiagonalCoeff, mangoldtRealTerm]
  have hcoeff : |offDiagonalCoeff N k m| ≤ 2 * (Λ k) * (Λ m) := by
    unfold offDiagonalCoeff
    rw [if_neg (by omega)]
    have hΛ_nn : 0 ≤ (Λ k) * (Λ m) :=
      mul_nonneg (vonMangoldt_nonneg (n := k)) (vonMangoldt_nonneg (n := m))
    by_cases hcop : k.Coprime N ∧ m.Coprime N
    · rw [if_pos hcop, abs_mul, abs_of_nonneg hΛ_nn]
      have hind :
          |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
            (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)| ≤ 2 := by
        split_ifs <;> norm_num
      nlinarith only [hind, hΛ_nn]
    · rw [if_neg hcop, abs_zero]
      linarith only [hΛ_nn]
  rw [offDiagonalTerm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos hk, Complex.norm_natCast_cpow_of_pos hm,
    mangoldtRealTerm, if_neg hk.ne', mangoldtRealTerm, if_neg hm.ne']
  have hre_s : ((1 / 2 : ℂ) + s).re = 1 / 2 + s.re := by norm_num [Complex.add_re]
  have hre_z : ((1 / 2 : ℂ) + conj z).re = 1 / 2 + z.re := by norm_num [Complex.add_re]
  rw [hre_s, hre_z]
  calc
    |offDiagonalCoeff N k m| / ((k : ℝ) ^ (1 / 2 + s.re) * (m : ℝ) ^ (1 / 2 + z.re))
      ≤ (2 * Λ k * Λ m) / ((k : ℝ) ^ (1 / 2 + s.re) * (m : ℝ) ^ (1 / 2 + z.re)) :=
        div_le_div_of_nonneg_right hcoeff (by positivity)
    _ = 2 * (Λ k / (k : ℝ) ^ (1 / 2 + s.re)) * (Λ m / (m : ℝ) ^ (1 / 2 + z.re)) := by ring

private lemma twice_sum_odd_char_nat (n k m : ℕ) :
    2 * (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      χ (k : ZMod (n + 1)) * star (χ (m : ZMod (n + 1)))) =
    if k.Coprime (n + 1) ∧ m.Coprime (n + 1) then
      (if (k : ZMod (n + 1)) = (m : ZMod (n + 1)) then ((n + 1).totient : ℂ) else 0) -
        (if -((k : ZMod (n + 1))) = (m : ZMod (n + 1)) then ((n + 1).totient : ℂ) else 0)
    else 0 := by
  by_cases hcop : k.Coprime (n + 1) ∧ m.Coprime (n + 1)
  · rw [if_pos hcop]
    let uk : (ZMod (n + 1))ˣ := ZMod.unitOfCoprime k hcop.1
    let um : (ZMod (n + 1))ˣ := ZMod.unitOfCoprime m hcop.2
    have huk : (uk : ZMod (n + 1)) = (k : ZMod (n + 1)) := ZMod.coe_unitOfCoprime k hcop.1
    have hum : (um : ZMod (n + 1)) = (m : ZMod (n + 1)) := ZMod.coe_unitOfCoprime m hcop.2
    have h := twice_sum_odd_unitCharacter_mul_star n uk um
    have heq1 : (uk = um) ↔ ((k : ZMod (n + 1)) = (m : ZMod (n + 1))) := by
      rw [Units.ext_iff, huk, hum]
    have heq2 : (-uk = um) ↔ (-((k : ZMod (n + 1))) = (m : ZMod (n + 1))) := by
      rw [Units.ext_iff, Units.val_neg, huk, hum]
    simpa only [huk, hum, heq1, heq2] using h
  · rw [if_neg hcop]
    suffices hzero :
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          χ (k : ZMod (n + 1)) * star (χ (m : ZMod (n + 1)))) = 0 by
      rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun χ _ => ?_
    by_cases hk : k.Coprime (n + 1)
    · have hm : ¬ m.Coprime (n + 1) := fun hm' => hcop ⟨hk, hm'⟩
      have hnu : ¬ IsUnit (m : ZMod (n + 1)) := fun hu =>
        hm ((ZMod.isUnit_iff_coprime m (n + 1)).mp hu)
      rw [MulChar.map_nonunit χ hnu, star_zero, mul_zero]
    · have hnu : ¬ IsUnit (k : ZMod (n + 1)) := fun hu =>
        hk ((ZMod.isUnit_iff_coprime k (n + 1)).mp hu)
      rw [MulChar.map_nonunit χ hnu, zero_mul]

private lemma odd_char_term_avg_eq (n : ℕ) (s z : ℂ) (k m : ℕ) :
    ((2 : ℂ) / ((n + 1).totient : ℂ)) *
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
        LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + s) k *
          conj (LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + z) m)) =
    (if m = k then LSeries.term (diagonalCoefficient (n + 1)) (1 + (s + conj z)) k else 0) +
      offDiagonalTerm (n + 1) s z k m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [offDiagonalTerm, offDiagonalCoeff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hmk : (0 : ℕ) ≠ k := hk.ne
    simp [hmk, offDiagonalTerm, offDiagonalCoeff]
  have htot_ne : ((n + 1).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.succ_pos n)).ne'
  have hconj_half : conj ((1 / 2 : ℂ) + z) = (1 / 2 : ℂ) + conj z := by
    apply Complex.ext <;> simp
  have hpull :
      ((2 : ℂ) / ((n + 1).totient : ℂ)) *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + s) k *
            conj (LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + z) m)) =
      (((n + 1).totient : ℂ)⁻¹ *
        (2 * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          χ (k : ZMod (n + 1)) * star (χ (m : ZMod (n + 1))))) *
        (((Λ k : ℂ) * (Λ m : ℂ)) /
          ((k : ℂ) ^ ((1 / 2 : ℂ) + s) * (m : ℂ) ^ ((1 / 2 : ℂ) + conj z))) := by
    simp only [LSeries.term_of_ne_zero hk.ne', LSeries.term_of_ne_zero hm.ne',
      twistedMangoldt, map_div₀, map_mul, Complex.conj_ofReal, conj_natCast_cpow_eq,
      hconj_half, RCLike.star_def]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => by ring
  rw [hpull, twice_sum_odd_char_nat n k m]
  by_cases hcop : k.Coprime (n + 1) ∧ m.Coprime (n + 1)
  · rw [if_pos hcop]
    by_cases hmk : m = k
    · subst m
      have hk_neC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hpow : (k : ℂ) ^ ((1 / 2 : ℂ) + s) * (k : ℂ) ^ ((1 / 2 : ℂ) + conj z) =
          (k : ℂ) ^ (1 + (s + conj z)) := by
        rw [← Complex.cpow_add _ _ hk_neC]
        congr 1
        ring
      have hnot0 : ¬ (k = 0 ∨ k = 0) := by omega
      have hnotne : ¬ (k ≠ k ∧ (k : ZMod (n + 1)) = (k : ZMod (n + 1))) := fun h => h.1 rfl
      have heq_kk : (k : ZMod (n + 1)) = (k : ZMod (n + 1)) := rfl
      have heq_nat : k = k := rfl
      rw [if_pos heq_kk, if_pos heq_nat, LSeries.term_of_ne_zero hk.ne', diagonalCoefficient,
        if_pos hcop.1, offDiagonalTerm, offDiagonalCoeff, if_neg hnot0, if_pos hcop,
        if_neg hnotne, ← hpow]
      by_cases hneg : -((k : ZMod (n + 1))) = (k : ZMod (n + 1))
      · rw [if_pos hneg, if_pos hneg]; push_cast; field_simp [htot_ne]; ring
      · rw [if_neg hneg, if_neg hneg]; push_cast; field_simp [htot_ne]; ring
    · have hkm : k ≠ m := fun h => hmk h.symm
      have hnot0 : ¬ (k = 0 ∨ m = 0) := by omega
      rw [if_neg hmk, zero_add, offDiagonalTerm, offDiagonalCoeff, if_neg hnot0, if_pos hcop]
      by_cases heq : (k : ZMod (n + 1)) = (m : ZMod (n + 1))
      · have hkm_eq : k ≠ m ∧ (k : ZMod (n + 1)) = (m : ZMod (n + 1)) := ⟨hkm, heq⟩
        rw [if_pos heq]
        by_cases hneg : -((k : ZMod (n + 1))) = (m : ZMod (n + 1))
        · rw [if_pos hneg, if_pos hkm_eq, if_pos hneg]; push_cast; field_simp [htot_ne]
        · rw [if_neg hneg, if_pos hkm_eq, if_neg hneg]; push_cast; field_simp [htot_ne]; ring
      · have hnkm_eq : ¬ (k ≠ m ∧ (k : ZMod (n + 1)) = (m : ZMod (n + 1))) := fun h => heq h.2
        rw [if_neg heq]
        by_cases hneg : -((k : ZMod (n + 1))) = (m : ZMod (n + 1))
        · rw [if_pos hneg, if_neg hnkm_eq, if_pos hneg]; push_cast; field_simp [htot_ne]; ring
        · rw [if_neg hneg, if_neg hnkm_eq, if_neg hneg]; push_cast; field_simp [htot_ne]; ring
  · rw [if_neg hcop]
    have hdiag0 :
        (if m = k then LSeries.term (diagonalCoefficient (n + 1)) (1 + (s + conj z)) k else 0) =
          0 := by
      by_cases hmk : m = k
      · subst m
        have hnk : ¬ k.Coprime (n + 1) := fun hk' => hcop ⟨hk', hk'⟩
        rw [if_pos rfl, LSeries.term_of_ne_zero hk.ne', diagonalCoefficient, if_neg hnk, zero_div]
      · simp [hmk]
    have hoff0 : offDiagonalTerm (n + 1) s z k m = 0 := by
      simp [offDiagonalTerm, offDiagonalCoeff, hcop]
    rw [hdiag0, hoff0]
    ring

/-- **Exact right-half-plane off-diagonal congruence identity:** on `Re s > 1 / 2, Re z > 1 / 2`,
odd-character orthogonality cancels `diagonalSeries (n + 1) (s + conj z)` identically from
`characterKernel (n + 1) s z`, leaving the absolutely convergent off-diagonal congruence series. -/
theorem characterKernel_sub_diagonalSeries_eq_offDiagonal (n : ℕ) {s z : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) (hz : (1 / 2 : ℝ) < z.re) :
    characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z) =
      ∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m := by
  have hs1 : 1 < 1 / 2 + s.re := by linarith only [hs]
  have hz1 : 1 < 1 / 2 + z.re := by linarith only [hz]
  have hu_s : Summable (mangoldtRealTerm (1 / 2 + s.re)) := summable_mangoldtRealTerm hs1
  have hu_z : Summable (mangoldtRealTerm (1 / 2 + z.re)) := summable_mangoldtRealTerm hz1
  let S_odd := univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd)
  let A (χ : DirichletCharacter ℂ (n + 1)) (k : ℕ) : ℂ :=
    LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + s) k
  let B (χ : DirichletCharacter ℂ (n + 1)) (m : ℕ) : ℂ :=
    conj (LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + z) m)
  have hA_sum : ∀ χ : DirichletCharacter ℂ (n + 1), Summable (A χ) := fun χ =>
    Summable.of_norm (hu_s.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_twistedMangoldt_term_le χ))
  have hB_sum : ∀ χ : DirichletCharacter ℂ (n + 1), Summable (B χ) := fun χ =>
    Summable.of_norm (hu_z.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      dsimp only [B]; rw [RCLike.norm_conj]; exact norm_twistedMangoldt_term_le χ m)
  have hchar : characterKernel (n + 1) s z =
      ∑' k : ℕ, ∑' m : ℕ,
        ((2 : ℂ) / ((n + 1).totient : ℂ)) * ∑ χ ∈ S_odd, A χ k * B χ m := by
    have hprod_χ : ∀ χ ∈ S_odd,
        characterFeature χ s * star (characterFeature χ z) =
          ∑' k : ℕ, ∑' m : ℕ, A χ k * B χ m := by
      intro χ _
      rw [characterFeature_eq_neg_LSeries χ hs, characterFeature_eq_neg_LSeries χ hz,
        RCLike.star_def, map_neg, neg_mul_neg]
      change (∑' k : ℕ, A χ k) * conj (∑' m : ℕ, LSeries.term (twistedMangoldt χ) ((1 / 2 : ℂ) + z) m) = _
      rw [Complex.conj_tsum]
      change (∑' k : ℕ, A χ k) * (∑' m : ℕ, B χ m) = _
      rw [← tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [← tsum_mul_left]
    unfold characterKernel
    change ((2 : ℂ) / ((n + 1).totient : ℂ)) *
      (∑ χ ∈ S_odd, characterFeature χ s * star (characterFeature χ z)) = _
    rw [Finset.sum_congr rfl hprod_χ]
    have houter_sum : ∀ χ ∈ S_odd, Summable (fun k : ℕ => ∑' m : ℕ, A χ k * B χ m) := by
      intro χ _
      have heq : (fun k : ℕ => ∑' m : ℕ, A χ k * B χ m) = fun k => A χ k * (∑' m : ℕ, B χ m) := by
        ext k; rw [← tsum_mul_left]
      rw [heq]
      exact (hA_sum χ).mul_right _
    rw [← Summable.tsum_finsetSum houter_sum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← Summable.tsum_finsetSum (fun χ _ => (hB_sum χ).mul_left (A χ k)), ← tsum_mul_left]
  have hoff_row : ∀ k : ℕ, Summable (fun m : ℕ => offDiagonalTerm (n + 1) s z k m) := fun k =>
    Summable.of_norm ((hu_z.mul_left (2 * mangoldtRealTerm (1 / 2 + s.re) k)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (norm_offDiagonalTerm_le_two_mul (n + 1) s z k))
  have hdiag_sum : LSeriesSummable (diagonalCoefficient (n + 1)) (1 + (s + conj z)) :=
    diagonalSeries_summable (n + 1) (by
      norm_num [Complex.add_re]
      linarith only [hs, hz])
  have hoff_outer : Summable (fun k : ℕ => ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m) := by
    refine Summable.of_norm
      ((hu_s.mul_left (2 * ∑' m : ℕ, mangoldtRealTerm (1 / 2 + z.re) m)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun k => ?_)
    have hnorm_row : Summable (fun m : ℕ => ‖offDiagonalTerm (n + 1) s z k m‖) :=
      (hu_z.mul_left (2 * mangoldtRealTerm (1 / 2 + s.re) k)).of_nonneg_of_le
        (fun _ => norm_nonneg _) (norm_offDiagonalTerm_le_two_mul (n + 1) s z k)
    calc
      ‖∑' m : ℕ, offDiagonalTerm (n + 1) s z k m‖
        ≤ ∑' m : ℕ, ‖offDiagonalTerm (n + 1) s z k m‖ := norm_tsum_le_tsum_norm hnorm_row
      _ ≤ ∑' m : ℕ, (2 * mangoldtRealTerm (1 / 2 + s.re) k) *
            mangoldtRealTerm (1 / 2 + z.re) m :=
          Summable.tsum_le_tsum (norm_offDiagonalTerm_le_two_mul (n + 1) s z k)
            hnorm_row (hu_z.mul_left _)
      _ = (2 * ∑' m : ℕ, mangoldtRealTerm (1 / 2 + z.re) m) *
            mangoldtRealTerm (1 / 2 + s.re) k := by
          rw [tsum_mul_left]; ring
  rw [hchar]
  have hrow_split : ∀ k : ℕ,
      (∑' m : ℕ, ((2 : ℂ) / ((n + 1).totient : ℂ)) * ∑ χ ∈ S_odd, A χ k * B χ m) =
        LSeries.term (diagonalCoefficient (n + 1)) (1 + (s + conj z)) k +
          ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m := by
    intro k
    dsimp only [S_odd, A, B]
    simp_rw [odd_char_term_avg_eq n s z k]
    have hite_sum : Summable (fun m : ℕ =>
        if m = k then LSeries.term (diagonalCoefficient (n + 1)) (1 + (s + conj z)) k else 0) :=
      hasSum_ite_eq k _ |>.summable
    rw [Summable.tsum_add hite_sum (hoff_row k), tsum_ite_eq]
  simp_rw [hrow_split]
  rw [Summable.tsum_add hdiag_sum hoff_outer]
  change (diagonalSeries (n + 1) (s + conj z) +
    ∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m) -
    diagonalSeries (n + 1) (s + conj z) = _
  ring

/-! ## Part II: Uniform `O_η(N^{-(1 + η / 2)})` decay on `Re s, Re z ≥ 1 / 2 + η` -/

private lemma mangoldt_div_rpow_le_half_shift {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) :
    (Λ m) / (m : ℝ) ^ (1 + η) ≤ (2 / η) * (m : ℝ) ^ (-(1 + η / 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hη2 : 0 < η / 2 := half_pos hη
  have hlog_pow : Real.log ((m : ℝ) ^ (η / 2)) ≤ (m : ℝ) ^ (η / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (η / 2))
    linarith only [h1]
  rw [Real.log_rpow hm_pos] at hlog_pow
  have hlog_le : Real.log (m : ℝ) ≤ (2 / η) * (m : ℝ) ^ (η / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith only [hlog_pow]
  have hv_le : Λ m ≤ (2 / η) * (m : ℝ) ^ (η / 2) :=
    vonMangoldt_le_log.trans hlog_le
  rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
  calc
    (Λ m) * (m : ℝ) ^ (-(1 + η))
      ≤ ((2 / η) * (m : ℝ) ^ (η / 2)) * (m : ℝ) ^ (-(1 + η)) :=
        mul_le_mul_of_nonneg_right hv_le (Real.rpow_nonneg hm_pos.le _)
    _ = (2 / η) * ((m : ℝ) ^ (η / 2) * (m : ℝ) ^ (-(1 + η))) := by ring
    _ = (2 / η) * (m : ℝ) ^ (-(1 + η / 2)) := by
        rw [← Real.rpow_add hm_pos]
        congr 2
        ring

private lemma zmod_eq_imp_dvd_sub {N a b : ℕ} (hab : a ≤ b)
    (heq : (a : ZMod N) = (b : ZMod N)) : N ∣ b - a := by
  have hb : b = (b - a) + a := (Nat.sub_add_cancel hab).symm
  have hz : ((b - a : ℕ) : ZMod N) = 0 := by
    have hc : (b : ZMod N) = ((b - a : ℕ) : ZMod N) + (a : ZMod N) := by
      conv_lhs => rw [hb]
      push_cast
      rfl
    linear_combination hc.symm + heq.symm
  exact (ZMod.natCast_eq_zero_iff (b - a) N).mp hz

private lemma zmod_neg_eq_imp_dvd_add {N a b : ℕ}
    (heq : -((a : ZMod N)) = (b : ZMod N)) : N ∣ a + b := by
  have hz : ((a + b : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination -heq
  exact (ZMod.natCast_eq_zero_iff (a + b) N).mp hz

private def congruenceUpperDiff (N : ℕ) (η : ℝ) (a b : ℕ) : ℝ :=
  if 1 ≤ a ∧ a < b ∧ N ∣ b - a then
    mangoldtRealTerm (1 + η) a * mangoldtRealTerm (1 + η) b
  else 0

private def congruenceUpperSum (N : ℕ) (η : ℝ) (a b : ℕ) : ℝ :=
  if 1 ≤ a ∧ a ≤ b ∧ N ∣ a + b then
    mangoldtRealTerm (1 + η) a * mangoldtRealTerm (1 + η) b
  else 0

private lemma tsum_congruenceUpperDiff_row_le {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) (a : ℕ) :
    (∑' b : ℕ, congruenceUpperDiff N η a b) ≤
      ((2 / η) * (2 : ℝ) ^ (1 + η / 2) * ∑' q : ℕ, (q : ℝ) ^ (-(1 + η / 2))) *
        (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c_η : ℝ := (2 / η) * (2 : ℝ) ^ (1 + η / 2)
  let G (q : ℕ) : ℝ :=
    c_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a * (q : ℝ) ^ (-(1 + η / 2))
  have hq_sum : Summable (fun q : ℕ => (q : ℝ) ^ (-(1 + η / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith only [hη])
  have hG_sum : Summable G :=
    hq_sum.mul_left (c_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a)
  let S : Set ℕ := {b : ℕ | 1 ≤ a ∧ a < b ∧ N ∣ b - a}
  have hsupp : Function.support (congruenceUpperDiff N η a) ⊆ S := by
    intro b hb
    unfold congruenceUpperDiff at hb
    by_contra hnot
    exact hb (if_neg hnot)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let f (r : S) : ℕ := (r.1 - a) / N
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hfeq
    apply Subtype.ext
    have h1 := Nat.div_mul_cancel r₁.2.2.2
    have h2 := Nat.div_mul_cancel r₂.2.2.2
    have hsub : r₁.1 - a = r₂.1 - a := by
      calc
        r₁.1 - a = f r₁ * N := h1.symm
        _ = f r₂ * N := by rw [hfeq]
        _ = r₂.1 - a := h2
    have hle1 : a ≤ r₁.1 := r₁.2.2.1.le
    have hle2 : a ≤ r₂.1 := r₂.2.2.1.le
    omega
  have hb_le : ∀ r : S, congruenceUpperDiff N η a r.1 ≤ G (f r) := by
    intro r
    obtain ⟨ha1, hab, hdvd⟩ := r.2
    have hfr_mul : f r * N = r.1 - a := Nat.div_mul_cancel hdvd
    have hfr_pos : 1 ≤ f r := by
      by_contra h0
      have hf0 : f r = 0 := by omega
      rw [hf0, zero_mul] at hfr_mul
      omega
    have hr_ge : ((f r : ℝ) * (N : ℝ)) / 2 ≤ (r.1 : ℝ) := by
      have hnat : f r * N ≤ r.1 := by omega
      have hreal : (f r : ℝ) * (N : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hnat
      have hnn : 0 ≤ (f r : ℝ) * (N : ℝ) := by positivity
      linarith only [hreal, hnn]
    have hr1 : 1 ≤ r.1 := by omega
    have hu_r : mangoldtRealTerm (1 + η) r.1 ≤
        c_η * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2)) := by
      rw [mangoldtRealTerm, if_neg (by omega)]
      have h1 := mangoldt_div_rpow_le_half_shift hη hr1
      have hfn_pos : 0 < ((f r : ℝ) * (N : ℝ)) / 2 := by
        have : (0 : ℝ) < (f r : ℝ) := Nat.cast_pos.mpr hfr_pos
        positivity
      have h2 : (r.1 : ℝ) ^ (-(1 + η / 2)) ≤ (((f r : ℝ) * (N : ℝ)) / 2) ^ (-(1 + η / 2)) :=
        Real.rpow_le_rpow_of_nonpos hfn_pos hr_ge (by linarith only [hη])
      have h3 : (((f r : ℝ) * (N : ℝ)) / 2) ^ (-(1 + η / 2)) =
          (2 : ℝ) ^ (1 + η / 2) * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2)) := by
        have hfp : (0 : ℝ) < (f r : ℝ) := Nat.cast_pos.mpr hfr_pos
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          Real.mul_rpow hfp.le hN_pos.le, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two,
          inv_inv]
        ring
      calc
        (Λ r.1) / (r.1 : ℝ) ^ (1 + η)
          ≤ (2 / η) * (r.1 : ℝ) ^ (-(1 + η / 2)) := h1
        _ ≤ (2 / η) * (((f r : ℝ) * (N : ℝ)) / 2) ^ (-(1 + η / 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c_η * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2)) := by
            rw [h3]; dsimp only [c_η]; ring
    unfold congruenceUpperDiff
    rw [if_pos ⟨ha1, hab, hdvd⟩]
    dsimp only [G]
    calc
      mangoldtRealTerm (1 + η) a * mangoldtRealTerm (1 + η) r.1
        ≤ mangoldtRealTerm (1 + η) a *
            (c_η * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2))) :=
          mul_le_mul_of_nonneg_left hu_r (mangoldtRealTerm_nonneg _ _)
      _ = c_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a *
            (f r : ℝ) ^ (-(1 + η / 2)) := by ring
  have hr_sum : Summable (fun r : S => congruenceUpperDiff N η a r.1) :=
    (hG_sum.comp_injective hf_inj).of_nonneg_of_le
      (fun r => by
        unfold congruenceUpperDiff
        split_ifs
        · exact mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)
        · exact le_rfl)
      hb_le
  have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
    dsimp only [G, c_η]
    have := mangoldtRealTerm_nonneg (1 + η) a
    positivity
  have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
  refine hle.trans_eq ?_
  dsimp only [G, c_η]
  rw [tsum_mul_left]
  ring

private lemma tsum_congruenceUpperSum_row_le {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) (a : ℕ) :
    (∑' b : ℕ, congruenceUpperSum N η a b) ≤
      ((2 / η) * (2 : ℝ) ^ (1 + η / 2) * ∑' q : ℕ, (q : ℝ) ^ (-(1 + η / 2))) *
        (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c_η : ℝ := (2 / η) * (2 : ℝ) ^ (1 + η / 2)
  let G (q : ℕ) : ℝ :=
    c_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a * (q : ℝ) ^ (-(1 + η / 2))
  have hq_sum : Summable (fun q : ℕ => (q : ℝ) ^ (-(1 + η / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith only [hη])
  have hG_sum : Summable G :=
    hq_sum.mul_left (c_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a)
  let S : Set ℕ := {b : ℕ | 1 ≤ a ∧ a ≤ b ∧ N ∣ a + b}
  have hsupp : Function.support (congruenceUpperSum N η a) ⊆ S := by
    intro b hb
    unfold congruenceUpperSum at hb
    by_contra hnot
    exact hb (if_neg hnot)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let f (r : S) : ℕ := (a + r.1) / N
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hfeq
    apply Subtype.ext
    have h1 := Nat.div_mul_cancel r₁.2.2.2
    have h2 := Nat.div_mul_cancel r₂.2.2.2
    have hadd : a + r₁.1 = a + r₂.1 := by
      calc
        a + r₁.1 = f r₁ * N := h1.symm
        _ = f r₂ * N := by rw [hfeq]
        _ = a + r₂.1 := h2
    omega
  have hb_le : ∀ r : S, congruenceUpperSum N η a r.1 ≤ G (f r) := by
    intro r
    obtain ⟨ha1, hab, hdvd⟩ := r.2
    have hfr_mul : f r * N = a + r.1 := Nat.div_mul_cancel hdvd
    have hfr_pos : 1 ≤ f r := by
      by_contra h0
      have hf0 : f r = 0 := by omega
      rw [hf0, zero_mul] at hfr_mul
      omega
    have hr_ge : ((f r : ℝ) * (N : ℝ)) / 2 ≤ (r.1 : ℝ) := by
      have hnat : f r * N ≤ 2 * r.1 := by omega
      have hreal : (f r : ℝ) * (N : ℝ) ≤ 2 * (r.1 : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    have hr1 : 1 ≤ r.1 := by omega
    have hu_r : mangoldtRealTerm (1 + η) r.1 ≤
        c_η * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2)) := by
      rw [mangoldtRealTerm, if_neg (by omega)]
      have h1 := mangoldt_div_rpow_le_half_shift hη hr1
      have hfn_pos : 0 < ((f r : ℝ) * (N : ℝ)) / 2 := by
        have : (0 : ℝ) < (f r : ℝ) := Nat.cast_pos.mpr hfr_pos
        positivity
      have h2 : (r.1 : ℝ) ^ (-(1 + η / 2)) ≤ (((f r : ℝ) * (N : ℝ)) / 2) ^ (-(1 + η / 2)) :=
        Real.rpow_le_rpow_of_nonpos hfn_pos hr_ge (by linarith only [hη])
      have h3 : (((f r : ℝ) * (N : ℝ)) / 2) ^ (-(1 + η / 2)) =
          (2 : ℝ) ^ (1 + η / 2) * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2)) := by
        have hfp : (0 : ℝ) < (f r : ℝ) := Nat.cast_pos.mpr hfr_pos
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          Real.mul_rpow hfp.le hN_pos.le, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two,
          inv_inv]
        ring
      calc
        (Λ r.1) / (r.1 : ℝ) ^ (1 + η)
          ≤ (2 / η) * (r.1 : ℝ) ^ (-(1 + η / 2)) := h1
        _ ≤ (2 / η) * (((f r : ℝ) * (N : ℝ)) / 2) ^ (-(1 + η / 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c_η * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2)) := by
            rw [h3]; dsimp only [c_η]; ring
    unfold congruenceUpperSum
    rw [if_pos ⟨ha1, hab, hdvd⟩]
    dsimp only [G]
    calc
      mangoldtRealTerm (1 + η) a * mangoldtRealTerm (1 + η) r.1
        ≤ mangoldtRealTerm (1 + η) a *
            (c_η * (N : ℝ) ^ (-(1 + η / 2)) * (f r : ℝ) ^ (-(1 + η / 2))) :=
          mul_le_mul_of_nonneg_left hu_r (mangoldtRealTerm_nonneg _ _)
      _ = c_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a *
            (f r : ℝ) ^ (-(1 + η / 2)) := by ring
  have hr_sum : Summable (fun r : S => congruenceUpperSum N η a r.1) :=
    (hG_sum.comp_injective hf_inj).of_nonneg_of_le
      (fun r => by
        unfold congruenceUpperSum
        split_ifs
        · exact mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)
        · exact le_rfl)
      hb_le
  have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
    dsimp only [G, c_η]
    have := mangoldtRealTerm_nonneg (1 + η) a
    positivity
  have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
  refine hle.trans_eq ?_
  dsimp only [G, c_η]
  rw [tsum_mul_left]
  ring

/-- **Uniform `O_η(N^{-(1 + η / 2)})` right-half-plane decay:** across all `Re s ≥ 1 / 2 + η`
and `Re z ≥ 1 / 2 + η` (`η > 0`), odd-character orthogonality makes
`‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ ≤ C_R(η) (n + 1)^{-(1 + η / 2)}`
uniformly in `n`, `Im s`, and `Im z`. -/
theorem norm_characterKernel_sub_diagonalSeries_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ (n : ℕ) (s z : ℂ),
      1 / 2 + η ≤ s.re → 1 / 2 + η ≤ z.re →
        ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ ≤
          C_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2)) := by
  let K_η : ℝ := (2 / η) * (2 : ℝ) ^ (1 + η / 2) * ∑' q : ℕ, (q : ℝ) ^ (-(1 + η / 2))
  let U_η : ℝ := ∑' a : ℕ, mangoldtRealTerm (1 + η) a
  have hq_nn : 0 ≤ ∑' q : ℕ, (q : ℝ) ^ (-(1 + η / 2)) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hK_nn : 0 ≤ K_η := by dsimp only [K_η]; positivity
  have hU_nn : 0 ≤ U_η := tsum_nonneg (mangoldtRealTerm_nonneg (1 + η))
  refine ⟨4 * K_η * U_η, by positivity, ?_⟩
  intro n s z hs hz
  let N : ℕ := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hs_half : (1 / 2 : ℝ) < s.re := by linarith only [hs, hη]
  have hz_half : (1 / 2 : ℝ) < z.re := by linarith only [hz, hη]
  rw [characterKernel_sub_diagonalSeries_eq_offDiagonal n hs_half hz_half]
  have hu : Summable (mangoldtRealTerm (1 + η)) :=
    summable_mangoldtRealTerm (by linarith only [hη])
  have hpt : ∀ k m : ℕ, ‖offDiagonalTerm N s z k m‖ ≤
      congruenceUpperDiff N η k m + congruenceUpperDiff N η m k +
        congruenceUpperSum N η k m + congruenceUpperSum N η m k := by
    intro k m
    have hnn_d1 : 0 ≤ congruenceUpperDiff N η k m := by
      unfold congruenceUpperDiff; split_ifs
      · exact mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)
      · exact le_rfl
    have hnn_d2 : 0 ≤ congruenceUpperDiff N η m k := by
      unfold congruenceUpperDiff; split_ifs
      · exact mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)
      · exact le_rfl
    have hnn_s1 : 0 ≤ congruenceUpperSum N η k m := by
      unfold congruenceUpperSum; split_ifs
      · exact mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)
      · exact le_rfl
    have hnn_s2 : 0 ≤ congruenceUpperSum N η m k := by
      unfold congruenceUpperSum; split_ifs
      · exact mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)
      · exact le_rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [offDiagonalTerm, offDiagonalCoeff, if_pos (Or.inl rfl), Complex.ofReal_zero,
        zero_div, norm_zero]
      linarith only [hnn_d1, hnn_d2, hnn_s1, hnn_s2]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [offDiagonalTerm, offDiagonalCoeff, if_pos (Or.inr rfl), Complex.ofReal_zero,
        zero_div, norm_zero]
      linarith only [hnn_d1, hnn_d2, hnn_s1, hnn_s2]
    have hpow_k : (k : ℝ) ^ (1 + η) ≤ (k : ℝ) ^ ((1 / 2 : ℂ) + s).re :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1 : ℝ) ≤ k)
        (by norm_num [Complex.add_re]; linarith only [hs])
    have hpow_m : (m : ℝ) ^ (1 + η) ≤ (m : ℝ) ^ ((1 / 2 : ℂ) + conj z).re :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
        (by norm_num [Complex.add_re]; linarith only [hz])
    rw [offDiagonalTerm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hk, Complex.norm_natCast_cpow_of_pos hm]
    have hden_le : (k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η) ≤
        (k : ℝ) ^ ((1 / 2 : ℂ) + s).re * (m : ℝ) ^ ((1 / 2 : ℂ) + conj z).re :=
      mul_le_mul hpow_k hpow_m (by positivity) (by positivity)
    have hdiv_le : |offDiagonalCoeff N k m| /
        ((k : ℝ) ^ ((1 / 2 : ℂ) + s).re * (m : ℝ) ^ ((1 / 2 : ℂ) + conj z).re) ≤
        |offDiagonalCoeff N k m| / ((k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η)) :=
      div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)) hden_le
    refine hdiv_le.trans ?_
    have hu_km : (Λ k * Λ m) / ((k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η)) =
        mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m := by
      rw [mangoldtRealTerm, if_neg hk.ne', mangoldtRealTerm, if_neg hm.ne']
      ring
    unfold offDiagonalCoeff
    rw [if_neg (by omega)]
    have hΛ_nn : 0 ≤ (Λ k) * (Λ m) :=
      mul_nonneg (vonMangoldt_nonneg (n := k)) (vonMangoldt_nonneg (n := m))
    by_cases hcop : k.Coprime N ∧ m.Coprime N
    · rw [if_pos hcop, abs_mul, abs_of_nonneg hΛ_nn]
      have htri_ind :
          |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
            (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)| ≤
          (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
            (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hstep1 :
          (Λ k * Λ m *
            |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
              (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)|) /
            ((k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η)) ≤
          mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m *
            ((if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
              (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)) := by
        rw [mul_div_right_comm, hu_km]
        exact mul_le_mul_of_nonneg_left htri_ind
          (mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _))
      refine hstep1.trans ?_
      rw [mul_add]
      have hd_part :
          mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m *
            (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) ≤
          congruenceUpperDiff N η k m + congruenceUpperDiff N η m k := by
        by_cases h1 : k ≠ m ∧ (k : ZMod N) = (m : ZMod N)
        · rw [if_pos h1, mul_one]
          rcases lt_or_gt_of_ne h1.1 with hlt | hgt
          · have hpos : congruenceUpperDiff N η k m =
                mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m :=
              if_pos ⟨hk, hlt, zmod_eq_imp_dvd_sub hlt.le h1.2⟩
            linarith only [hpos, hnn_d2]
          · have hpos : congruenceUpperDiff N η m k =
                mangoldtRealTerm (1 + η) m * mangoldtRealTerm (1 + η) k :=
              if_pos ⟨hm, hgt, zmod_eq_imp_dvd_sub hgt.le h1.2.symm⟩
            have hcomm : mangoldtRealTerm (1 + η) m * mangoldtRealTerm (1 + η) k =
                mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m := mul_comm _ _
            linarith only [hpos, hcomm, hnn_d1]
        · rw [if_neg h1, mul_zero]
          linarith only [hnn_d1, hnn_d2]
      have hs_part :
          mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m *
            (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) ≤
          congruenceUpperSum N η k m + congruenceUpperSum N η m k := by
        by_cases h2 : -((k : ZMod N)) = (m : ZMod N)
        · rw [if_pos h2, mul_one]
          have hdvd := zmod_neg_eq_imp_dvd_add h2
          rcases le_total k m with hle | hge
          · have hpos : congruenceUpperSum N η k m =
                mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m :=
              if_pos ⟨hk, hle, hdvd⟩
            linarith only [hpos, hnn_s2]
          · have hdvd' : N ∣ m + k := by rwa [add_comm]
            have hpos : congruenceUpperSum N η m k =
                mangoldtRealTerm (1 + η) m * mangoldtRealTerm (1 + η) k :=
              if_pos ⟨hm, hge, hdvd'⟩
            have hcomm : mangoldtRealTerm (1 + η) m * mangoldtRealTerm (1 + η) k =
                mangoldtRealTerm (1 + η) k * mangoldtRealTerm (1 + η) m := mul_comm _ _
            linarith only [hpos, hcomm, hnn_s1]
        · rw [if_neg h2, mul_zero]
          linarith only [hnn_s1, hnn_s2]
      linarith only [hd_part, hs_part]
    · rw [if_neg hcop, abs_zero, zero_div]
      linarith only [hnn_d1, hnn_d2, hnn_s1, hnn_s2]
  -- Product majorant `u a * u b` gives unconditional summability and Fubini swap for both kernels.
  have hprod_u : Summable (fun p : ℕ × ℕ =>
      mangoldtRealTerm (1 + η) p.1 * mangoldtRealTerm (1 + η) p.2) :=
    Summable.mul_of_nonneg hu hu (mangoldtRealTerm_nonneg _) (mangoldtRealTerm_nonneg _)
  have hD_le_u : ∀ a b : ℕ, 0 ≤ congruenceUpperDiff N η a b ∧
      congruenceUpperDiff N η a b ≤
        mangoldtRealTerm (1 + η) a * mangoldtRealTerm (1 + η) b := by
    intro a b; unfold congruenceUpperDiff; split_ifs
    · exact ⟨mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _), le_rfl⟩
    · exact ⟨le_rfl, mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)⟩
  have hS_le_u : ∀ a b : ℕ, 0 ≤ congruenceUpperSum N η a b ∧
      congruenceUpperSum N η a b ≤
        mangoldtRealTerm (1 + η) a * mangoldtRealTerm (1 + η) b := by
    intro a b; unfold congruenceUpperSum; split_ifs
    · exact ⟨mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _), le_rfl⟩
    · exact ⟨le_rfl, mul_nonneg (mangoldtRealTerm_nonneg _ _) (mangoldtRealTerm_nonneg _ _)⟩
  have hD_unc : Summable (Function.uncurry (congruenceUpperDiff N η)) :=
    hprod_u.of_nonneg_of_le (fun p => (hD_le_u p.1 p.2).1) (fun p => (hD_le_u p.1 p.2).2)
  have hS_unc : Summable (Function.uncurry (congruenceUpperSum N η)) :=
    hprod_u.of_nonneg_of_le (fun p => (hS_le_u p.1 p.2).1) (fun p => (hS_le_u p.1 p.2).2)
  have hD_row : ∀ a, Summable (congruenceUpperDiff N η a) := fun a =>
    (hu.mul_left _).of_nonneg_of_le (fun b => (hD_le_u a b).1) (fun b => (hD_le_u a b).2)
  have hD_col : ∀ b, Summable (fun a => congruenceUpperDiff N η a b) := fun b =>
    (hu.mul_right _).of_nonneg_of_le (fun a => (hD_le_u a b).1) (fun a => (hD_le_u a b).2)
  have hS_row : ∀ a, Summable (congruenceUpperSum N η a) := fun a =>
    (hu.mul_left _).of_nonneg_of_le (fun b => (hS_le_u a b).1) (fun b => (hS_le_u a b).2)
  have hS_col : ∀ b, Summable (fun a => congruenceUpperSum N η a b) := fun b =>
    (hu.mul_right _).of_nonneg_of_le (fun a => (hS_le_u a b).1) (fun a => (hS_le_u a b).2)
  have hD_row_outer : Summable (fun a : ℕ => ∑' b : ℕ, congruenceUpperDiff N η a b) :=
    (hu.mul_right U_η).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => (hD_le_u a b).1)
      (fun a => (Summable.tsum_le_tsum (fun b => (hD_le_u a b).2) (hD_row a) (hu.mul_left _)).trans_eq
        (tsum_mul_left))
  have hD_col_outer : Summable (fun b : ℕ => ∑' a : ℕ, congruenceUpperDiff N η a b) :=
    (hu.mul_left U_η).of_nonneg_of_le
      (fun b => tsum_nonneg fun a => (hD_le_u a b).1)
      (fun b => (Summable.tsum_le_tsum (fun a => (hD_le_u a b).2) (hD_col b) (hu.mul_right _)).trans_eq
        (tsum_mul_right))
  have hS_row_outer : Summable (fun a : ℕ => ∑' b : ℕ, congruenceUpperSum N η a b) :=
    (hu.mul_right U_η).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => (hS_le_u a b).1)
      (fun a => (Summable.tsum_le_tsum (fun b => (hS_le_u a b).2) (hS_row a) (hu.mul_left _)).trans_eq
        (tsum_mul_left))
  have hS_col_outer : Summable (fun b : ℕ => ∑' a : ℕ, congruenceUpperSum N η a b) :=
    (hu.mul_left U_η).of_nonneg_of_le
      (fun b => tsum_nonneg fun a => (hS_le_u a b).1)
      (fun b => (Summable.tsum_le_tsum (fun a => (hS_le_u a b).2) (hS_col b) (hu.mul_right _)).trans_eq
        (tsum_mul_right))
  have hD_tot : (∑' a : ℕ, ∑' b : ℕ, congruenceUpperDiff N η a b) ≤
      K_η * U_η * (N : ℝ) ^ (-(1 + η / 2)) := by
    calc
      (∑' a : ℕ, ∑' b : ℕ, congruenceUpperDiff N η a b)
        ≤ ∑' a : ℕ, K_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a :=
          Summable.tsum_le_tsum (tsum_congruenceUpperDiff_row_le hN1 hη)
            hD_row_outer (hu.mul_left _)
      _ = K_η * U_η * (N : ℝ) ^ (-(1 + η / 2)) := by
          rw [tsum_mul_left]; dsimp only [U_η]; ring
  have hS_tot : (∑' a : ℕ, ∑' b : ℕ, congruenceUpperSum N η a b) ≤
      K_η * U_η * (N : ℝ) ^ (-(1 + η / 2)) := by
    calc
      (∑' a : ℕ, ∑' b : ℕ, congruenceUpperSum N η a b)
        ≤ ∑' a : ℕ, K_η * (N : ℝ) ^ (-(1 + η / 2)) * mangoldtRealTerm (1 + η) a :=
          Summable.tsum_le_tsum (tsum_congruenceUpperSum_row_le hN1 hη)
            hS_row_outer (hu.mul_left _)
      _ = K_η * U_η * (N : ℝ) ^ (-(1 + η / 2)) := by
          rw [tsum_mul_left]; dsimp only [U_η]; ring
  have hD_rev : (∑' k : ℕ, ∑' m : ℕ, congruenceUpperDiff N η m k) =
      ∑' a : ℕ, ∑' b : ℕ, congruenceUpperDiff N η a b :=
    hD_unc.tsum_comm' hD_row hD_col
  have hS_rev : (∑' k : ℕ, ∑' m : ℕ, congruenceUpperSum N η m k) =
      ∑' a : ℕ, ∑' b : ℕ, congruenceUpperSum N η a b :=
    hS_unc.tsum_comm' hS_row hS_col
  let M_four (k m : ℕ) : ℝ :=
    congruenceUpperDiff N η k m + congruenceUpperDiff N η m k +
      congruenceUpperSum N η k m + congruenceUpperSum N η m k
  have hM_row : ∀ k, Summable (M_four k) := fun k =>
    (((hD_row k).add (hD_col k)).add (hS_row k)).add (hS_col k)
  have hM_outer : Summable (fun k => ∑' m, M_four k m) := by
    have heq : (fun k => ∑' m, M_four k m) = fun k =>
        ((∑' m, congruenceUpperDiff N η k m) + (∑' m, congruenceUpperDiff N η m k)) +
          (∑' m, congruenceUpperSum N η k m) + (∑' m, congruenceUpperSum N η m k) := by
      ext k
      dsimp only [M_four]
      rw [Summable.tsum_add (((hD_row k).add (hD_col k)).add (hS_row k)) (hS_col k),
        Summable.tsum_add ((hD_row k).add (hD_col k)) (hS_row k),
        Summable.tsum_add (hD_row k) (hD_col k)]
    rw [heq]
    exact (((hD_row_outer.add hD_col_outer).add hS_row_outer).add hS_col_outer)
  have hoff_norm_row : ∀ k, Summable (fun m => ‖offDiagonalTerm N s z k m‖) := fun k =>
    (hM_row k).of_nonneg_of_le (fun _ => norm_nonneg _) (hpt k)
  have hoff_norm_outer : Summable (fun k => ‖∑' m, offDiagonalTerm N s z k m‖) :=
    hM_outer.of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
      (norm_tsum_le_tsum_norm (hoff_norm_row k)).trans
        (Summable.tsum_le_tsum (hpt k) (hoff_norm_row k) (hM_row k))
  calc
    ‖∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm N s z k m‖
      ≤ ∑' k : ℕ, ‖∑' m : ℕ, offDiagonalTerm N s z k m‖ :=
        norm_tsum_le_tsum_norm hoff_norm_outer
    _ ≤ ∑' k : ℕ, ∑' m : ℕ, M_four k m :=
        Summable.tsum_le_tsum
          (fun k => (norm_tsum_le_tsum_norm (hoff_norm_row k)).trans
            (Summable.tsum_le_tsum (hpt k) (hoff_norm_row k) (hM_row k)))
          hoff_norm_outer hM_outer
    _ = (∑' k, ∑' m, congruenceUpperDiff N η k m) +
          (∑' k, ∑' m, congruenceUpperDiff N η m k) +
          (∑' k, ∑' m, congruenceUpperSum N η k m) +
          (∑' k, ∑' m, congruenceUpperSum N η m k) := by
        have hrow_eq : ∀ k, (∑' m, M_four k m) =
            ((∑' m, congruenceUpperDiff N η k m) + (∑' m, congruenceUpperDiff N η m k)) +
              (∑' m, congruenceUpperSum N η k m) + (∑' m, congruenceUpperSum N η m k) := by
          intro k
          dsimp only [M_four]
          rw [Summable.tsum_add (((hD_row k).add (hD_col k)).add (hS_row k)) (hS_col k),
            Summable.tsum_add ((hD_row k).add (hD_col k)) (hS_row k),
            Summable.tsum_add (hD_row k) (hD_col k)]
        simp_rw [hrow_eq]
        rw [Summable.tsum_add ((hD_row_outer.add hD_col_outer).add hS_row_outer) hS_col_outer,
          Summable.tsum_add (hD_row_outer.add hD_col_outer) hS_row_outer,
          Summable.tsum_add hD_row_outer hD_col_outer]
    _ ≤ (4 * K_η * U_η) * (N : ℝ) ^ (-(1 + η / 2)) := by
        rw [hD_rev, hS_rev]
        linarith only [hD_tot, hS_tot]

/-! ## Part III: Diagonal single-variable Hadamard three-lines interpolation -/

/-- Holomorphic mildly damped off-diagonal difference
`(characterKernel N s (conj w) - diagonalSeries N (s + w)) / ((1 + s) * (1 + w))`. -/
def mildlyDampedCharDiff (N : ℕ) [NeZero N] (s w : ℂ) : ℂ :=
  (characterKernel N s (conj w) - diagonalSeries N (s + w)) / ((1 + s) * (1 + w))

private lemma one_add_im_le_two_mul_norm {w : ℂ} (hw : 0 ≤ w.re) :
    1 + |w.im| ≤ 2 * ‖1 + w‖ := by
  have hr := Complex.re_le_norm (1 + w)
  have hi := Complex.abs_im_le_norm (1 + w)
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at hr hi
  linarith only [hr, hi, hw]

private lemma one_le_norm_one_add {w : ℂ} (hw : 0 ≤ w.re) :
    1 ≤ ‖1 + w‖ := by
  have hr := Complex.re_le_norm (1 + w)
  simp only [Complex.add_re, Complex.one_re] at hr
  linarith only [hr, hw]

private lemma one_add_ne_zero_of_nonneg {w : ℂ} (hw : 0 ≤ w.re) :
    1 + w ≠ 0 := by
  have h1 := one_le_norm_one_add hw
  intro h0
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma differentiableAt_mildlyDampedCharDiff_diag (n : ℕ) (c₁ c₂ ζ : ℂ)
    (h₁ : stage2StripEdge < (ζ + c₁).re) (h₂ : stage2StripEdge < (ζ + c₂).re) :
    DifferentiableAt ℂ (fun u => mildlyDampedCharDiff (n + 1) (u + c₁) (u + c₂)) ζ := by
  have hpos_edge : (0 : ℝ) < stage2StripEdge := by unfold stage2StripEdge; norm_num
  have hs_pos : 0 < (ζ + c₁).re := hpos_edge.trans h₁
  have hw_pos : 0 < (ζ + c₂).re := hpos_edge.trans h₂
  have hchar_diff : DifferentiableAt ℂ
      (fun u => characterKernel (n + 1) (u + c₁) (conj (u + c₂))) ζ := by
    unfold characterKernel
    apply (differentiableAt_const _).mul
    apply DifferentiableAt.fun_sum
    intro χ hχ
    have hn : χ ≠ 1 := odd_ne_principal (mem_filter.mp hχ).2
    have hd1_base : DifferentiableAt ℂ (characterFeature χ) (ζ + c₁) :=
      (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hn h₁).differentiableAt
    have hd1 : DifferentiableAt ℂ (fun u => characterFeature χ (u + c₁)) ζ :=
      hd1_base.comp (f := fun u : ℂ => u + c₁) ζ
        (differentiableAt_id.fun_add (differentiableAt_const c₁))
    have hd2_base : DifferentiableAt ℂ (fun v => conj (characterFeature χ (conj v))) (ζ + c₂) := by
      have ha := (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hn
        (s := conj (ζ + c₂)) (by simpa using h₂)).differentiableAt
      simpa only [Function.comp_def, Complex.conj_conj] using ha.conj_conj
    have hd2 : DifferentiableAt ℂ (fun u => star (characterFeature χ (conj (u + c₂)))) ζ := by
      simp only [RCLike.star_def]
      exact hd2_base.comp (f := fun u : ℂ => u + c₂) ζ
        (differentiableAt_id.fun_add (differentiableAt_const c₂))
    exact hd1.mul hd2
  have hdiag_diff : DifferentiableAt ℂ
      (fun u => diagonalSeries (n + 1) ((u + c₁) + (u + c₂))) ζ :=
    (diagonalSeries_differentiableAt (n + 1)
      (by rw [Complex.add_re]; exact add_pos hs_pos hw_pos)).comp ζ
      ((differentiableAt_id.add (differentiableAt_const c₁)).add
        (differentiableAt_id.add (differentiableAt_const c₂)))
  have hden_diff : DifferentiableAt ℂ
      (fun u => (1 + (u + c₁)) * (1 + (u + c₂))) ζ :=
    ((differentiableAt_const (1 : ℂ)).add
      (differentiableAt_id.add (differentiableAt_const c₁))).mul
      ((differentiableAt_const (1 : ℂ)).add
        (differentiableAt_id.add (differentiableAt_const c₂)))
  have hden_ne : (1 + (ζ + c₁)) * (1 + (ζ + c₂)) ≠ 0 :=
    mul_ne_zero (one_add_ne_zero_of_nonneg hs_pos.le) (one_add_ne_zero_of_nonneg hw_pos.le)
  exact (hchar_diff.sub hdiag_diff).div hden_diff hden_ne

/-- **Diagonal Hadamard three-lines strip decay:** interpolating `mildlyDampedCharDiff` along
diagonal lines `ζ ↦ (ζ + δ₁ + i t₁, ζ + δ₂ - i t₂)` between `σ₀ > stage2StripEdge` and `1 / 2 + η`
(`0 < η ≤ 1 / 4`) bounds the quadratically damped difference on `[a, b]` by
`C₃(σ₀, η) (1 + log (n + 1))^{2(1 - θ)} (n + 1)^{-θ(1 + η / 2)} quadEdgeDecay t₁ * quadEdgeDecay t₂`
with `θ = (a - σ₀) / (1 / 2 + η - σ₀)`. -/
theorem norm_dampedCharacterDiff_le_three_lines {σ₀ a b η : ℝ}
    (hσ₀ : stage2StripEdge < σ₀) (ha : σ₀ < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (hη : 0 < η) (hη_top : η ≤ 1 / 4) :
    let θ : ℝ := (a - σ₀) / (1 / 2 + η - σ₀)
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {n : ℕ}, 4 ≤ n + 1 →
      ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc a b → σ₂ ∈ Icc a b →
        ∀ t₁ t₂ : ℝ,
          let s := mellinLine σ₁ t₁
          let z := mellinLine σ₂ t₂
          ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ /
              (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
            C₃ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (2 * (1 - θ)) *
              ((n + 1 : ℕ) : ℝ) ^ (-(θ * (1 + η / 2))) *
              quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
  intro θ
  have hσ₀_pos : (0 : ℝ) < σ₀ := lt_trans (by unfold stage2StripEdge; norm_num) hσ₀
  have hσ₀_q : (1 / 4 : ℝ) < σ₀ := lt_trans (by unfold stage2StripEdge; norm_num) hσ₀
  let u_edge : ℝ := 1 / 2 + η
  have hlu : σ₀ < u_edge := by dsimp only [u_edge]; linarith only [ha, hab, hb, hη]
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr ha) (sub_pos.mpr hlu)
  have hθ_lt1 : θ < 1 := (div_lt_one (sub_pos.mpr hlu)).mpr (by dsimp only [u_edge]; linarith only [hab, hb, hη])
  obtain ⟨P₀, hP₀, hchar_bd⟩ := stage2_characterKernel_log_sq_strip_bound hσ₀
  obtain ⟨D₀, hD₀, hdiag_bd⟩ := diagonalSeries_uniform_halfPlane_bound (a := 2 * σ₀) (by positivity)
  obtain ⟨C_R, hCR, hright_bd⟩ := norm_characterKernel_sub_diagonalSeries_le_rpow hη
  let A_L : ℝ := 4 * (P₀ + D₀) + 1
  let B_R : ℝ := C_R + 1
  have hAL_pos : 0 < A_L := by dsimp only [A_L]; positivity
  have hBR_pos : 0 < B_R := by dsimp only [B_R]; positivity
  refine ⟨4 * A_L ^ (1 - θ) * B_R ^ θ, by positivity, ?_⟩
  intro n hN σ₁ σ₂ hσ₁ hσ₂ t₁ t₂
  let δ₁ : ℝ := σ₁ - a
  let δ₂ : ℝ := σ₂ - a
  have hδ₁_nn : 0 ≤ δ₁ := sub_nonneg.mpr hσ₁.1
  have hδ₂_nn : 0 ≤ δ₂ := sub_nonneg.mpr hσ₂.1
  have hδ₁_top : u_edge + δ₁ ≤ 1 := by
    dsimp only [u_edge, δ₁]
    linarith only [hσ₁.2, hb, hη_top, hσ₀_q, ha]
  have hδ₂_top : u_edge + δ₂ ≤ 1 := by
    dsimp only [u_edge, δ₂]
    linarith only [hσ₂.2, hb, hη_top, hσ₀_q, ha]
  let c₁ : ℂ := (δ₁ : ℂ) + (t₁ : ℂ) * I
  let c₂ : ℂ := (δ₂ : ℂ) - (t₂ : ℂ) * I
  let F : ℂ → ℂ := fun ζ => mildlyDampedCharDiff (n + 1) (ζ + c₁) (ζ + c₂)
  let L_N : ℝ := 1 + Real.log ((n + 1 : ℕ) : ℝ)
  have h1_N : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hLN_ge1 : (1 : ℝ) ≤ L_N := by dsimp only [L_N]; linarith only [Real.log_nonneg h1_N]
  have hLN_sq_ge1 : (1 : ℝ) ≤ L_N ^ 2 := by nlinarith only [hLN_ge1]
  -- Pointwise strip bound `‖F ζ‖ ≤ A_L * L_N ^ 2` across the entire closed strip `σ₀ ≤ Re ζ ≤ u_edge`.
  have hstrip_bd : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₀ u_edge,
      ‖F ζ‖ ≤ A_L * L_N ^ 2 := by
    intro ζ hζ
    have hζ_re : ζ.re ∈ Icc σ₀ u_edge := hζ
    have hs_mem : (ζ + c₁).re ∈ Icc σ₀ 1 := by
      simp only [c₁, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
      exact ⟨by linarith only [hζ_re.1, hδ₁_nn], by linarith only [hζ_re.2, hδ₁_top]⟩
    have hw_mem : (conj (ζ + c₂)).re ∈ Icc σ₀ 1 := by
      simp only [c₂, Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]
      exact ⟨by linarith only [hζ_re.1, hδ₂_nn], by linarith only [hζ_re.2, hδ₂_top]⟩
    have hc_le : ‖characterKernel (n + 1) (ζ + c₁) (conj (ζ + c₂))‖ ≤
        P₀ * L_N ^ 2 * (1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|) := by
      have h0 := hchar_bd hN (ζ + c₁) (conj (ζ + c₂)) hs_mem hw_mem
      simp only [Complex.conj_im, abs_neg] at h0
      have hq1 : (1 + |(ζ + c₁).im|) ^ (1 / 4 : ℝ) ≤ 1 + |(ζ + c₁).im| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (ζ + c₁).im])
          (by norm_num)).trans_eq (Real.rpow_one _)
      have hq2 : (1 + |(ζ + c₂).im|) ^ (1 / 4 : ℝ) ≤ 1 + |(ζ + c₂).im| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (ζ + c₂).im])
          (by norm_num)).trans_eq (Real.rpow_one _)
      refine h0.trans ?_
      have hmul := mul_le_mul hq1 hq2 (by positivity) (by positivity)
      calc
        P₀ * L_N ^ 2 * (1 + |(ζ + c₁).im|) ^ (1 / 4 : ℝ) *
            (1 + |(ζ + c₂).im|) ^ (1 / 4 : ℝ)
          = (P₀ * L_N ^ 2) *
              ((1 + |(ζ + c₁).im|) ^ (1 / 4 : ℝ) * (1 + |(ζ + c₂).im|) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (P₀ * L_N ^ 2) * ((1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = P₀ * L_N ^ 2 * (1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|) := by ring
    have hd_le : ‖diagonalSeries (n + 1) ((ζ + c₁) + (ζ + c₂))‖ ≤
        D₀ * L_N ^ 2 * (1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|) := by
      have h0 := hdiag_bd (n + 1) ((ζ + c₁) + (ζ + c₂)) (by
        rw [Complex.add_re]
        have hw_re : (ζ + c₂).re = (conj (ζ + c₂)).re := (Complex.conj_re _).symm
        linarith only [hs_mem.1, hw_mem.1, hw_re])
      have h1 : (1 : ℝ) ≤ L_N ^ 2 * (1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|) := by
        have hi1 : (1 : ℝ) ≤ 1 + |(ζ + c₁).im| := by linarith [abs_nonneg (ζ + c₁).im]
        have hi2 : (1 : ℝ) ≤ 1 + |(ζ + c₂).im| := by linarith [abs_nonneg (ζ + c₂).im]
        have h12 : (1 : ℝ) ≤ L_N ^ 2 * (1 + |(ζ + c₁).im|) := by
          simpa using mul_le_mul hLN_sq_ge1 hi1 zero_le_one (by positivity)
        simpa using mul_le_mul h12 hi2 zero_le_one (by positivity)
      exact h0.trans ((le_mul_of_one_le_right hD₀ h1).trans_eq (by ring))
    have hnum_le :
        ‖characterKernel (n + 1) (ζ + c₁) (conj (ζ + c₂)) -
            diagonalSeries (n + 1) ((ζ + c₁) + (ζ + c₂))‖ ≤
          (P₀ + D₀) * L_N ^ 2 * ((1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|)) :=
      (norm_sub_le _ _).trans ((add_le_add hc_le hd_le).trans_eq (by ring))
    have hden1 := one_add_im_le_two_mul_norm (hσ₀_pos.le.trans hs_mem.1)
    have hw_re_nn : 0 ≤ (ζ + c₂).re := by
      rw [← Complex.conj_re]; exact hσ₀_pos.le.trans hw_mem.1
    have hden2 := one_add_im_le_two_mul_norm hw_re_nn
    have hden_pos : 0 < ‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖ :=
      mul_pos (lt_of_lt_of_le zero_lt_one (one_le_norm_one_add (hσ₀_pos.le.trans hs_mem.1)))
        (lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hw_re_nn))
    dsimp only [F, mildlyDampedCharDiff]
    rw [norm_div, norm_mul]
    rw [div_le_iff₀ hden_pos]
    have hprod_den : (1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|) ≤
        4 * (‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖) := by
      have hm := mul_le_mul hden1 hden2 (by positivity) (by positivity)
      linarith only [hm]
    calc
      ‖characterKernel (n + 1) (ζ + c₁) (conj (ζ + c₂)) -
          diagonalSeries (n + 1) ((ζ + c₁) + (ζ + c₂))‖
        ≤ (P₀ + D₀) * L_N ^ 2 * ((1 + |(ζ + c₁).im|) * (1 + |(ζ + c₂).im|)) := hnum_le
      _ ≤ (P₀ + D₀) * L_N ^ 2 * (4 * (‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖)) :=
          mul_le_mul_of_nonneg_left hprod_den (by positivity)
      _ ≤ (A_L * L_N ^ 2) * (‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖) := by
          dsimp only [A_L]
          have hln_pos : 0 ≤ L_N ^ 2 * (‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖) := by positivity
          nlinarith only [hln_pos]
  -- Right-edge bound `‖F ζ‖ ≤ B_R * (n + 1)^{-(1 + η / 2)}` on `Re ζ = u_edge = 1 / 2 + η`.
  have hright_edge : ∀ ζ ∈ Complex.re ⁻¹' {u_edge},
      ‖F ζ‖ ≤ B_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2)) := by
    intro ζ hζ
    have hζ_re : ζ.re = u_edge := hζ
    have hs_re : 1 / 2 + η ≤ (ζ + c₁).re := by
      simp only [c₁, u_edge, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero] at hζ_re ⊢
      linarith only [hζ_re, hδ₁_nn]
    have hw_re : 1 / 2 + η ≤ (conj (ζ + c₂)).re := by
      simp only [c₂, u_edge, Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero] at hζ_re ⊢
      linarith only [hζ_re, hδ₂_nn]
    have hnum := hright_bd n (ζ + c₁) (conj (ζ + c₂)) hs_re hw_re
    rw [Complex.conj_conj] at hnum
    have hden1 : 1 ≤ ‖1 + (ζ + c₁)‖ := one_le_norm_one_add (by linarith only [hs_re, hη])
    have hw_re' : 0 ≤ (ζ + c₂).re := by rw [← Complex.conj_re]; linarith only [hw_re, hη]
    have hden2 : 1 ≤ ‖1 + (ζ + c₂)‖ := one_le_norm_one_add hw_re'
    have hden_ge1 : 1 ≤ ‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖ := by nlinarith only [hden1, hden2]
    dsimp only [F, mildlyDampedCharDiff]
    rw [norm_div, norm_mul]
    calc
      ‖characterKernel (n + 1) (ζ + c₁) (conj (ζ + c₂)) -
          diagonalSeries (n + 1) ((ζ + c₁) + (ζ + c₂))‖ /
          (‖1 + (ζ + c₁)‖ * ‖1 + (ζ + c₂)‖)
        ≤ ‖characterKernel (n + 1) (ζ + c₁) (conj (ζ + c₂)) -
            diagonalSeries (n + 1) ((ζ + c₁) + (ζ + c₂))‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
      _ = ‖characterKernel (n + 1) (ζ + c₁) (conj (ζ + c₂)) -
            diagonalSeries (n + 1) ((ζ + c₁) + (ζ + c₂))‖ := div_one _
      _ ≤ C_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2)) := hnum
      _ ≤ B_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2)) := by
          dsimp only [B_R]
          have hrp_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2)) := by positivity
          linarith only [hrp_nn]
  -- `DiffContOnCl` and `BddAbove` for `F` on `verticalStrip σ₀ u_edge`.
  have hF_diff_all : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₀ u_edge,
      DifferentiableAt ℂ F ζ := by
    intro ζ hζ
    have hζ_re : σ₀ ≤ ζ.re := hζ.1
    have h₁ : stage2StripEdge < (ζ + c₁).re := by
      simp only [c₁, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
      linarith only [hσ₀, hζ_re, hδ₁_nn]
    have h₂ : stage2StripEdge < (ζ + c₂).re := by
      simp only [c₂, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, sub_zero]
      linarith only [hσ₀, hζ_re, hδ₂_nn]
    exact differentiableAt_mildlyDampedCharDiff_diag n c₁ c₂ ζ h₁ h₂
  have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip σ₀ u_edge) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip σ₀ u_edge :=
    closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hF_dcc : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip σ₀ u_edge) :=
    ⟨fun ζ hζ => (hF_diff_all ζ ⟨hζ.1.le, hζ.2.le⟩).differentiableWithinAt,
     fun ζ hζ => (hF_diff_all ζ (hcl_sub hζ)).continuousAt.continuousWithinAt⟩
  have hF_bdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip σ₀ u_edge) := by
    refine ⟨A_L * L_N ^ 2, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hstrip_bd ζ hζ
  have ha_mem : (a : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₀ u_edge := by
    show ((a : ℂ)).re ∈ Icc σ₀ u_edge
    simp only [Complex.ofReal_re, Set.mem_Icc]
    exact ⟨ha.le, by dsimp only [u_edge]; linarith only [hab, hb, hη]⟩
  have hleft_edge : ∀ ζ ∈ Complex.re ⁻¹' {σ₀}, ‖F ζ‖ ≤ A_L * L_N ^ 2 := fun ζ hζ =>
    hstrip_bd ζ ⟨le_of_eq hζ.symm, (le_of_eq hζ).trans hlu.le⟩
  have hthree := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := F) (z := (a : ℂ)) (a := A_L * L_N ^ 2)
    (b := B_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2)))
    hlu ha_mem hF_dcc hF_bdd hleft_edge hright_edge
  simp only [Complex.ofReal_re] at hthree
  change ‖F (a : ℂ)‖ ≤ (A_L * L_N ^ 2) ^ (1 - θ) *
    (B_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2))) ^ θ at hthree
  -- Identify `F a` with `mildlyDampedCharDiff (n + 1) (mellinLine σ₁ t₁) (conj (mellinLine σ₂ t₂))`.
  have hac₁ : (a : ℂ) + c₁ = mellinLine σ₁ t₁ := by
    dsimp only [c₁, δ₁, mellinLine]; push_cast; ring
  have hac₂ : (a : ℂ) + c₂ = conj (mellinLine σ₂ t₂) := by
    dsimp only [c₂, δ₂, mellinLine]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hFa_eq : F (a : ℂ) =
      (characterKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂) -
        diagonalSeries (n + 1) (mellinLine σ₁ t₁ + conj (mellinLine σ₂ t₂))) /
        ((1 + mellinLine σ₁ t₁) * (1 + conj (mellinLine σ₂ t₂))) := by
    dsimp only [F, mildlyDampedCharDiff]
    rw [hac₁, hac₂, Complex.conj_conj]
  -- Simplify `(A_L * L_N^2)^(1 - θ) * (B_R * N^{-(1 + η/2)})^θ`.
  have hrhs_eq :
      (A_L * L_N ^ 2) ^ (1 - θ) * (B_R * ((n + 1 : ℕ) : ℝ) ^ (-(1 + η / 2))) ^ θ =
        (A_L ^ (1 - θ) * B_R ^ θ) * L_N ^ (2 * (1 - θ)) *
          ((n + 1 : ℕ) : ℝ) ^ (-(θ * (1 + η / 2))) := by
    have hLN_pos : 0 < L_N := zero_lt_one.trans_le hLN_ge1
    have hN_pos : 0 < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le h1_N
    rw [Real.mul_rpow hAL_pos.le (sq_nonneg L_N),
      Real.mul_rpow hBR_pos.le (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_natCast L_N 2, ← Real.rpow_mul hLN_pos.le,
      ← Real.rpow_mul hN_pos.le]
    have hexp1 : ((2 : ℕ) : ℝ) * (1 - θ) = 2 * (1 - θ) := by norm_num
    have hexp2 : -(1 + η / 2) * θ = -(θ * (1 + η / 2)) := by ring
    rw [hexp1, hexp2]
    ring
  rw [hFa_eq, hrhs_eq] at hthree
  -- Restore the second factor `1 / (‖1 + s‖ * ‖1 + conj z‖) ≤ 4 * quadEdgeDecay t₁ * quadEdgeDecay t₂`.
  let s := mellinLine σ₁ t₁
  let z := mellinLine σ₂ t₂
  have hs_re_nn : 0 ≤ s.re := by simp [s, mellinLine]; linarith only [hσ₀_pos, ha, hσ₁.1]
  have hz_re_nn : 0 ≤ (conj z).re := by simp [z, mellinLine]; linarith only [hσ₀_pos, ha, hσ₂.1]
  have hinv1 : ‖1 + s‖⁻¹ ≤ 2 * quadEdgeDecay t₁ := by
    have hden := one_add_im_le_two_mul_norm hs_re_nn
    simp only [s, mellinLine_im] at hden
    have hn_pos : 0 < ‖1 + s‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hs_re_nn)
    rw [quadEdgeDecay, Real.rpow_neg_one, inv_eq_one_div,
      show 2 * (1 + |t₁|)⁻¹ = 2 / (1 + |t₁|) from (div_eq_mul_inv 2 _).symm,
      div_le_div_iff₀ hn_pos (by positivity)]
    linarith only [hden]
  have hinv2 : ‖1 + conj z‖⁻¹ ≤ 2 * quadEdgeDecay t₂ := by
    have hden := one_add_im_le_two_mul_norm hz_re_nn
    simp only [z, Complex.conj_im, mellinLine_im, abs_neg] at hden
    have hn_pos : 0 < ‖1 + conj z‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hz_re_nn)
    rw [quadEdgeDecay, Real.rpow_neg_one, inv_eq_one_div,
      show 2 * (1 + |t₂|)⁻¹ = 2 / (1 + |t₂|) from (div_eq_mul_inv 2 _).symm,
      div_le_div_iff₀ hn_pos (by positivity)]
    linarith only [hden]
  have hsplit_div :
      ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ /
          (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) =
        ‖(characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)) /
          ((1 + s) * (1 + conj z))‖ * ‖1 + s‖⁻¹ * ‖1 + conj z‖⁻¹ := by
    rw [norm_div, norm_mul]
    have hns : ‖1 + s‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hs_re_nn)).ne'
    have hnz : ‖1 + conj z‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hz_re_nn)).ne'
    field_simp [hns, hnz]
  dsimp only
  change ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ /
      (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤ _
  rw [hsplit_div]
  have hqd1_nn : 0 ≤ quadEdgeDecay t₁ := Real.rpow_nonneg (by positivity) _
  calc
    ‖(characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)) /
        ((1 + s) * (1 + conj z))‖ * ‖1 + s‖⁻¹ * ‖1 + conj z‖⁻¹
      ≤ ((A_L ^ (1 - θ) * B_R ^ θ) * L_N ^ (2 * (1 - θ)) *
          ((n + 1 : ℕ) : ℝ) ^ (-(θ * (1 + η / 2)))) *
          (2 * quadEdgeDecay t₁) * (2 * quadEdgeDecay t₂) := by
        have hm1 := mul_le_mul hthree hinv1 (by positivity) (by positivity)
        exact mul_le_mul hm1 hinv2 (by positivity) (mul_nonneg (by positivity) (by positivity))
    _ = (4 * A_L ^ (1 - θ) * B_R ^ θ) * L_N ^ (2 * (1 - θ)) *
          ((n + 1 : ℕ) : ℝ) ^ (-(θ * (1 + η / 2))) *
          quadEdgeDecay t₁ * quadEdgeDecay t₂ := by ring

/-! ## Part IV: Polynomial-decay HS / operator-norm laws and `O_ε(N^ε)` Goldbach error scaling -/

private lemma one_add_log_sq_le_rpow {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 ≤ (1 + 2 / δ) ^ 2 * x ^ δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h1_pow : 1 ≤ x ^ (δ / 2) := Real.one_le_rpow hx (half_pos hδ).le
  have hlog_pow : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (δ / 2))
    linarith only [h1]
  rw [Real.log_rpow hx_pos] at hlog_pow
  have hlog_le : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith only [hlog_pow]
  have hsum : 1 + Real.log x ≤ (1 + 2 / δ) * x ^ (δ / 2) := by
    have hadd := add_le_add h1_pow hlog_le
    linarith only [hadd]
  have hnn : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
  calc
    (1 + Real.log x) ^ 2
      ≤ ((1 + 2 / δ) * x ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
    _ = (1 + 2 / δ) ^ 2 * (x ^ (δ / 2)) ^ (2 : ℕ) := by ring
    _ = (1 + 2 / δ) ^ 2 * x ^ δ := by
        rw [← Real.rpow_natCast (x ^ (δ / 2)) 2, ← Real.rpow_mul hx_pos.le]
        congr 2
        norm_num

private lemma opNorm_le_sqrt_hsNormSq' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}
    (hHS : S.IsHilbertSchmidt) :
    ‖S‖ ≤ Real.sqrt (ContinuousLinearMap.hsNormSq S) := by
  refine S.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : H := ((‖x‖ : ℂ)⁻¹) • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnx.le,
        inv_mul_cancel₀ hnx.ne']
    have hu_le : ‖S u‖ ≤ Real.sqrt (ContinuousLinearMap.hsNormSq S) :=
      Real.le_sqrt_of_sq_le (RHTower.norm_sq_apply_le_hsNormSq hHS hu_norm)
    have hx_eq : x = (‖x‖ : ℂ) • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnx.ne'), one_smul]
    conv_lhs => rw [hx_eq]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnx.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_le hnx.le

/-- **Unconditional polynomial-decay Hilbert–Schmidt law:** on every closed substrip
`[a, b] ⊂ (stage2StripEdge, 1 / 2)`, there exist `δ > 0` and `C_HS ≥ 0` such that
`hsNormSq (unconditionalHardyOperator hN ha hab hb) ≤ C_HS * (n + 1)^{-(2 * δ)}` for all `n + 1 ≥ 4`. -/
theorem hsNormSq_unconditionalHardyOperator_le_rpow_neg {a b : ℝ}
    (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C_HS : ℝ, 0 ≤ C_HS ∧ ∀ (n : ℕ) (hN : 4 ≤ n + 1),
      ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab hb) ≤
        C_HS * ((n + 1 : ℕ) : ℝ) ^ (-(2 * δ)) := by
  let σ₀ : ℝ := (stage2StripEdge + a) / 2
  have hσ₀ : stage2StripEdge < σ₀ := by dsimp only [σ₀]; linarith only [ha]
  have ha' : σ₀ < a := by dsimp only [σ₀]; linarith only [ha]
  let η : ℝ := 1 / 4
  let θ : ℝ := (a - σ₀) / (1 / 2 + η - σ₀)
  have hlu : σ₀ < 1 / 2 + η := by dsimp only [η]; linarith only [ha', hab, hb]
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr ha') (sub_pos.mpr hlu)
  have hθ_lt1 : θ < 1 := (div_lt_one (sub_pos.mpr hlu)).mpr (by dsimp only [η]; linarith only [hab, hb])
  have ha_q : (1 / 4 : ℝ) < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  let α₁ : ℝ := θ * (1 + η / 2)
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁, η]; positivity
  let α₂ : ℝ := 2 * a - 1 / 2
  have hα₂_pos : 0 < α₂ := by dsimp only [α₂]; linarith only [ha_q]
  let δ : ℝ := min (α₁ / 2) α₂
  have hδ_pos : 0 < δ := lt_min (half_pos hα₁_pos) hα₂_pos
  obtain ⟨C₃, hC₃, hthree⟩ := norm_dampedCharacterDiff_le_three_lines hσ₀ ha' hab hb
    (by norm_num : (0 : ℝ) < η) (le_rfl : η ≤ 1 / 4)
  obtain ⟨K₀, hK₀, hbeta⟩ := betaModel_uniform_strip_bound ha_q hab hb
  let B₁ : ℝ := C₃ * (1 + 2 / (α₁ / 2)) ^ 2 + 16 * K₀
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  let I₀ : ℝ := ∫ t : ℝ, quadEdgeDecay t ^ 2
  refine ⟨δ, hδ_pos, 4 * B₁ ^ 2 * I₀ ^ 2, by positivity, ?_⟩
  intro n hN
  have h1_N : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le h1_N
  -- Pointwise decay of `quadBoundaryKernel` on all four strip edges.
  have hpt_edge : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc a b → σ₂ ∈ Icc a b → ∀ t₁ t₂ : ℝ,
      ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ≤
        B₁ * ((n + 1 : ℕ) : ℝ) ^ (-δ) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
    intro σ₁ σ₂ hσ₁ hσ₂ t₁ t₂
    let s := mellinLine σ₁ t₁
    let z := mellinLine σ₂ t₂
    have hd_diff := hthree hN hσ₁ hσ₂ t₁ t₂
    change ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ /
        (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
      C₃ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (2 * (1 - θ)) *
        ((n + 1 : ℕ) : ℝ) ^ (-α₁) * quadEdgeDecay t₁ * quadEdgeDecay t₂ at hd_diff
    have hlog_le : (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (2 * (1 - θ)) ≤
        (1 + 2 / (α₁ / 2)) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (α₁ / 2) := by
      have hle_sq : (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (2 * (1 - θ)) ≤
          (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [Real.log_nonneg h1_N])
          (by linarith only [hθ_pos])
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle_sq
      exact hle_sq.trans (one_add_log_sq_le_rpow (half_pos hα₁_pos) h1_N)
    have hpow_α₁ : ((n + 1 : ℕ) : ℝ) ^ (α₁ / 2) * ((n + 1 : ℕ) : ℝ) ^ (-α₁) ≤
        ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hN_pos, show α₁ / 2 + -α₁ = -(α₁ / 2) by ring]
      exact Real.rpow_le_rpow_of_exponent_le h1_N (neg_le_neg (min_le_left _ _))
    have hpart1 :
        ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ /
            (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
          C₃ * (1 + 2 / (α₁ / 2)) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-δ) *
            quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
      refine hd_diff.trans ?_
      have hqd_nn : 0 ≤ quadEdgeDecay t₁ * quadEdgeDecay t₂ :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      calc
        C₃ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (2 * (1 - θ)) *
            ((n + 1 : ℕ) : ℝ) ^ (-α₁) * quadEdgeDecay t₁ * quadEdgeDecay t₂
          ≤ C₃ * ((1 + 2 / (α₁ / 2)) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (α₁ / 2)) *
              ((n + 1 : ℕ) : ℝ) ^ (-α₁) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
            have hm := mul_le_mul_of_nonneg_left hlog_le hC₃
            have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hN_pos.le (-α₁))
            have hm3 := mul_le_mul_of_nonneg_right hm2 hqd_nn
            linarith only [hm3]
        _ = (C₃ * (1 + 2 / (α₁ / 2)) ^ 2 * (quadEdgeDecay t₁ * quadEdgeDecay t₂)) *
              (((n + 1 : ℕ) : ℝ) ^ (α₁ / 2) * ((n + 1 : ℕ) : ℝ) ^ (-α₁)) := by ring
        _ ≤ (C₃ * (1 + 2 / (α₁ / 2)) ^ 2 * (quadEdgeDecay t₁ * quadEdgeDecay t₂)) *
              ((n + 1 : ℕ) : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_left hpow_α₁ (by positivity)
        _ = C₃ * (1 + 2 / (α₁ / 2)) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-δ) *
              quadEdgeDecay t₁ * quadEdgeDecay t₂ := by ring
    -- Beta-model contribution.
    have hb0 := hbeta hN s (conj z) (by simpa [s, mellinLine] using hσ₁)
      (by simpa [z, mellinLine] using hσ₂)
    simp only [s, z, Complex.conj_im, mellinLine_im, abs_neg] at hb0
    have hpow_α₂ : ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
      have heq : (1 / 2 : ℝ) - 2 * a = -α₂ := by dsimp only [α₂]; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le h1_N (neg_le_neg (min_le_right _ _))
    have hh_den : ∀ w : ℂ, 0 ≤ w.re → (1 + |w.im|) / ‖1 + w‖ ^ 2 ≤ 4 * quadEdgeDecay w.im := by
      intro w hw
      have hv : 0 < 1 + |w.im| := by positivity
      have hden := one_add_im_le_two_mul_norm hw
      have hnp : 0 < ‖1 + w‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hw)
      have hsq : (1 + |w.im|) ^ 2 ≤ 4 * ‖1 + w‖ ^ 2 := by
        have := pow_le_pow_left₀ hv.le hden 2; linarith only [this]
      rw [quadEdgeDecay, Real.rpow_neg_one,
        show 4 * (1 + |w.im|)⁻¹ = 4 / (1 + |w.im|) from (div_eq_mul_inv 4 _).symm,
        div_le_div_iff₀ (sq_pos_of_pos hnp) hv]
      linarith only [hsq]
    have ha0_nn : 0 ≤ a := by linarith only [ha_q]
    have hd1 := hh_den s (by simp [s, mellinLine]; linarith only [ha0_nn, hσ₁.1])
    have hd2 := hh_den (conj z) (by simp [z, mellinLine]; linarith only [ha0_nn, hσ₂.1])
    simp only [s, z, Complex.conj_im, mellinLine_im, abs_neg] at hd1 hd2
    have hqd_neg : quadEdgeDecay (-t₂) = quadEdgeDecay t₂ := by simp [quadEdgeDecay]
    rw [hqd_neg] at hd2
    have hpart2 :
        ‖betaModel (n + 1) s (conj z)‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
          16 * K₀ * ((n + 1 : ℕ) : ℝ) ^ (-δ) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
      calc
        ‖betaModel (n + 1) s (conj z)‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2)
          ≤ (K₀ * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) * (1 + |t₁|) * (1 + |t₂|)) /
              (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) :=
            div_le_div_of_nonneg_right hb0 (by positivity)
        _ = K₀ * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) *
              ((1 + |t₁|) / ‖1 + s‖ ^ 2) * ((1 + |t₂|) / ‖1 + conj z‖ ^ 2) := by ring
        _ ≤ K₀ * ((n + 1 : ℕ) : ℝ) ^ (-δ) * (4 * quadEdgeDecay t₁) * (4 * quadEdgeDecay t₂) := by
            have hm0 : K₀ * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) ≤
                K₀ * ((n + 1 : ℕ) : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left hpow_α₂ hK₀
            have hm1 := mul_le_mul hm0 hd1 (by positivity) (by positivity)
            exact mul_le_mul hm1 hd2 (by positivity)
              (mul_nonneg (by positivity) (mul_nonneg zero_le_four (Real.rpow_nonneg (by positivity) _)))
        _ = 16 * K₀ * ((n + 1 : ℕ) : ℝ) ^ (-δ) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by ring
    rw [quadBoundaryKernel, norm_div, norm_mul, norm_pow, norm_pow]
    have htri : ‖residualKernel (n + 1) s z‖ ≤
        ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ +
          ‖betaModel (n + 1) s (conj z)‖ := norm_sub_le _ _
    have hdiv_tri :
        ‖residualKernel (n + 1) s z‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
          ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ /
            (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) +
          ‖betaModel (n + 1) s (conj z)‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri (by positivity)
    refine (hdiv_tri.trans (add_le_add hpart1 hpart2)).trans_eq ?_
    dsimp only [B₁]
    ring
  -- Integrate over all four boundary edges.
  rw [hsNormSq_unconditionalHardyOperator_eq_four_edge_integral hN ha hab hb]
  let P_N : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-δ)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => sq_nonneg _
  have hedge : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc a b → σ₂ ∈ Icc a b →
      (∫ t₁ : ℝ, ∫ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) ≤
      B₁ ^ 2 * P_N ^ 2 * I₀ ^ 2 := by
    intro σ₁ σ₂ hσ₁ hσ₂
    have hsq_pt : ∀ t₁ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2 ≤
          (B₁ ^ 2 * P_N ^ 2 * quadEdgeDecay t₁ ^ 2) * quadEdgeDecay t₂ ^ 2 := fun t₁ t₂ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hpt_edge hσ₁ hσ₂ t₁ t₂) 2).trans_eq
        (by dsimp only [P_N]; ring)
    have hinner : ∀ t₁ : ℝ,
        (∫ t₂ : ℝ, ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) ≤
          (B₁ ^ 2 * P_N ^ 2 * I₀) * quadEdgeDecay t₁ ^ 2 := by
      intro t₁
      have hcont₂ : Continuous (fun t₂ : ℝ =>
          ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) := by
        apply continuous_iff_continuousAt.mpr
        intro t₂
        have hs_m : (mellinLine σ₁ t₁).re ∈ Ioo stage2StripEdge (3 / 2) := by
          simp only [mellinLine_re]; exact ⟨ha.trans_le hσ₁.1, by linarith only [hσ₁.2, hb]⟩
        have hz_m : (mellinLine σ₂ t₂).re ∈ Ioo stage2StripEdge (3 / 2) := by
          simp only [mellinLine_re]; exact ⟨ha.trans_le hσ₂.1, by linarith only [hσ₂.2, hb]⟩
        exact (((stage2_quadBoundaryKernel_continuousAt stage2DirichletZeroFree_unconditional
          hs_m hz_m).comp
          (continuousAt_const.prodMk (mellinLine_continuous σ₂).continuousAt)).norm.pow 2)
      have hint₂ : Integrable (fun t₂ : ℝ =>
          ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) := by
        apply (quadEdgeDecay_sq_line_integrable.const_mul
          (B₁ ^ 2 * P_N ^ 2 * quadEdgeDecay t₁ ^ 2)).mono' hcont₂.aestronglyMeasurable
        filter_upwards with t₂
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hsq_pt t₁ t₂
      have h1 := integral_mono hint₂
        (quadEdgeDecay_sq_line_integrable.const_mul (B₁ ^ 2 * P_N ^ 2 * quadEdgeDecay t₁ ^ 2))
        (hsq_pt t₁)
      rw [integral_const_mul] at h1
      exact h1.trans_eq (by dsimp only [I₀]; ring)
    have houter := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (quadEdgeDecay_sq_line_integrable.const_mul (B₁ ^ 2 * P_N ^ 2 * I₀))
      (Eventually.of_forall hinner)
    rw [integral_const_mul] at houter
    exact houter.trans_eq (by dsimp only [I₀]; ring)
  have ha_m : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_m : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h1 := hedge ha_m ha_m
  have h2 := hedge ha_m hb_m
  have h3 := hedge hb_m ha_m
  have h4 := hedge hb_m hb_m
  have hPN_sq : P_N ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-(2 * δ)) := by
    dsimp only [P_N]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  rw [hPN_sq] at h1 h2 h3 h4
  linarith only [h1, h2, h3, h4]

/-- **Unconditional polynomial-decay operator-norm law** for `unconditionalHardyOperator` across
every closed substrip `[a, b] ⊂ (stage2StripEdge, 1 / 2)`. -/
theorem norm_unconditionalHardyOperator_le_rpow_neg {a b : ℝ}
    (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ (n : ℕ) (hN : 4 ≤ n + 1),
      ‖unconditionalHardyOperator hN ha hab hb‖ ≤
        C_op * ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
  obtain ⟨δ, hδ, C_HS, hCHS, hbound⟩ := hsNormSq_unconditionalHardyOperator_le_rpow_neg ha hab hb
  refine ⟨δ, hδ, Real.sqrt C_HS, Real.sqrt_nonneg _, ?_⟩
  intro n hN
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h1 := opNorm_le_sqrt_hsNormSq' (unconditionalHardyOperator_hilbertSchmidt hN ha hab hb)
  have h2 := Real.sqrt_le_sqrt (hbound n hN)
  have hsq : ((n + 1 : ℕ) : ℝ) ^ (-(2 * δ)) = (((n + 1 : ℕ) : ℝ) ^ (-δ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  rw [hsq, Real.sqrt_mul hCHS, Real.sqrt_sq (Real.rpow_nonneg hN_pos.le _)] at h2
  exact h1.trans h2

private lemma prod_oddFactors_le_self' {N : ℕ} (hN : 1 ≤ N) :
    (∏ p ∈ oddFactors N, (p : ℝ)) ≤ (N : ℝ) := by
  have hsub : oddFactors N ⊆ N.primeFactors := Finset.filter_subset _ _
  have hprod_le : (∏ p ∈ oddFactors N, p) ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hdvd : (∏ p ∈ N.primeFactors, p) ≤ N :=
    Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hnat : (∏ p ∈ oddFactors N, p) ≤ N := hprod_le.trans hdvd
  simpa only [Nat.cast_prod] using (show ((∏ p ∈ oddFactors N, p : ℕ) : ℝ) ≤ (N : ℝ) by
    exact_mod_cast hnat)

/-- **Sub-polynomial singular-series bound (`O_ε(N^ε)` for every `ε > 0`):** splitting odd prime
divisors of `N` at `⌈exp(1 / ε)⌉` bounds `singularSeries N ≤ C(ε) N^ε` for all `N ≥ 1`. -/
theorem singularSeries_le_rpow_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ss : ℝ, 0 < C_ss ∧ ∀ {N : ℕ}, 1 ≤ N →
      singularSeries N ≤ C_ss * (N : ℝ) ^ ε := by
  let P₀ : ℕ := Nat.ceil (Real.exp (1 / ε)) + 3
  refine ⟨2 * twinPrimeConstant * (2 : ℝ) ^ P₀,
    by have := twinPrimeConstant_pos; positivity, ?_⟩
  intro N hN
  let S_small := (oddFactors N).filter (· < P₀)
  let S_large := (oddFactors N).filter (fun p => ¬ (p < P₀))
  have hterm_le_two : ∀ p ∈ oddFactors N, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hp2 : 2 < p := (mem_filter.mp hp).2
      exact_mod_cast (show 3 ≤ p by omega)
    rw [div_le_iff₀ (by linarith only [hp3])]
    linarith only [hp3]
  have hterm_nn : ∀ p ∈ oddFactors N, 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith only [hp2]) (by linarith only [hp2])
  have hsmall_le : (∏ p ∈ S_small, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (2 : ℝ) ^ P₀ := by
    have hcard : S_small.card ≤ P₀ := by
      have hsub : S_small ⊆ Finset.range P₀ := fun p hp =>
        Finset.mem_range.mpr (mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
    calc
      (∏ p ∈ S_small, ((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ ∏ _p ∈ S_small, (2 : ℝ) :=
          Finset.prod_le_prod (fun p hp => hterm_nn p (mem_filter.mp hp).1)
            (fun p hp => hterm_le_two p (mem_filter.mp hp).1)
      _ = (2 : ℝ) ^ S_small.card := by simp
      _ ≤ (2 : ℝ) ^ P₀ := pow_le_pow_right₀ (by norm_num) hcard
  have hlarge_le : (∏ p ∈ S_large, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (N : ℝ) ^ ε := by
    have hpt_large : ∀ p ∈ S_large, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ ε := by
      intro p hp
      obtain ⟨hmem, hge⟩ := mem_filter.mp hp
      have hp_ge_exp : Real.exp (1 / ε) ≤ (p : ℝ) := by
        have hnat : Nat.ceil (Real.exp (1 / ε)) ≤ p := by
          have : P₀ ≤ p := not_lt.mp hge
          dsimp only [P₀] at this
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hp_pos : 0 < (p : ℝ) := (Real.exp_pos _).trans_le hp_ge_exp
      have hlog_ge : 1 / ε ≤ Real.log (p : ℝ) := by
        rw [← Real.log_exp (1 / ε)]
        exact Real.log_le_log (Real.exp_pos _) hp_ge_exp
      have hmul_ge : 1 ≤ ε * Real.log (p : ℝ) := by
        have := (div_le_iff₀ hε).mp hlog_ge
        linarith only [this]
      have htwo_le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) ε]
        have hexp := Real.add_one_le_exp (ε * Real.log (p : ℝ))
        linarith only [hmul_ge, hexp]
      exact (hterm_le_two p hmem).trans htwo_le
    have hprod_p : (∏ p ∈ S_large, (p : ℝ)) ≤ (N : ℝ) := by
      have hnat : (∏ p ∈ S_large, p) ≤ ∏ p ∈ oddFactors N, p :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ => by have := (mem_filter.mp hp).2; omega)
      have hreal : (∏ p ∈ S_large, (p : ℝ)) ≤ ∏ p ∈ oddFactors N, (p : ℝ) := by
        simpa only [Nat.cast_prod] using
          (show ((∏ p ∈ S_large, p : ℕ) : ℝ) ≤ ((∏ p ∈ oddFactors N, p : ℕ) : ℝ) by
            exact_mod_cast hnat)
      exact hreal.trans (prod_oddFactors_le_self' hN)
    calc
      (∏ p ∈ S_large, ((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ ∏ p ∈ S_large, (p : ℝ) ^ ε :=
          Finset.prod_le_prod (fun p hp => hterm_nn p (mem_filter.mp hp).1) hpt_large
      _ = (∏ p ∈ S_large, (p : ℝ)) ^ ε := by
          have hfin_rpow : ∀ T : Finset ℕ,
              (∏ p ∈ T, (p : ℝ) ^ ε) = (∏ p ∈ T, (p : ℝ)) ^ ε := by
            intro T
            induction T using Finset.cons_induction with
            | empty => simp
            | cons p T hp ih =>
                rw [Finset.prod_cons, Finset.prod_cons, ih,
                  ← Real.mul_rpow (Nat.cast_nonneg p)
                    (Finset.prod_nonneg fun q _ => Nat.cast_nonneg q)]
          exact hfin_rpow S_large
      _ ≤ (N : ℝ) ^ ε :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hprod_p hε.le
  unfold singularSeries
  rw [← Finset.prod_filter_mul_prod_filter_not (oddFactors N) (· < P₀)]
  calc
    2 * twinPrimeConstant *
        ((∏ p ∈ S_small, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ S_large, ((p : ℝ) - 1) / ((p : ℝ) - 2)))
      ≤ 2 * twinPrimeConstant * ((2 : ℝ) ^ P₀ * (N : ℝ) ^ ε) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two twinPrimeConstant_pos.le)
        exact mul_le_mul hsmall_le hlarge_le
          (Finset.prod_nonneg fun p hp => hterm_nn p (mem_filter.mp hp).1) (by positivity)
    _ = (2 * twinPrimeConstant * (2 : ℝ) ^ P₀) * (N : ℝ) ^ ε := by ring

/-- **Unconditional sub-polynomial `O_{φ, ε}(N^ε)` Goldbach error bound via the Stage-2 Hardy
operator:** for every smooth central weight `φ : TestWeight` and every `ε > 0`, choosing
`[a, b] ⊂ (stage2StripEdge, 1 / 2)` sufficiently close to `1 / 2` eliminates the fixed-abscissa
`N^{2a}` polynomial factor up to `N^ε`. -/
theorem unconditional_goldbach_error_le_rpow_eps (φ : TestWeight) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), 4 ≤ k + 2 →
      |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤
        C * ((k + 2 : ℕ) : ℝ) ^ ε := by
  let σ₀ : ℝ := 3 / 8
  have hσ₀ : stage2StripEdge < σ₀ := by unfold stage2StripEdge; dsimp only [σ₀]; norm_num
  let η : ℝ := min (1 / 4) (ε / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_top : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : η ≤ ε / 16 := min_le_right _ _
  let δ_a : ℝ := min (1 / 16) (ε / 32)
  have hδa_pos : 0 < δ_a := lt_min (by norm_num) (by positivity)
  have hδa_le16 : δ_a ≤ 1 / 16 := min_le_left _ _
  have hδa_eps : δ_a ≤ ε / 32 := min_le_right _ _
  let a : ℝ := 1 / 2 - δ_a
  let b : ℝ := 1 / 2 - δ_a / 2
  have ha_σ₀ : σ₀ < a := by dsimp only [σ₀, a]; linarith only [hδa_le16]
  have ha_edge : stage2StripEdge < a := hσ₀.trans ha_σ₀
  have hab : a < b := by dsimp only [a, b]; linarith only [hδa_pos]
  have hb : b < 1 / 2 := by dsimp only [b]; linarith only [hδa_pos]
  let θ : ℝ := (a - σ₀) / (1 / 2 + η - σ₀)
  have hlu : σ₀ < 1 / 2 + η := by dsimp only [σ₀]; linarith only [hη_pos]
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr ha_σ₀) (sub_pos.mpr hlu)
  have h1_sub_θ : 1 - θ ≤ 3 * ε / 4 := by
    have hsub_eq : 1 - θ = (η + δ_a) / (1 / 8 + η) := by
      dsimp only [θ, a, σ₀]
      have hden_ne : (1 / 8 + η : ℝ) ≠ 0 := by linarith only [hη_pos]
      have hden_eq : (1 / 2 + η - 3 / 8 : ℝ) = 1 / 8 + η := by ring
      rw [hden_eq]
      field_simp [hden_ne]
      ring
    rw [hsub_eq]
    have hden_ge : (1 / 8 : ℝ) ≤ 1 / 8 + η := by linarith only [hη_pos]
    calc
      (η + δ_a) / (1 / 8 + η)
        ≤ (η + δ_a) / (1 / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = 8 * (η + δ_a) := by ring
      _ ≤ 3 * ε / 4 := by linarith only [hη_eps, hδa_eps]
  have hexp_char : 2 * a - θ * (1 + η / 2) ≤ 3 * ε / 4 := by
    have h2a_le1 : 2 * a ≤ 1 := by dsimp only [a]; linarith only [hδa_pos]
    have hθ_mul : θ ≤ θ * (1 + η / 2) :=
      le_mul_of_one_le_right hθ_pos.le (by linarith only [hη_pos])
    linarith only [h2a_le1, hθ_mul, h1_sub_θ]
  -- Combine `norm_dampedCharacterDiff_le_three_lines` with refined `singularSeries N * N^{-2a}` Beta bound.
  obtain ⟨C_err, hCerr, herr⟩ := unconditional_goldbach_error_le_hardyOperator φ ha_edge hab hb
  obtain ⟨C₃, hC₃, hthree⟩ := norm_dampedCharacterDiff_le_three_lines hσ₀ ha_σ₀ hab.le hb hη_pos hη_top
  have ha0 : 0 < a := lt_trans (by norm_num : (0 : ℝ) < 3 / 8) ha_σ₀
  obtain ⟨E, hE, he⟩ := densityEuler_norm_bound (a := 2 * a) (by positivity)
  obtain ⟨G, hG, hg⟩ := signedBetaGammaFactor_strip_bound_lt_half hb
  obtain ⟨Z, hZ, hzeta⟩ := modelZeta_strip_bound_lt_half ha0 hab.le hb
  obtain ⟨C_ss, hCss_pos, hss_eps⟩ := singularSeries_le_rpow_eps (ε := ε) hε
  let K₁ : ℝ := 4 * E * Z * G ^ 2 * C_ss
  let B_ε : ℝ := C₃ * (1 + 2 / (ε / 4)) ^ 2 + 16 * K₁
  have hBε_nn : 0 ≤ B_ε := by dsimp only [B_ε, K₁]; positivity
  let I₀ : ℝ := ∫ t : ℝ, quadEdgeDecay t ^ 2
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C_err * (2 * B_ε * I₀), by positivity, ?_⟩
  intro k hN
  let N : ℕ := k + 2
  have hN4 : 4 ≤ (k + 1) + 1 := hN
  have h1_N : (1 : ℝ) ≤ (N : ℝ) := by dsimp only [N]; exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le h1_N
  -- Bound `quadBoundaryKernel N` on `[a, b]` by `B_ε * N^{ε - 2a} * quadEdgeDecay t₁ * quadEdgeDecay t₂`.
  have hpt_edge : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc a b → σ₂ ∈ Icc a b → ∀ t₁ t₂ : ℝ,
      ‖quadBoundaryKernel ((k + 1) + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ≤
        B_ε * (N : ℝ) ^ (ε - 2 * a) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
    intro σ₁ σ₂ hσ₁ hσ₂ t₁ t₂
    let s := mellinLine σ₁ t₁
    let z := mellinLine σ₂ t₂
    have hd_diff := hthree hN4 hσ₁ hσ₂ t₁ t₂
    change ‖characterKernel N s z - diagonalSeries N (s + conj z)‖ /
        (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
      C₃ * (1 + Real.log (N : ℝ)) ^ (2 * (1 - θ)) *
        (N : ℝ) ^ (-(θ * (1 + η / 2))) * quadEdgeDecay t₁ * quadEdgeDecay t₂ at hd_diff
    have hlog_le : (1 + Real.log (N : ℝ)) ^ (2 * (1 - θ)) ≤
        (1 + 2 / (ε / 4)) ^ 2 * (N : ℝ) ^ (ε / 4) := by
      have hle_sq : (1 + Real.log (N : ℝ)) ^ (2 * (1 - θ)) ≤ (1 + Real.log (N : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [Real.log_nonneg h1_N])
          (by linarith only [hθ_pos])
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle_sq
      exact hle_sq.trans (one_add_log_sq_le_rpow (by positivity : 0 < ε / 4) h1_N)
    have hpow1 : (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (-(θ * (1 + η / 2))) ≤ (N : ℝ) ^ (ε - 2 * a) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1_N (by linarith only [hexp_char])
    have hpart1 :
        ‖characterKernel N s z - diagonalSeries N (s + conj z)‖ /
            (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
          C₃ * (1 + 2 / (ε / 4)) ^ 2 * (N : ℝ) ^ (ε - 2 * a) *
            quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
      refine hd_diff.trans ?_
      have hqd_nn : 0 ≤ quadEdgeDecay t₁ * quadEdgeDecay t₂ :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      calc
        C₃ * (1 + Real.log (N : ℝ)) ^ (2 * (1 - θ)) *
            (N : ℝ) ^ (-(θ * (1 + η / 2))) * quadEdgeDecay t₁ * quadEdgeDecay t₂
          ≤ C₃ * ((1 + 2 / (ε / 4)) ^ 2 * (N : ℝ) ^ (ε / 4)) *
              (N : ℝ) ^ (-(θ * (1 + η / 2))) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
            have hm := mul_le_mul_of_nonneg_left hlog_le hC₃
            have hm2 := mul_le_mul_of_nonneg_right hm
              (Real.rpow_nonneg hN_pos.le (-(θ * (1 + η / 2))))
            have hm3 := mul_le_mul_of_nonneg_right hm2 hqd_nn
            linarith only [hm3]
        _ = (C₃ * (1 + 2 / (ε / 4)) ^ 2 * (quadEdgeDecay t₁ * quadEdgeDecay t₂)) *
              ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (-(θ * (1 + η / 2)))) := by ring
        _ ≤ (C₃ * (1 + 2 / (ε / 4)) ^ 2 * (quadEdgeDecay t₁ * quadEdgeDecay t₂)) *
              (N : ℝ) ^ (ε - 2 * a) :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = C₃ * (1 + 2 / (ε / 4)) ^ 2 * (N : ℝ) ^ (ε - 2 * a) *
              quadEdgeDecay t₁ * quadEdgeDecay t₂ := by ring
    -- Refined `betaModel` bound using `singularSeries N ≤ C_ss * N^ε`.
    have hlo : 2 * a ≤ (s + conj z).re := by
      simp only [s, z, Complex.add_re, Complex.conj_re, mellinLine_re]
      linarith only [hσ₁.1, hσ₂.1]
    have hhi : (s + conj z).re ≤ 2 * b := by
      simp only [s, z, Complex.add_re, Complex.conj_re, mellinLine_re]
      linarith only [hσ₁.2, hσ₂.2]
    have hn4 : (4 : ℝ) ≤ (N : ℝ) := by dsimp only [N]; exact_mod_cast hN
    have hpi_pow : ‖((Real.pi / (N : ℝ) : ℝ) : ℂ) ^ (s + conj z)‖ ≤ 4 * (N : ℝ) ^ (-(2 * a)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hN_pos)]
      have hpi_le : Real.pi / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (Real.pi_lt_four.le.trans hn4)
      have hmono := Real.rpow_le_rpow_of_exponent_ge (div_pos Real.pi_pos hN_pos) hpi_le hlo
      have hrhs : (Real.pi / (N : ℝ)) ^ (2 * a) ≤ 4 * (N : ℝ) ^ (-(2 * a)) := by
        rw [Real.div_rpow Real.pi_pos.le hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
        have h1_pi : (1 : ℝ) ≤ Real.pi := by linarith only [Real.two_le_pi]
        have hpp : Real.pi ^ (2 * a) ≤ 4 :=
          ((Real.rpow_le_rpow_of_exponent_le h1_pi (by linarith only [hab, hb])).trans_eq
            (Real.rpow_one _)).trans Real.pi_lt_four.le
        exact mul_le_mul_of_nonneg_right hpp (Real.rpow_nonneg hN_pos.le _)
      exact hmono.trans hrhs
    have hZ' : ‖riemannZeta (1 - (s + conj z))‖ ≤ Z * ((1 + |t₁|) * (1 + |t₂|)) := by
      have hab_im : 1 + |(s + conj z).im| ≤ (1 + |t₁|) * (1 + |t₂|) := by
        simp only [s, z, Complex.add_im, Complex.conj_im, mellinLine_im]
        have htri_im := abs_add_le t₁ (-t₂)
        rw [abs_neg] at htri_im
        linarith only [htri_im, mul_nonneg (abs_nonneg t₁) (abs_nonneg t₂)]
      have hh : (1 + |(s + conj z).im|) ^ (2 * b) ≤ ((1 + |t₁|) * (1 + |t₂|)) ^ (2 * b) :=
        Real.rpow_le_rpow (by positivity) hab_im (by linarith only [ha0, hab])
      rw [Real.mul_rpow (by positivity) (by positivity)] at hh
      have ht1 : (1 + |t₁|) ^ (2 * b) ≤ 1 + |t₁| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₁])
          (by linarith only [hb])).trans_eq (Real.rpow_one _)
      have ht2 : (1 + |t₂|) ^ (2 * b) ≤ 1 + |t₂| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₂])
          (by linarith only [hb])).trans_eq (Real.rpow_one _)
      exact (hzeta (s + conj z) hlo hhi).trans
        ((mul_le_mul_of_nonneg_left hh hZ).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul ht1 ht2 (by positivity) (by positivity)) hZ))
    have hbeta_pt : ‖betaModel N s (conj z)‖ ≤
        K₁ * (N : ℝ) ^ (ε - 2 * a) * (1 + |t₁|) * (1 + |t₂|) := by
      simp only [betaModel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (singularSeries_pos _)]
      have hss_le := hss_eps (N := N) (by dsimp only [N]; omega)
      have hS_pos : 0 ≤ singularSeries N := (singularSeries_pos N).le
      have hrp_eq : (N : ℝ) ^ ε * (N : ℝ) ^ (-(2 * a)) = (N : ℝ) ^ (ε - 2 * a) := by
        rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
      calc
        singularSeries N * ‖((Real.pi / (N : ℝ) : ℝ) : ℂ) ^ (s + conj z)‖ *
            ‖densityEuler N (s + conj z)‖ * ‖riemannZeta (1 - (s + conj z))‖ *
            ‖signedBetaGammaFactor s‖ * ‖signedBetaGammaFactor (conj z)‖
          ≤ (C_ss * (N : ℝ) ^ ε) * (4 * (N : ℝ) ^ (-(2 * a))) * E *
              (Z * ((1 + |t₁|) * (1 + |t₂|))) * G * G := by
            gcongr
            · exact he N _ hlo
            · exact hg s (by simp [s, mellinLine]; linarith only [ha0, hσ₁.1])
                (by simp [s, mellinLine]; exact hσ₁.2)
            · exact hg (conj z) (by simp [z, mellinLine]; linarith only [ha0, hσ₂.1])
                (by simp [z, mellinLine]; exact hσ₂.2)
        _ = (4 * E * Z * G ^ 2 * C_ss) * ((N : ℝ) ^ ε * (N : ℝ) ^ (-(2 * a))) *
              (1 + |t₁|) * (1 + |t₂|) := by ring
        _ = K₁ * (N : ℝ) ^ (ε - 2 * a) * (1 + |t₁|) * (1 + |t₂|) := by
            rw [hrp_eq]
    have hh_den : ∀ w : ℂ, 0 ≤ w.re → (1 + |w.im|) / ‖1 + w‖ ^ 2 ≤ 4 * quadEdgeDecay w.im := by
      intro w hw
      have hv : 0 < 1 + |w.im| := by positivity
      have hden := one_add_im_le_two_mul_norm hw
      have hnp : 0 < ‖1 + w‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_one_add hw)
      have hsq : (1 + |w.im|) ^ 2 ≤ 4 * ‖1 + w‖ ^ 2 := by
        have := pow_le_pow_left₀ hv.le hden 2; linarith only [this]
      rw [quadEdgeDecay, Real.rpow_neg_one,
        show 4 * (1 + |w.im|)⁻¹ = 4 / (1 + |w.im|) from (div_eq_mul_inv 4 _).symm,
        div_le_div_iff₀ (sq_pos_of_pos hnp) hv]
      linarith only [hsq]
    have hd1 := hh_den s (by simp [s, mellinLine]; linarith only [ha0, hσ₁.1])
    have hd2 := hh_den (conj z) (by simp [z, mellinLine]; linarith only [ha0, hσ₂.1])
    simp only [s, z, Complex.conj_im, mellinLine_im, abs_neg] at hd1 hd2
    have hqd_neg : quadEdgeDecay (-t₂) = quadEdgeDecay t₂ := by simp [quadEdgeDecay]
    rw [hqd_neg] at hd2
    have hK₁_nn : 0 ≤ K₁ * (N : ℝ) ^ (ε - 2 * a) := by dsimp only [K₁]; positivity
    have hpart2 :
        ‖betaModel N s (conj z)‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
          16 * K₁ * (N : ℝ) ^ (ε - 2 * a) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by
      calc
        ‖betaModel N s (conj z)‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2)
          ≤ (K₁ * (N : ℝ) ^ (ε - 2 * a) * (1 + |t₁|) * (1 + |t₂|)) /
              (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) :=
            div_le_div_of_nonneg_right hbeta_pt (by positivity)
        _ = (K₁ * (N : ℝ) ^ (ε - 2 * a)) *
              ((1 + |t₁|) / ‖1 + s‖ ^ 2) * ((1 + |t₂|) / ‖1 + conj z‖ ^ 2) := by ring
        _ ≤ (K₁ * (N : ℝ) ^ (ε - 2 * a)) * (4 * quadEdgeDecay t₁) * (4 * quadEdgeDecay t₂) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd1 hK₁_nn) hd2
              (div_nonneg (by positivity) (sq_nonneg _))
              (mul_nonneg hK₁_nn (mul_nonneg zero_le_four (Real.rpow_nonneg (by positivity) _)))
        _ = 16 * K₁ * (N : ℝ) ^ (ε - 2 * a) * quadEdgeDecay t₁ * quadEdgeDecay t₂ := by ring
    change ‖quadBoundaryKernel N s z‖ ≤ _
    rw [quadBoundaryKernel, norm_div, norm_mul, norm_pow, norm_pow]
    have hdiv_tri :
        ‖residualKernel N s z‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) ≤
          ‖characterKernel N s z - diagonalSeries N (s + conj z)‖ /
            (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) +
          ‖betaModel N s (conj z)‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
    refine (hdiv_tri.trans (add_le_add hpart1 hpart2)).trans_eq ?_
    dsimp only [B_ε]
    ring
  -- Integrate over the four boundary edges to bound `‖unconditionalHardyOperator‖`.
  let P_N : ℝ := (N : ℝ) ^ (ε - 2 * a)
  have hPN_nn : 0 ≤ P_N := Real.rpow_nonneg hN_pos.le _
  have hhs_le :
      ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN4 ha_edge hab.le hb) ≤
        (2 * B_ε * I₀ * P_N) ^ 2 := by
    rw [hsNormSq_unconditionalHardyOperator_eq_four_edge_integral hN4 ha_edge hab.le hb]
    have hedge : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc a b → σ₂ ∈ Icc a b →
        (∫ t₁ : ℝ, ∫ t₂ : ℝ,
          ‖quadBoundaryKernel ((k + 1) + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) ≤
        B_ε ^ 2 * P_N ^ 2 * I₀ ^ 2 := by
      intro σ₁ σ₂ hσ₁ hσ₂
      have hsq_pt : ∀ t₁ t₂ : ℝ,
          ‖quadBoundaryKernel ((k + 1) + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2 ≤
            (B_ε ^ 2 * P_N ^ 2 * quadEdgeDecay t₁ ^ 2) * quadEdgeDecay t₂ ^ 2 := fun t₁ t₂ =>
        (pow_le_pow_left₀ (norm_nonneg _) (hpt_edge hσ₁ hσ₂ t₁ t₂) 2).trans_eq
          (by dsimp only [P_N]; ring)
      have hinner : ∀ t₁ : ℝ,
          (∫ t₂ : ℝ, ‖quadBoundaryKernel ((k + 1) + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) ≤
            (B_ε ^ 2 * P_N ^ 2 * I₀) * quadEdgeDecay t₁ ^ 2 := by
        intro t₁
        have hcont₂ : Continuous (fun t₂ : ℝ =>
            ‖quadBoundaryKernel ((k + 1) + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) := by
          apply continuous_iff_continuousAt.mpr
          intro t₂
          have hs_m : (mellinLine σ₁ t₁).re ∈ Ioo stage2StripEdge (3 / 2) := by
            simp only [mellinLine_re]; exact ⟨ha_edge.trans_le hσ₁.1, by linarith only [hσ₁.2, hb]⟩
          have hz_m : (mellinLine σ₂ t₂).re ∈ Ioo stage2StripEdge (3 / 2) := by
            simp only [mellinLine_re]; exact ⟨ha_edge.trans_le hσ₂.1, by linarith only [hσ₂.2, hb]⟩
          exact (((stage2_quadBoundaryKernel_continuousAt stage2DirichletZeroFree_unconditional
            hs_m hz_m).comp
            (continuousAt_const.prodMk (mellinLine_continuous σ₂).continuousAt)).norm.pow 2)
        have hint₂ : Integrable (fun t₂ : ℝ =>
            ‖quadBoundaryKernel ((k + 1) + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) := by
          apply (quadEdgeDecay_sq_line_integrable.const_mul
            (B_ε ^ 2 * P_N ^ 2 * quadEdgeDecay t₁ ^ 2)).mono' hcont₂.aestronglyMeasurable
          filter_upwards with t₂
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hsq_pt t₁ t₂
        have h1 := integral_mono hint₂
          (quadEdgeDecay_sq_line_integrable.const_mul (B_ε ^ 2 * P_N ^ 2 * quadEdgeDecay t₁ ^ 2))
          (hsq_pt t₁)
        rw [integral_const_mul] at h1
        exact h1.trans_eq (by dsimp only [I₀]; ring)
      have houter := integral_mono_of_nonneg
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (quadEdgeDecay_sq_line_integrable.const_mul (B_ε ^ 2 * P_N ^ 2 * I₀))
        (Eventually.of_forall hinner)
      rw [integral_const_mul] at houter
      exact houter.trans_eq (by dsimp only [I₀]; ring)
    have ha_m : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb_m : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h1 := hedge ha_m ha_m
    have h2 := hedge ha_m hb_m
    have h3 := hedge hb_m ha_m
    have h4 := hedge hb_m hb_m
    have hsum4 : 4 * (B_ε ^ 2 * P_N ^ 2 * I₀ ^ 2) = (2 * B_ε * I₀ * P_N) ^ 2 := by ring
    linarith only [h1, h2, h3, h4, hsum4]
  have hop_le : ‖unconditionalHardyOperator hN4 ha_edge hab.le hb‖ ≤ 2 * B_ε * I₀ * P_N := by
    have h1 := opNorm_le_sqrt_hsNormSq'
      (unconditionalHardyOperator_hilbertSchmidt hN4 ha_edge hab.le hb)
    have h2 := Real.sqrt_le_sqrt hhs_le
    rw [Real.sqrt_sq (by positivity)] at h2
    exact h1.trans h2
  have hprod_N : (N : ℝ) ^ (2 * a) * P_N = (N : ℝ) ^ ε := by
    dsimp only [P_N]
    rw [← Real.rpow_add hN_pos]
    congr 1; ring
  calc
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)|
      ≤ C_err * ((k + 2 : ℕ) : ℝ) ^ (2 * a) *
          ‖unconditionalHardyOperator hN4 ha_edge hab.le hb‖ := herr k hN
    _ ≤ C_err * (N : ℝ) ^ (2 * a) * (2 * B_ε * I₀ * P_N) :=
        mul_le_mul_of_nonneg_left hop_le (by positivity)
    _ = C_err * (2 * B_ε * I₀) * ((N : ℝ) ^ (2 * a) * P_N) := by ring
    _ = C_err * (2 * B_ε * I₀) * ((k + 2 : ℕ) : ℝ) ^ ε := by
        rw [hprod_N]

/-! ## Axiom audit -/

#print axioms characterKernel_sub_diagonalSeries_eq_offDiagonal
#print axioms norm_characterKernel_sub_diagonalSeries_le_rpow
#print axioms norm_dampedCharacterDiff_le_three_lines
#print axioms hsNormSq_unconditionalHardyOperator_le_rpow_neg
#print axioms norm_unconditionalHardyOperator_le_rpow_neg
#print axioms singularSeries_le_rpow_eps
#print axioms unconditional_goldbach_error_le_rpow_eps

end
end GaloisForLFunctions.Goldbach.OddCharacters
