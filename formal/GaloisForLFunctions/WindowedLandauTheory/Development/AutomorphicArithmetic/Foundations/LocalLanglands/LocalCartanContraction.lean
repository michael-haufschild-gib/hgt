import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanDecomposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCongruenceSubgroups
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockUnipotentRadicals

/-! A diagonal whose exponents separate two blocks contracts the
unipotent radical into any prescribed open congruence subgroup. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

theorem localDiagPow_conj_sub_apply (a : Fin n → ℤ) (u : GL (Fin n) K) (i j : Fin n) :
    ((localDiagPow K a * u * (localDiagPow K a)⁻¹).val - 1) i j =
      localUniformizer K ^ (a i - a j) * (u.val - 1) i j := by
  let d := localDiagPow K a
  have h : (d * u * d⁻¹).val - 1 = d.val * (u.val - 1) * (d⁻¹).val := by
    change d.val * u.val * (d⁻¹).val - 1 = _
    rw [mul_sub, mul_one, sub_mul, d.mul_inv]
  rw [h, show d.val = _ from localDiagPow_val K a,
    show (d⁻¹).val = _ from (congrArg Units.val (localDiagPow_neg K a)).symm.trans
      (localDiagPow_val K (-a)), Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.neg_apply,
    zpow_sub₀ (localUniformizer_ne_zero K), div_eq_mul_inv, _root_.zpow_neg]
  ring

theorem exists_uniformizer_pow_val_le {r : ValueGroupWithZero K} (hr : 0 < r) :
    ∃ t : ℕ, valuation K (localUniformizer K) ^ t ≤ r := by
  obtain ⟨x, hx⟩ := valuation_surjective r
  have hx₀ : x ≠ 0 := fun h => hr.ne' (hx.symm.trans (by rw [h, map_zero]))
  obtain ⟨a, ha⟩ := val_eq_localUniformizer_zpow K hx₀
  refine ⟨a.toNat, ?_⟩
  rw [← hx, ha, ← zpow_natCast]
  have hpos : 0 < valuation K (localUniformizer K) :=
    zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr (localUniformizer_ne_zero K))
  exact zpow_le_zpow_right_of_le_one₀ hpos (val_localUniformizer_lt_one K).le (by omega)

theorem localDiagPow_conj_mem_congruence {r : ValueGroupWithZero K} (hr : r ≤ 1)
    (a : Fin n → ℤ) (u : GL (Fin n) K) (s t : ℕ)
    (hr' : valuation K (localUniformizer K) ^ t ≤ r)
    (hs : ∀ i j, localUniformizer K ^ s * (u.val - 1) i j ∈ 𝒪[K])
    (hs' : ∀ i j, localUniformizer K ^ s * ((u⁻¹).val - 1) i j ∈ 𝒪[K])
    (hgap : ∀ i j, (u.val - 1) i j ≠ 0 → (s + t : ℕ) ≤ a i - a j)
    (hgap' : ∀ i j, ((u⁻¹).val - 1) i j ≠ 0 → (s + t : ℕ) ≤ a i - a j) :
    localDiagPow K a * u * (localDiagPow K a)⁻¹ ∈ localCongruence K hr := by
  let δ := valuation K (localUniformizer K)
  have hδ : 0 < δ := zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr (localUniformizer_ne_zero K))
  have key (x : K) (i j : Fin n) (hx : localUniformizer K ^ s * x ∈ 𝒪[K])
      (hb : x ≠ 0 → (s + t : ℕ) ≤ a i - a j) :
      valuation K (localUniformizer K ^ (a i - a j) * x) ≤ r := by
    rcases eq_or_ne x 0 with h | h
    · rw [h, mul_zero, map_zero]; exact zero_le'
    have hbound : δ ^ s * valuation K x ≤ 1 := by
      change valuation K (localUniformizer K ^ s * x) ≤ 1 at hx
      rwa [map_mul, map_pow] at hx
    rw [map_mul, map_zpow₀]
    calc
      _ ≤ δ ^ ((s + t : ℕ) : ℤ) * valuation K x :=
        mul_le_mul' (zpow_le_zpow_right_of_le_one₀ hδ (val_localUniformizer_lt_one K).le (hb h)) le_rfl
      _ = δ ^ t * (δ ^ s * valuation K x) := by
        simp only [zpow_natCast, pow_add]
        ac_rfl
      _ ≤ δ ^ t := by simpa only [mul_one] using mul_le_mul' le_rfl hbound
      _ ≤ r := hr'
  have hInv : (localDiagPow K a * u * (localDiagPow K a)⁻¹)⁻¹ =
      localDiagPow K a * u⁻¹ * (localDiagPow K a)⁻¹ := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]
  constructor
  · intro i j
    rw [localDiagPow_conj_sub_apply]
    exact key _ i j (hs i j) (hgap i j)
  · change MatrixValBound K (((localDiagPow K a * u * (localDiagPow K a)⁻¹)⁻¹).val - 1) r
    rw [hInv]
    intro i j
    rw [localDiagPow_conj_sub_apply]
    exact key _ i j (hs' i j) (hgap' i j)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.localDiagPow_conj_mem_congruence
