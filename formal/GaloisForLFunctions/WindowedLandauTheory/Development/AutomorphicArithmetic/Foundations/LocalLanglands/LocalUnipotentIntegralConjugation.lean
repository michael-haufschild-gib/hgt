import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanContraction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockUnipotentRadicals

/-! A diagonal whose exponents decrease along the block order
conjugates an individual unipotent element into the integral group. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ}

theorem localDiagPow_mem_blockParabolic (b : Fin n → ℕ) (a : Fin n → ℤ) :
    localDiagPow K a ∈ blockParabolic K b := by
  intro i j hij
  have hne : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
  change (localDiagPow K a).val i j = 0
  rw [localDiagPow_val, Matrix.diagonal_apply_ne _ hne]

theorem exists_localDiagPow_conj_integral_of_radical (b : Fin n → ℕ)
    {g : GL (Fin n) K} (hg : g ∈ blockUnipotentRadical K b) :
    ∃ a : Fin n → ℤ, localDiagPow K a * g * (localDiagPow K a)⁻¹ ∈ localIntegralGL K := by
  let entry : (Fin n × Fin n) ⊕ (Fin n × Fin n) → K :=
    Sum.elim (fun ij => (g.val - 1) ij.1 ij.2) (fun ij => ((g⁻¹).val - 1) ij.1 ij.2)
  obtain ⟨s, hs⟩ := exists_uniformizer_pow_mul_integral K entry
  let a (i : Fin n) : ℤ := -(s : ℤ) * b i
  have hgap {h : GL (Fin n) K} (hh : h ∈ blockUnipotentRadical K b) (i j : Fin n)
      (hij : (h.val - 1) i j ≠ 0) : (s : ℤ) ≤ a i - a j := by
    have hlt : b i < b j := lt_of_not_ge fun h => hij (mem_blockUnipotentRadical.mp hh i j h)
    have hp : (1 : ℤ) ≤ (b j : ℤ) - b i := by omega
    calc
      (s : ℤ) = (s : ℤ) * 1 := (mul_one _).symm
      _ ≤ (s : ℤ) * ((b j : ℤ) - b i) := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg _)
      _ = a i - a j := by simp only [a]; ring
  refine ⟨a, localCongruence_le_integral K le_rfl ?_⟩
  refine localDiagPow_conj_mem_congruence K (r := 1) le_rfl a g s 0
    (by rw [pow_zero]) (fun i j => hs (Sum.inl (i, j))) (fun i j => hs (Sum.inr (i, j))) ?_ ?_
  · simpa only [Nat.add_zero] using hgap hg
  · simpa only [Nat.add_zero] using hgap ((blockUnipotentRadical K b).inv_mem hg)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localDiagPow_conj_integral_of_radical
