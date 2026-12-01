import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalBlockCartanDecomposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CuspidalAdmissibility

/-! Diagonals with constant exponent on each block are central in the
Levi. Bounded spreads admit finite exponent ranges modulo these diagonals. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n m : ℕ} {d : Fin m → ℕ}
  (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

abbrev BlockLeviGroup := (blockDiagonalGL (R := K) e).range

theorem isClosed_blockLeviGroup :
    IsClosed (BlockLeviGroup (K := K) e : Set (GL (Fin n) K)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  exact isClosed_blockDiagonalGL_range e

theorem localDiagPow_mem_blockLevi (a : Fin n → ℤ) :
    localDiagPow K a ∈ BlockLeviGroup (K := K) e := by
  refine ⟨fun j => localDiagPow K (fun k => a (e ⟨j, k⟩)), ?_⟩
  rw [blockDiagonalGL_localDiagPow]
  apply congrArg (localDiagPow K)
  funext i
  exact congrArg a (e.apply_symm_apply i)

def leviDiagPow (a : Fin n → ℤ) : BlockLeviGroup (K := K) e :=
  ⟨localDiagPow K a, localDiagPow_mem_blockLevi e a⟩

theorem leviDiagPow_add (a b : Fin n → ℤ) :
    leviDiagPow (K := K) e (a + b) = leviDiagPow e a * leviDiagPow e b :=
  Subtype.ext (localDiagPow_add K a b)

theorem leviDiagPow_block_const_mem_center (c : Fin m → ℤ) :
    leviDiagPow (K := K) e (fun i => c (e.symm i).1) ∈ Subgroup.center (BlockLeviGroup (K := K) e) := by
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  obtain ⟨u, hu⟩ := g.property
  apply Subtype.ext
  change g.val * localDiagPow K (fun i => c (e.symm i).1) =
    localDiagPow K (fun i => c (e.symm i).1) * g.val
  rw [← blockDiagonalGL_localDiagPow e (fun a (_ : Fin (d a)) => c a), ← hu,
    ← map_mul, ← map_mul]
  apply congrArg (blockDiagonalGL e)
  funext j
  exact (localDiagPow_const_central (K := K) (c j) (u j)).eq.symm

theorem bounded_exponents_mod_block_center (a : Fin n → ℤ) (C : ℤ)
    (h : ∀ i j, parabolicLabel d e i = parabolicLabel d e j → a i < a j + n * C) :
    ∃ (c : Fin m → ℤ) (b : Fin n → ℤ), a = (fun i => c (e.symm i).1) + b ∧
      ∀ i, 0 ≤ b i ∧ b i ≤ n * C := by
  classical
  have hc (j : Fin m) : ∃ c : ℤ, ∀ i : Fin n, (e.symm i).1 = j →
      0 ≤ a i - c ∧ a i - c ≤ n * C := by
    let I := Finset.univ.filter (fun i : Fin n => (e.symm i).1 = j)
    by_cases hn : I.Nonempty
    · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image I a hn
      refine ⟨a k, fun i hi => ?_⟩
      have hlabel : (e.symm k).1 = j := (Finset.mem_filter.mp hk).2
      have his : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hmin' := hmin i his
      have hmax := h i k (congrArg Fin.val (hi.trans hlabel.symm))
      omega
    · refine ⟨0, fun i hi => (hn ?_).elim⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  choose c hc using hc
  refine ⟨c, fun i => a i - c (e.symm i).1, funext fun i => ?_, fun i => hc _ _ rfl⟩
  change a i = c (e.symm i).1 + (a i - c (e.symm i).1)
  omega

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.leviDiagPow_block_const_mem_center
#print axioms GlobalTheory.GLp.bounded_exponents_mod_block_center
