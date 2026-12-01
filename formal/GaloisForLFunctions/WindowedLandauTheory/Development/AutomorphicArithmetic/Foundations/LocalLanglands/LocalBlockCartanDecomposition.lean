import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockDiagonalRange
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanDecomposition

/-! Cartan decompositions on individual blocks give the decomposition
inside the block-diagonal Levi. Both compact factors are integral. -/

noncomputable section

open Matrix ValuativeRel
open scoped Classical ValuativeRel

namespace GlobalTheory.GLp

variable {n m : ℕ} {d : Fin m → ℕ}
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

theorem blockDiagonalGL_localDiagPow (a : ∀ j, Fin (d j) → ℤ) :
    blockDiagonalGL e (fun j => localDiagPow K (a j)) =
      localDiagPow K (fun i => a (e.symm i).1 (e.symm i).2) := by
  apply Units.ext
  rw [localDiagPow_val]
  apply Matrix.ext
  intro i j
  obtain ⟨⟨u, i⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨v, j⟩, rfl⟩ := e.surjective j
  change Matrix.blockDiagonal' (fun j => (localDiagPow K (a j)).val)
    (e.symm (e ⟨u, i⟩)) (e.symm (e ⟨v, j⟩)) = _
  simp only [localDiagPow_val, Equiv.symm_apply_apply]
  by_cases h : u = v
  · subst v
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp only [Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    have hi := congrArg (fun x : Σ j, Fin (d j) => (localUniformizer K : K) ^ a x.1 x.2)
      (e.symm_apply_apply ⟨u, i⟩)
    rw [hi]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.diagonal_apply_ne]
    exact fun r => h (congrArg Sigma.fst (e.injective r))

theorem blockDiagonalGL_integral (g : ∀ j, GL (Fin (d j)) K)
    (hg : ∀ j, g j ∈ localIntegralGL K) : blockDiagonalGL e g ∈ localIntegralGL K := by
  simp only [localIntegralGL_eq_range] at hg ⊢
  choose k hk using hg
  refine ⟨blockDiagonalGL e k, ?_⟩
  rw [map_blockDiagonalGL]
  exact congrArg (blockDiagonalGL e) (funext hk)

theorem exists_localBlockCartan {g : GL (Fin n) K} (hg : g ∈ (blockDiagonalGL e).range) :
    ∃ (a : Fin n → ℤ) (k₁ k₂ : GL (Fin n) K),
      k₁ ∈ (blockDiagonalGL e).range ∧ k₁ ∈ localIntegralGL K ∧
      k₂ ∈ (blockDiagonalGL e).range ∧ k₂ ∈ localIntegralGL K ∧
      g = k₁ * localDiagPow K a * k₂ := by
  obtain ⟨x, rfl⟩ := hg
  have key (j : Fin m) : ∃ (a : Fin (d j) → ℤ) (u v : GL (Fin (d j)) K),
      u ∈ localIntegralGL K ∧ v ∈ localIntegralGL K ∧ x j = u * localDiagPow K a * v := by
    obtain ⟨a, _, u, hu, v, hv, hx⟩ := exists_localCartan K (x j)
    exact ⟨a, u, v, hu, hv, hx⟩
  choose a u v hu hv hx using key
  have hx' : x = u * (fun j => localDiagPow K (a j)) * v := funext hx
  refine ⟨fun i => a (e.symm i).1 (e.symm i).2, blockDiagonalGL e u, blockDiagonalGL e v,
    ⟨u, rfl⟩, blockDiagonalGL_integral e u hu, ⟨v, rfl⟩, blockDiagonalGL_integral e v hv, ?_⟩
  rw [← blockDiagonalGL_localDiagPow e a, ← map_mul, ← map_mul, ← hx']

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localBlockCartan
