import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-! Block diagonal inclusion stabilizes general linear groups over a commutative ring. -/

namespace UpperTheory.V.KL

section Stab

variable (R : Type) [CommRing R]

def padMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if h : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem padMat_add {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (padMat R A : Matrix (Fin (n + k)) (Fin (n + k)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 1) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun c => ?_) (fun c => ?_) j <;>
    simp [padMat, Matrix.one_apply, Fin.ext_iff] <;> omega

def padHom {n m : ℕ} (h : n ≤ m) : Matrix (Fin n) (Fin n) R →* Matrix (Fin m) (Fin m) R where
  toFun := padMat R
  map_one' := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [padMat_add]; simp
  map_mul' A B := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [padMat_add, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

def stab (n m : ℕ) (h : n ≤ m) : GL (Fin n) R →* GL (Fin m) R := Units.map (padHom R h)

theorem stab_apply {n m : ℕ} (h : n ≤ m) (g : GL (Fin n) R) (i j : Fin m) :
    (stab R n m h g : Matrix (Fin m) (Fin m) R) i j =
      if h : (i : ℕ) < n ∧ (j : ℕ) < n then (g : Matrix (Fin n) (Fin n) R) ⟨i, h.1⟩ ⟨j, h.2⟩
      else if i = j then 1 else 0 := rfl

end Stab

end UpperTheory.V.KL

#print axioms UpperTheory.V.KL.stab_apply
