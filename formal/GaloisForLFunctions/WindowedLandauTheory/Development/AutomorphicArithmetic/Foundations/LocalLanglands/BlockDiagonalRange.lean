import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockDiagonalLevi
import Mathlib.Topology.Algebra.Group.Matrix

/-! The block-diagonal subgroup is exactly the range of the diagonal
block embedding. The inverse coordinates restrict to diagonal blocks. -/

noncomputable section

open Matrix
open scoped Classical

namespace GlobalTheory.GLp

variable {n m : ℕ} {d : Fin m → ℕ} {k : Type} [Field k]
  (e : (Σ a : Fin m, Fin (d a)) ≃ Fin n)

theorem mem_blockDiagonalGL_range_iff (g : GL (Fin n) k) :
    g ∈ (blockDiagonalGL e).range ↔
      ∀ i j, parabolicLabel d e i ≠ parabolicLabel d e j → g.val i j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ i j h
    change (Matrix.blockDiagonal' (fun a => (x a).val)) (e.symm i) (e.symm j) = 0
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (fun hab => h (congrArg Fin.val hab))
  · intro h
    let z : blockParabolic k (parabolicLabel d e) :=
      ⟨g, fun {i j} hij => h i j (ne_of_gt hij)⟩
    let x (a : Fin m) : GL (Fin (d a)) k :=
      Units.map (Matrix.reindexRingEquiv k (blockCoordinate d e a).symm).toMonoidHom
        (blockLevi z a.val)
    refine ⟨x, Units.ext (Matrix.ext fun i j => ?_)⟩
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
    change Matrix.blockDiagonal' (fun a => (x a).val) (e.symm (e ⟨a, i⟩)) (e.symm (e ⟨b, j⟩)) =
      g.val (e ⟨a, i⟩) (e ⟨b, j⟩)
    rw [e.symm_apply_apply, e.symm_apply_apply]
    by_cases hab : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, h]
      simpa only [parabolicLabel, Equiv.symm_apply_apply] using (Fin.val_injective.ne hab)

theorem isClosed_blockDiagonalGL_range [TopologicalSpace k] [T2Space k] :
    IsClosed (((blockDiagonalGL e).range : Subgroup (GL (Fin n) k)) : Set (GL (Fin n) k)) := by
  have he : (((blockDiagonalGL e).range : Subgroup (GL (Fin n) k)) : Set (GL (Fin n) k)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : parabolicLabel d e i ≠ parabolicLabel d e j,
        {g | (g : GL (Fin n) k).val i j = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_blockDiagonalGL_range_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.mem_blockDiagonalGL_range_iff
#print axioms GlobalTheory.GLp.isClosed_blockDiagonalGL_range
