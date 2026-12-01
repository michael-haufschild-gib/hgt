import GaloisForLFunctions.HTGeometry.MonicRootDiscriminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! A split characteristic polynomial factors the determinant of a scalar multiple minus the identity. -/

theorem UpperTheory.V.PropA.detFactor :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (S : Matrix (Fin n) (Fin n) K),
      ∃ z : Fin n → K, ∀ c : K, (c • S - 1).det = ∏ i, (c * z i - 1) := by
  intro K _ _ n S
  classical
  obtain ⟨z, hz⟩ := GaloisForLFunctions.HTGeometry.exists_root_tuple_of_monic_splits
    (Matrix.charpoly_monic S) (IsAlgClosed.splits S.charpoly)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  have heval (x : K) : (Matrix.scalar (Fin n) x - S).det = ∏ i, (x - z i) := by
    rw [← Matrix.eval_charpoly, hz, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨z, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    simp [Matrix.det_neg]
  · have hmat : c • S - 1 = (-c) • (Matrix.scalar (Fin n) c⁻¹ - S) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.sub_apply, Matrix.one_apply]
        field_simp
        ring
      · simp [Matrix.sub_apply, Matrix.one_apply, hij]
    rw [hmat, Matrix.det_smul, heval, Fintype.card_fin, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    field_simp
    ring

#print axioms UpperTheory.V.PropA.detFactor
