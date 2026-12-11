import GaloisForLFunctions.HTGeometry.KleinbockMargulis.Nondivergence
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # The full lattice wedge in a simultaneous winding test -/

open Matrix Set Module
open scoped BigOperators
namespace GaloisForLFunctions.HTGeometry.KleinbockMargulis
noncomputable section

/-- In full dimension the only nonzero Plücker coordinates are the
determinant and its signed permutations. -/
private theorem wedgeNorm_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    wedgeNorm (fun i j => A i j) = |A.det| := by
  classical
  letI : Nonempty (Fin k → Fin k) := ⟨id⟩
  apply le_antisymm
  · apply wedgeNorm_le
    intro σ
    change |(A.submatrix id σ).det| ≤ |A.det|
    by_cases hσ : Function.Injective σ
    · let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
      exact (Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) e A).le
    · have hdup : ∃ i j, i ≠ j ∧ σ i = σ j := by
        by_contra! h
        exact hσ (fun i j he => by_contra (fun hh => h i j hh he))
      obtain ⟨i,j,hij,he⟩ := hdup
      rw [Matrix.det_zero_of_column_eq hij (fun a => by simp [he]),abs_zero]
      exact abs_nonneg _
  · exact le_wedgeNorm (fun i j => A i j) id

/-- The full-rank wedge in the nondivergence theorem is exactly the
absolute determinant, including for a rescaled lattice. -/
theorem latticeWedgeNorm_top {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    latticeWedgeNorm A ⊤ = |A.det| := by
  classical
  let W : Submodule ℚ (Fin k → ℚ) := ⊤
  have hr : latticeRank W = k := by simp [latticeRank_eq_finrank,W]
  let e : intPoints W ≃ₗ[ℤ] (Fin k → ℤ) :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v,by simp [W]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := ((latticeBasisSub W).reindex (finCongr hr)).map e
  let std := Pi.basisFun ℤ (Fin k)
  let B := std.toMatrix b
  have hentry (a : Fin (latticeRank W)) (i : Fin k) :
      B i (Fin.cast hr a) = latticeBasis W a i := by
    simp [B,b,std,Module.Basis.toMatrix_apply,e,latticeBasis]
  let R := B.map (Int.castRingHom ℝ)
  have hunit : IsUnit B.det := by
    letI : Invertible B := std.invertibleToMatrix b
    exact (Matrix.isUnit_iff_isUnit_det B).mp (isUnit_of_invertible B)
  have hdet : |R.det| = 1 := by
    rw [show R.det = (B.det:ℝ) from ((Int.castRingHom ℝ).map_det B).symm]
    rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] <;> norm_num
  have htuple : (fun a => A.mulVec (intToReal (latticeBasis W a))) =
      fun a => (A*R).transpose (Fin.cast hr a) := by
    funext a i
    simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,R,
      Matrix.map_apply,Int.coe_castRingHom,intToReal,hentry]
  change wedgeNorm (fun a => A.mulVec (intToReal (latticeBasis W a))) = |A.det|
  rw [htuple,wedgeNorm_reindex hr,wedgeNorm_rows,Matrix.det_transpose,Matrix.det_mul,abs_mul,hdet,mul_one]

/-- A constant-covolume family cannot use a marking threshold above its
covolume, already by the full-subspace requirement of Theorem 5.2. -/
theorem threshold_le_covolume {d k : ℕ} {B : Set (Fin d → ℝ)}
    (H : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℝ) {ρ v : ℝ}
    (hs : SupGe (fun x => latticeWedgeNorm (H x) ⊤) B ρ)
    (hv : ∀ x ∈ B, |(H x).det| = v) : ρ ≤ v := by
  by_contra! h
  obtain ⟨x,hx,hc⟩ := hs v h
  change v < |latticeWedgeNorm (H x) ⊤| at hc
  rw [latticeWedgeNorm_top,abs_abs,hv x hx] at hc
  exact hc.false

#print axioms latticeWedgeNorm_top
#print axioms threshold_le_covolume
end
end GaloisForLFunctions.HTGeometry.KleinbockMargulis
