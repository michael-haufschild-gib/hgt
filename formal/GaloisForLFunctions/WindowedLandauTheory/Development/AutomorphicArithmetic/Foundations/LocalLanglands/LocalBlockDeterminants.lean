import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalBlockCartanDecomposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicContinuousLeviSplit
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! The block determinants of an integral Levi element are units of
the valuation ring. On a diagonal power, each block determinant is
the product of its diagonal entries. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem localIntegralGL_of_blockDiagonalGL {g : ∀ i, GL (Fin (d i)) K}
    (hg : blockDiagonalGL e g ∈ localIntegralGL K) (i : Fin m) :
    g i ∈ localIntegralGL K := by
  have h (x : ∀ j, GL (Fin (d j)) K) (hx : MatrixValBound K (blockDiagonalGL e x).val 1) :
      MatrixValBound K (x i).val 1 := by
    intro a b
    have hv := hx (e ⟨i, a⟩) (e ⟨i, b⟩)
    change valuation K
      (Matrix.blockDiagonal' (fun j => (x j).val) (e.symm (e ⟨i, a⟩)) (e.symm (e ⟨i, b⟩))) ≤ 1 at hv
    simpa only [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq] using hv
  refine ⟨h g hg.1, h (g⁻¹) ?_⟩
  rw [map_inv]
  exact hg.2

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem localIntegralGL_det_mem_units {g : GL (Fin n) K}
    (hg : g ∈ localIntegralGL K) :
    g.det ∈ (Units.map (algebraMap 𝒪[K] K).toMonoidHom).range := by
  rw [localIntegralGL_eq_range] at hg
  obtain ⟨k, rfl⟩ := hg
  refine ⟨k.det, ?_⟩
  apply Units.ext
  change algebraMap 𝒪[K] K k.val.det = (k.val.map (algebraMap 𝒪[K] K)).det
  exact (algebraMap 𝒪[K] K).map_det k.val

theorem localDiagPow_det (a : Fin n → ℤ) :
    (localDiagPow K a).det =
      ∏ i, Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K) ^ a i := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, localDiagPow_val, Matrix.det_diagonal]
  change _ = Units.coeHom K (∏ i, _)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
  rfl

theorem coordinateLeviOver_localDiagPow (a : Fin n → ℤ)
    (h : localDiagPow K a ∈ blockParabolic K (parabolicLabel d e)) :
    coordinateLeviOver d e ⟨localDiagPow K a, h⟩ =
      fun j => localDiagPow K (fun i => a (e ⟨j, i⟩)) := by
  let x := fun j => localDiagPow K (fun i : Fin (d j) => a (e ⟨j, i⟩))
  have hx : blockDiagonalGL e x = localDiagPow K a := by
    rw [blockDiagonalGL_localDiagPow]
    congr
    funext i
    exact congrArg a (e.apply_symm_apply i)
  have hp : blockDiagonalParabolicOver e x = ⟨localDiagPow K a, h⟩ := Subtype.ext hx
  rw [← hp]
  exact coordinateLeviOver_leftInverse e x

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.localIntegralGL_det_mem_units
#print axioms GlobalTheory.GLp.coordinateLeviOver_localDiagPow
