import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatUnipotentCoordinates

/-! Left translation in a unipotent pattern group is affine in its
matrix entries. The linear part is multiplication on supported matrices. -/

noncomputable section

open Matrix

namespace GlobalTheory.GLp

variable {F : Type} [Field F] {n : ℕ}
    {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
    (hT : ∀ i j, T i j → γ i < γ j)
    {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)

include hT hU

omit hT hU in
theorem patMat_add (X Y : PatIdx T → F) : patMat F T (X + Y) = patMat F T X + patMat F T Y := by
  ext i j
  by_cases h : T i j
  · simp [patMat_apply_of_mem T h]
  · simp [patMat_apply_of_not T h]

omit hT hU in
theorem patMat_smul (c : F) (X : PatIdx T → F) : patMat F T (c • X) = c • patMat F T X := by
  ext i j
  by_cases h : T i j
  · simp [patMat_apply_of_mem T h]
  · simp [patMat_apply_of_not T h]

omit hT hU in
variable (T) in

def patLeft (k : GL (Fin n) F) : (PatIdx T → F) →ₗ[F] (PatIdx T → F) where
  toFun X := fun p => ((k : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2
  map_add' X Y := by
    funext p
    show ((k : Matrix (Fin n) (Fin n) F) * patMat F T (X + Y)) p.1.1 p.1.2 =
      ((k : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2 +
        ((k : Matrix (Fin n) (Fin n) F) * patMat F T Y) p.1.1 p.1.2
    rw [patMat_add (T := T), Matrix.mul_add, Matrix.add_apply]
  map_smul' c X := by
    funext p
    show ((k : Matrix (Fin n) (Fin n) F) * patMat F T (c • X)) p.1.1 p.1.2 =
      c • ((k : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2
    rw [patMat_smul (T := T), Matrix.mul_smul, Matrix.smul_apply]

variable (hTt : ∀ i j k, T i j → T j k → T i k)
include hTt

theorem patMat_patLeft {k : GL (Fin n) F} (hk : k ∈ U) (X : PatIdx T → F) :
    patMat F T (patLeft T k X) = (k : Matrix (Fin n) (Fin n) F) * patMat F T X := by
  ext i j
  by_cases h : T i j
  · rw [patMat_apply_of_mem T h]
    rfl
  · rw [patMat_apply_of_not T h, mul_apply]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    by_cases hlj : T l j
    · have hil : ¬ T i l := fun hil => h (hTt i l j hil hlj)
      rw [(hU k).1 hk i l hil, one_apply_ne, zero_mul]
      rintro rfl
      exact h hlj
    · rw [patMat_apply_of_not T hlj, mul_zero]

theorem patLeft_mul {k k' : GL (Fin n) F} (hk' : k' ∈ U) (X : PatIdx T → F) :
    patLeft T (k * k') X = patLeft T k (patLeft T k' X) := by
  funext p
  show ((k * k' : GL (Fin n) F) * patMat F T X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 =
    ((k : Matrix (Fin n) (Fin n) F) * patMat F T (patLeft T k' X)) p.1.1 p.1.2
  rw [patMat_patLeft hT hU hTt hk', Units.val_mul, Matrix.mul_assoc]

omit hTt in
theorem patLeft_one (X : PatIdx T → F) : patLeft T (1 : GL (Fin n) F) X = X := by
  funext p
  show ((1 : GL (Fin n) F) * patMat F T X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 = X p
  rw [Units.val_one, Matrix.one_mul, patMat_apply_of_mem T p.2]

variable (T) in

def patLeftEquiv {k : GL (Fin n) F} (hk : k ∈ U) : (PatIdx T → F) ≃ₗ[F] (PatIdx T → F) where
  toLinearMap := patLeft T k
  invFun := patLeft T k⁻¹
  left_inv X := by
    show patLeft T k⁻¹ (patLeft T k X) = X
    rw [← patLeft_mul hT hU hTt hk, inv_mul_cancel, patLeft_one hT hU]
  right_inv X := by
    show patLeft T k (patLeft T k⁻¹ X) = X
    rw [← patLeft_mul hT hU hTt (U.inv_mem hk), mul_inv_cancel, patLeft_one hT hU]

theorem coe_patLeftEquiv {k : GL (Fin n) F} (hk : k ∈ U) (X : PatIdx T → F) :
    patLeftEquiv T hT hU hTt hk X = patLeft T k X := rfl

theorem patCoord_mul {k u : GL (Fin n) F} (hu : u ∈ U) :
    patCoord T (k * u) = patCoord T k + patLeft T k (patCoord T u) := by
  funext p
  have hu' := patUnip_patCoord hT hU hu
  show ((k * u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 =
    (k : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 +
      ((k : Matrix (Fin n) (Fin n) F) * patMat F T (patCoord T u)) p.1.1 p.1.2
  conv_lhs => rw [← hu', Units.val_mul, coe_patUnip, Matrix.mul_add, Matrix.mul_one]
  rw [Matrix.add_apply]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.patCoord_mul
