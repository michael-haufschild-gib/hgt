import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LeviHalfModulus
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockDeterminantModulus
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionHaarAbsoluteValue

/-! The complex twist used in normalized induction is the positive
square root of the block determinant modulus. -/

noncomputable section

open Matrix NumberField IsDedekindDomain ValuativeRel MeasureTheory
open GlobalTheory.Reciprocity
open scoped NNReal ValuativeRel

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {m : ℕ} (d : Fin m → ℕ)

local notation "v" => w.maximalIdeal
local notation "L" => w.maximalIdeal.adicCompletion F

private def complexHaarSqrt : (ℝ≥0)ˣ →* ℂ where
  toFun x := ((NNReal.sqrt x.val : ℝ) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp only [Units.val_mul, NNReal.sqrt_mul, NNReal.coe_mul, Complex.ofReal_mul]

private theorem halfModulusExponent_eq (i : Fin m) :
    halfModulusExponent d i = (blockModulusExponent d i : ℝ) * (1 / 2) := by
  unfold halfModulusExponent blockModulusExponent blockRelationExponent
  push_cast
  ring

theorem leviHalfModulus_eq_haarSqrt (g : ∀ i, GL (Fin (d i)) L) :
    (leviHalfModulus v d g : ℂ) =
      ((NNReal.sqrt (blockDeterminantModulus d g).val : ℝ) : ℂ) := by
  change (Units.coeHom ℂ) (∏ i, completionAbsPow v (halfModulusExponent d i) (g i).det) =
    complexHaarSqrt (∏ i, (distribHaarChar L).toHomUnits (g i).det ^ blockModulusExponent d i)
  rw [map_prod, map_prod]
  simp only [Units.coeHom_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [completionAbsPow_eq_haar_rpow w, halfModulusExponent_eq, Real.rpow_mul (by positivity),
    Real.rpow_intCast]
  congr 1
  change _ = (NNReal.sqrt (((distribHaarChar L).toHomUnits (g i).det ^
    blockModulusExponent d i) : (ℝ≥0)ˣ).val : ℝ)
  rw [Units.val_zpow_eq_zpow_val, Real.coe_sqrt, NNReal.coe_zpow, Real.sqrt_eq_rpow]
  rfl

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.leviHalfModulus_eq_haarSqrt
