import GaloisForLFunctions.HTGeometry.LoopEisenstein.DiscreteHaarMagnitude
import GaloisForLFunctions.HTGeometry.MilnorKResidueValuation
import GaloisForLFunctions.HTGeometry.ABHN.NumberFieldFiniteLocalField
import GaloisForLFunctions.WindowedLandauTheory.SatakeDualWeyl.AdelicIwasawaHecke.Tjcosets
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.CompletionAbsolutePower
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionLocalIntegralGroup

/-! Powers of the normalized absolute value on a number-field
completion agree with powers of its additive Haar modulus. -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory ValuativeRel Multiplicative
open GaloisForLFunctions.HTGeometry
open GaloisForLFunctions.HTGeometry.DiscreteValuationHaar
open GaloisForLFunctions.HTGeometry.LoopEisenstein
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.UG
open GlobalTheory.WeilDeligne
open scoped ValuativeRel NNReal WithZero

namespace GlobalTheory.Reciprocity

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

local notation "v" => w.maximalIdeal
local notation "L" => w.maximalIdeal.adicCompletion F

private theorem completionHaarScale (u : Lˣ) :
    (distribHaarChar L u : ℝ) = (normV v : ℝ) ^ WithZero.log (Valued.v (u : L)) := by
  have hvc :
      ((Valued.v : Valuation L ℤᵐ⁰).integer : Set L) = (𝒪[L] : Set L) := by
    ext x
    change (Valued.v : Valuation L ℤᵐ⁰) x ≤ 1 ↔ valuation L x ≤ 1
    simpa only [map_one] using
      (ValuativeRel.isEquiv (Valued.v : Valuation L ℤᵐ⁰) (valuation L) x 1)
  letI : CompactSpace (Integer L) := isCompact_iff_compactSpace.mp <| by
    rw [hvc]
    exact IsNonarchimedeanLocalField.isCompact_closedBall L 1
  have hval : WithZero.exp (-1 : ℤ) ∈ Set.range (Valued.v : Valuation L ℤᵐ⁰) :=
    ⟨algebraMap F L (placeUniformizer F v),
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.maximalIdeal (placeUniformizer F v)).trans
        (placeUniformizer_valuation F v)⟩
  have hcard : Nat.card (Residue L) = normV v := by
    exact P.tjcosets_card_residue v
  let a := WithZero.log (Valued.v (u : L))
  have hu : (Valued.v : Valuation L ℤᵐ⁰) (u : L) = WithZero.exp a :=
    (WithZero.exp_log ((Valued.v : Valuation L ℤᵐ⁰).ne_zero_iff.mpr (Units.ne_zero u))).symm
  have hscale := distribHaarChar_eq_residueMagnitude L hval u
  have hexp (q : ℝ≥0) (hq : q ≠ 0) :
      WithZeroMulInt.toNNReal hq (WithZero.exp a) = q ^ a := by
    rw [WithZeroMulInt.toNNReal_neg_apply hq (show WithZero.exp a ≠ 0 from WithZero.exp_ne_zero)]
    rfl
  rw [hscale, hu, hexp, NNReal.coe_zpow, NNReal.coe_natCast, hcard, WithZero.log_exp]

theorem completionAbsPow_eq_haar_rpow (s : ℝ) (u : Lˣ) :
    (completionAbsPow v s u : ℂ) = (((distribHaarChar L u : ℝ) ^ s : ℝ) : ℂ) := by
  have he : Multiplicative.toAdd (tameValHom (Valued.v : Valuation L ℤᵐ⁰) u) =
      -WithZero.log (Valued.v (u : L)) := by
    rw [tameValHom_toAdd, ← coe_tameUnzero Valued.v u] <;> rfl
  change ((qPow v s ^ (-(tameValHom (Valued.v : Valuation L ℤᵐ⁰) u).toAdd) : ℂˣ) : ℂ) = _
  rw [he, neg_neg, Units.val_zpow_eq_zpow_val, coe_qPow, completionHaarScale w]
  let q : ℝ := (normV v : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hq, ← Complex.ofReal_zpow,
    Real.rpow_zpow_comm hq]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.completionAbsPow_eq_haar_rpow
