import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtalePrimitiveRootPowers
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.ZMod.Units

/-! Reduction of a Tate twist raises each primitive root to the
quotient of the two moduli and reduces its coefficient. -/

noncomputable section

open CategoryTheory

namespace GlobalTheory.EtC

def twistCoefficientReduction {Q q : ℕ} (h : q ∣ Q) : ULift.{1} (ZMod Q) →+* ULift.{1} (ZMod q) :=
  (ULift.ringEquiv.symm : ZMod q ≃+* ULift.{1} (ZMod q)).toRingHom.comp
    ((ZMod.castHom h (ZMod q)).comp (ULift.ringEquiv : ULift.{1} (ZMod Q) ≃+* ZMod Q).toRingHom)

private theorem powDivisor_respects_units {Q q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q)
    {A : Type} [CommRing A] (z w : Prim Q A) (a : (ZMod Q)ˣ)
    (hw : w.val = z.val ^ (a : ZMod Q).val) :
    (w.powDivisor h).val = (z.powDivisor h).val ^
      ((ZMod.unitsMap h a : (ZMod q)ˣ) : ZMod q).val := by
  have hc : ((ZMod.unitsMap h a : (ZMod q)ˣ) : ZMod q).val = (a : ZMod Q).val % q := by
    change (ZMod.castHom h (ZMod q) (a : ZMod Q)).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hc]
  change w.val ^ (Q / q) = (z.val ^ (Q / q)) ^ ((a : ZMod Q).val % q)
  rw [hw, ← pow_mul, mul_comm, pow_mul]
  have hq := (z.powDivisor h).pow_eq_one
  change (z.val ^ (Q / q)) ^ q = 1 at hq
  conv_lhs => rw [← Nat.mod_add_div (a : ZMod Q).val q]
  rw [pow_add, pow_mul, hq, one_pow, mul_one]

private theorem twistCoefficientReduction_zpow {Q q : ℕ} (h : q ∣ Q)
    (a : (ZMod Q)ˣ) (i : ℤ) :
    twistCoefficientReduction h (ULift.up (↑(a ^ i) : ZMod Q)) =
      ULift.up (↑((ZMod.unitsMap h a) ^ i) : ZMod q) := by
  change ULift.up (↑(ZMod.unitsMap h (a ^ i)) : ZMod q) = _
  rw [map_zpow]

variable {Q q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) (i : ℤ)

private abbrev twistRestrictedModule (A : CommRingCat.{0}) :=
  (ModuleCat.restrictScalars.{1, 1, 1} (twistCoefficientReduction h)).obj ((twF q i).obj A)

private def twistReducedGenerator (A : CommRingCat.{0}) (z : Prim Q A) : twistRestrictedModule h i A :=
  Submodule.Quotient.mk (Finsupp.single (z.powDivisor h) 1)

private def twistReduceFree (A : CommRingCat.{0}) :
    (Prim Q A →₀ ULift.{1} (ZMod Q)) →ₗ[ULift.{1} (ZMod Q)] twistRestrictedModule h i A :=
  Finsupp.linearCombination _ (twistReducedGenerator h i A)

def twistReduceModule (A : CommRingCat.{0}) :
    (twF Q i).obj A ⟶ twistRestrictedModule h i A :=
  ModuleCat.ofHom (X := (twF Q i).obj A) (Y := twistRestrictedModule h i A)
    (Submodule.liftQ (twRel Q i A) (twistReduceFree h i A) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, w, a, hw, rfl⟩
    change twistReduceFree h i A (Finsupp.single w 1 -
      Finsupp.single z (ULift.up (↑(a ^ i) : ZMod Q))) = 0
    simp only [twistReduceFree, Finsupp.linearCombination_single, map_sub, one_smul, sub_eq_zero]
    let r : ULift.{1} (ZMod Q) := ULift.up (↑(a ^ i) : ZMod Q)
    change twistReducedGenerator h i A w = r • twistReducedGenerator h i A z
    rw [show r • twistReducedGenerator h i A z =
        ((twistCoefficientReduction h r) •
          (Submodule.Quotient.mk (Finsupp.single (z.powDivisor h) 1) :
            (Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A)) from rfl]
    dsimp only [r]
    rw [twistCoefficientReduction_zpow]
    apply (Submodule.Quotient.eq _).mpr
    change Finsupp.single (w.powDivisor h) 1 -
      (ULift.up (↑((ZMod.unitsMap h a) ^ i) : ZMod q) : ULift.{1} (ZMod q)) •
        Finsupp.single (z.powDivisor h) 1 ∈ twRel q i A
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Submodule.subset_span ⟨z.powDivisor h, w.powDivisor h, ZMod.unitsMap h a,
      powDivisor_respects_units h z w a hw, rfl⟩))

theorem twistReduceModule_generator (A : CommRingCat.{0}) (z : Prim Q A) :
    (twistReduceModule h i A).hom (Submodule.Quotient.mk (Finsupp.single z 1)) =
      (Submodule.Quotient.mk (Finsupp.single (z.powDivisor h) 1) :
        twistRestrictedModule h i A) := by
  change twistReduceFree h i A (Finsupp.single z 1) = _
  rw [twistReduceFree, Finsupp.linearCombination_single, one_smul]
  rfl

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.twistReduceModule_generator
