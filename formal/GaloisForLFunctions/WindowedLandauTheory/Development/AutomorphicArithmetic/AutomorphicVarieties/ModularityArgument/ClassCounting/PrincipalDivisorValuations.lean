import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.DeterminantConstrainedLatticeEquivalence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.FractionalIdealValuationBounds

/-! The valuation of a field unit is the prime exponent of its principal fractional ideal. -/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace UpperTheory.V.ZK.Ct

theorem ord_eq_count {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F)) (x : Fˣ) :
    ordP P x = FractionalIdeal.count F P (FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F)) := by
  rw [ordP, LateralTheory.Q.SSteinT.val_eq_count P _ x.ne_zero, WithZero.log_exp, neg_neg]

theorem valuation_eq_exp_ordP {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F)) (x : Fˣ) :
    P.valuation F (x : F) = WithZero.exp (-ordP P x) := by
  simp [ordP, WithZero.exp_log, x.ne_zero]

theorem ord_mul {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    ordP P (x * y) = ordP P x + ordP P y := by
  rw [ord_eq_count, ord_eq_count, ord_eq_count, Units.val_mul,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F P (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr y.ne_zero)]

theorem ord_one {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F)) : ordP P (1 : Fˣ) = 0 := by
  simp [ordP]

theorem ord_inv {F : Type} [Field F] [NumberField F]
    (P : HeightOneSpectrum (𝓞 F)) (x : Fˣ) : ordP P x⁻¹ = -ordP P x := by
  have h := ord_mul P x x⁻¹
  rw [mul_inv_cancel, ord_one] at h
  omega

theorem finite_setOf_ordP_ne_zero {F : Type} [Field F] [NumberField F] (x : Fˣ) :
    {P : HeightOneSpectrum (𝓞 F) | ordP P x ≠ 0}.Finite := by
  apply Filter.eventually_cofinite.1
  exact (FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F))).mono
    fun P hP => by rwa [ord_eq_count]

end UpperTheory.V.ZK.Ct

#print axioms UpperTheory.V.ZK.Ct.ord_eq_count
