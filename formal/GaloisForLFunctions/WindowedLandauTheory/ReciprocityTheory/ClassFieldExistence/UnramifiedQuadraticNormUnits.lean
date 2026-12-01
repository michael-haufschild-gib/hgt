import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.QuadraticNormHensel
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionNormResidueLifts
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionUnitsReduction
import GaloisForLFunctions.HTGeometry.ABHN.NonarchimedeanLocalFieldValuationSequence

/-! Norms of integral units are surjective for unramified quadratic
completions, including at residue characteristic two. Residue norm
gives the first lift and a residue trace-one direction supplies the
Hensel correction. -/

noncomputable section

open NumberField IsDedekindDomain WithZero
open scoped GlobalTheory.Reciprocity.AdicLiesOver ValuativeRel

namespace GlobalTheory.Reciprocity

private theorem henselianLocalRing_completedIntegers
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    HenselianLocalRing (CompletedIntegers v) := by
  obtain ⟨v', rfl⟩ := (FinitePlace.equivHeightOneSpectrum (K := K)).surjective v
  change HenselianLocalRing (CompletedIntegers v'.maximalIdeal)
  let u : Valuation (v'.maximalIdeal.adicCompletion K) ℤᵐ⁰ := Valued.v
  letI : ValuativeRel (v'.maximalIdeal.adicCompletion K) := ValuativeRel.ofValuation u
  letI : u.Compatible := Valuation.Compatible.ofValuation u
  letI : IsNonarchimedeanLocalField (v'.maximalIdeal.adicCompletion K) :=
    GaloisForLFunctions.HTGeometry.ABHN.numberFieldAdicCompletionIsNonarchimedeanLocalField K v'
  have he : CompletedIntegers v'.maximalIdeal =
      (ValuativeRel.valuation (v'.maximalIdeal.adicCompletion K)).integer := by
    ext x
    change u x ≤ 1 ↔ ValuativeRel.valuation (v'.maximalIdeal.adicCompletion K) x ≤ 1
    exact (ValuativeRel.isEquiv u (ValuativeRel.valuation _)).le_one_iff_le_one
  rw [he]
  exact GaloisForLFunctions.HTGeometry.ABHN.nonarchimedeanLocalField_henselianLocalRing _

private theorem completionReduction_ne_zero_iff_isUnit
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : CompletedIntegers v) : completionReduction v x ≠ 0 ↔ IsUnit x := by
  rw [← (completedResidueEquiv v).injective.ne_iff, map_zero,
    completedResidueEquiv_apply_completionReduction, IsLocalRing.residue_ne_zero_iff_isUnit]

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]

private theorem exists_integral_unit_norm_of_principal_quadratic
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hd : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 2)
    (u : (v.adicCompletion K)ˣ) (hu : u ∈ unitsLevel v 1) :
    ∃ y : (w.adicCompletion L)ˣ, y ∈ unitsLevel w 0 ∧
      Units.map (Algebra.norm (v.adicCompletion K)) y = u := by
  letI := v.isMaximal
  letI := w.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field w.asIdeal
  letI : Finite (𝓞 L ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  letI := henselianLocalRing_completedIntegers v
  obtain ⟨r, hr⟩ := Algebra.trace_surjective (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal) 1
  obtain ⟨θ, hθ⟩ := ((completedResidueEquiv w).symm.surjective.comp
    (IsLocalRing.residue_surjective (R := CompletedIntegers w))) r
  change completionReduction w θ = r at hθ
  have hr0 : r ≠ 0 := fun h => by rw [h, map_zero] at hr; exact zero_ne_one hr
  have ha : IsUnit (completedIntegerNorm v w θ) := by
    apply (completionReduction_ne_zero_iff_isUnit v _).mp
    rw [completionReduction_norm_of_unramified v w he, hθ]
    exact Algebra.norm_ne_zero_iff.mpr hr0
  have hb : IsUnit (completedIntegerTrace v w θ) := by
    apply (completionReduction_ne_zero_iff_isUnit v _).mp
    rw [completionReduction_trace_of_unramified v w he, hθ, hr]
    exact one_ne_zero
  have hval := mem_unitsLevel.mp hu
  let u' : CompletedIntegers v := ⟨u.val, hval.1.le⟩
  have hu' : 1 - u' ∈ IsLocalRing.maximalIdeal (CompletedIntegers v) := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_sub, sub_eq_zero]
    change IsLocalRing.residue _ 1 = IsLocalRing.residue _ u'
    apply (completedResidueEquiv v).symm.injective
    change completionReduction v 1 = completionReduction v u'
    apply (completionReduction_eq_iff v _ _).mpr
    change Valued.v (1 - u.val) < 1
    rw [Valuation.map_sub_swap]
    exact (mem_unitsLevel_one_iff_lt_one v u).mp hu
  obtain ⟨t, ht, htNorm⟩ := exists_quadratic_hensel_root ha.unit hb.unit u' hu'
  let y' : CompletedIntegers w := 1 + completedIntegerAlgebraMap v w t * θ
  have hyt : completionReduction v t = 0 := by
    change (completedResidueEquiv v).symm (IsLocalRing.residue _ t) = 0
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr ht, map_zero]
  have hy : IsUnit y' := by
    apply (completionReduction_ne_zero_iff_isUnit w _).mp
    simp only [y', map_add, map_one, map_mul, completionReduction_algebraMap, hyt, map_zero,
      zero_mul, add_zero]
    exact one_ne_zero
  let y := (unitsLevelZeroEquivIntegerUnits w).symm hy.unit
  have hyval : y.val.val = 1 + algebraMap (v.adicCompletion K) (w.adicCompletion L) t.val * θ.val := by
    have h := unitsLevelZeroEquivIntegerUnits_val w y
    rw [show unitsLevelZeroEquivIntegerUnits w y = hy.unit from MulEquiv.apply_symm_apply _ _,
      IsUnit.unit_spec] at h
    exact h.symm
  refine ⟨y.val, y.2, Units.ext ?_⟩
  rw [Units.coe_map, hyval, norm_one_add_algebraMap_mul_quadratic _ _ hd]
  have hj := congrArg Subtype.val htNorm
  rw [IsUnit.unit_spec, IsUnit.unit_spec] at hj
  exact hj

theorem exists_integral_norm_unit_of_unramified_quadratic
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hd : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 2)
    (u : (v.adicCompletion K)ˣ) (hu : u ∈ unitsLevel v 0) :
    ∃ y : (w.adicCompletion L)ˣ, y ∈ unitsLevel w 0 ∧
      Units.map (Algebra.norm (v.adicCompletion K)) y = u := by
  let N := Units.map (Algebra.norm (v.adicCompletion K) : w.adicCompletion L →* v.adicCompletion K)
  obtain ⟨y, hy, hp⟩ := exists_norm_lift_of_residueUnit v w he u hu
  obtain ⟨z, hz, hN⟩ := exists_integral_unit_norm_of_principal_quadratic v w he hd (u / N y) hp
  exact ⟨z * y, mul_mem hz hy, by rw [map_mul, hN, div_mul_cancel]⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_integral_norm_unit_of_unramified_quadratic
