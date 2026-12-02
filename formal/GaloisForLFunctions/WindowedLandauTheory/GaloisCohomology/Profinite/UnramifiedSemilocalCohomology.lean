import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionValuativeExtension
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OrbitCohomologyShapiro
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedIntegralCohomology
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IntegralSemilocalUnitActions

/-! Shapiro reduces integral semilocal cohomology to the local integral units at a place above the base. An unramified place therefore contributes zero in positive degrees. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open CategoryTheory NumberField IsDedekindDomain IdeleGroup
open GroundTheory.ProfCoh GroundTheory.Global GroundTheory.LocalField
open scoped Pointwise NumberField.LiesOver ValuativeRel GlobalTheory.Reciprocity.AdicLiesOver
open scoped GlobalTheory.Reciprocity GlobalTheory.CompanionTheory.LocalField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private theorem permutesFactors_integralUnitsAbove (v : HeightOneSpectrum (𝓞 K)) :
    PermutesFactors (M := fun w : finitePlacesAbove L v => Additive (integralLocalUnits w.val))
      (Representation.ofMulDistribMulAction Gal(L/K) (IntegralUnitsAbove L v)) := by
  intro g f w hf
  let x : IntegralUnitsAbove L v := f
  change (g • x) (g • w) = 1
  apply Subtype.ext
  apply Units.ext
  change ((integralUnitsAboveIncl v (g • x) (g • w)) :
    (g • w).val.adicCompletion L) = 1
  have hw : finiteConjugatePlace v g (g • w) = w := by
    simpa only [inv_inv] using (show finiteConjugatePlace v (g⁻¹)⁻¹ (g • w) = w
      from inv_smul_smul g w)
  change (f w).toMul = 1 at hf
  have hf' : (f (finiteConjugatePlace v g (g • w))).toMul = 1 := hw.symm ▸ hf
  rw [integralUnitsAboveIncl_smul, coe_finiteUnitsAbove_smul]
  change finiteConjugateMap g (g • w).val
    ((f (finiteConjugatePlace v g (g • w))).toMul.val : _) = 1
  rw [hf']
  exact map_one _

theorem isZero_groupCohomology_integralUnitsAbove_of_unramified
    (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)
    (he : w.val.asIdeal.ramificationIdx (𝓞 K) = 1) (n : ℕ) [NeZero n] :
    Limits.IsZero (groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) (IntegralUnitsAbove L v)) n) := by
  classical
  let ρ : Representation ℤ Gal(L/K)
      (∀ w : finitePlacesAbove L v, Additive (integralLocalUnits w.val)) :=
    Representation.ofMulDistribMulAction Gal(L/K) (IntegralUnitsAbove L v)
  let D := MulAction.stabilizer Gal(L/K) w.val.asIdeal
  let e := decompositionMulEquiv v w.val
  let u := integralLocalUnitsEquiv w.val
  let hρ := permutesFactors_integralUnitsAbove (L := L) v
  let hD := mem_finiteStabilizer_iff v w
  let τ := stabRep ρ hρ w D hD
  have hc (d : D) : u.toAdditive.toIntLinearEquiv.toLinearMap.comp (τ d) =
      ((Representation.ofMulDistribMulAction Gal(w.val.adicCompletion L/v.adicCompletion K)
        𝒪[w.val.adicCompletion L]ˣ) (e d)).comp u.toAdditive.toIntLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    change (((u (τ d x).toMul : 𝒪[w.val.adicCompletion L]ˣ) :
      𝒪[w.val.adicCompletion L]) : w.val.adicCompletion L) =
      ((((e d) • u x.toMul : 𝒪[w.val.adicCompletion L]ˣ) :
        𝒪[w.val.adicCompletion L]) : w.val.adicCompletion L)
    rw [coe_smul_integerUnits, coe_integralLocalUnitsEquiv, coe_integralLocalUnitsEquiv]
    let y := (Pi.single w x : ∀ q : finitePlacesAbove L v, Additive (integralLocalUnits q.val))
    have hy : y w = x := by simp only [y, Pi.single_eq_same]
    have hτ := apply_base_eq_stabRep hρ hD d y
    rw [hy] at hτ
    change ρ d.val y w = τ d x at hτ
    rw [← hτ]
    let z : IntegralUnitsAbove L v := y
    change (integralUnitsAboveIncl v (d.val • z) w : w.val.adicCompletion L) = _
    rw [integralUnitsAboveIncl_smul]
    exact (coe_finiteUnitsAbove_stabilizer v w d (integralUnitsAboveIncl v z)).trans
      (congrArg (fun a : Additive (integralLocalUnits w.val) =>
        e d (a.toMul.val : w.val.adicCompletion L)) hy)
  have hloc : ramificationIndex (v.adicCompletion K) (w.val.adicCompletion L) = 1 :=
    (ramificationIndex_adicCompletion v w.val).trans he
  exact (isZero_groupCohomology_integerUnits_of_unramified hloc n).of_iso
    (orbitGroupCohomologyIso hρ hD n ≪≫ groupCohomology.mapIso e u.toAdditive.toIntLinearEquiv hc n)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.isZero_groupCohomology_integralUnitsAbove_of_unramified
