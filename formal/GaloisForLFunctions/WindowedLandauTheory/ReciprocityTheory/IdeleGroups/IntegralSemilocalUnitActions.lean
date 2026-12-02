import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalDecompositionActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleLocalProduct
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionResidueCardinality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalGaloisUnitActions

/-! The semilocal Galois action preserves the integral units at every
finite coordinate. The stabilizer action agrees with the local action
on the units of the valuation ring. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GroundTheory.LocalField
open scoped ValuativeRel GlobalTheory.Reciprocity.AdicLiesOver
open scoped GlobalTheory.CompanionTheory.LocalField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem mapsTo_units {A B : Type*} [Monoid A] [Monoid B]
    (S : Submonoid A) (T : Submonoid B) (f : A →* B)
    (hf : ∀ a ∈ S, f a ∈ T) (x : Aˣ) (hx : x ∈ S.units) :
    Units.map f x ∈ T.units := by
  obtain ⟨ha, hb⟩ := (S.mem_units_iff x).mp hx
  refine T.mem_units_of_val_mem_inv_val_mem (hf _ ha) ?_
  rw [← map_inv]
  exact hf _ hb

theorem finiteConjugateMap_mem_integralLocalUnits (σ : Gal(L/K))
    (w : HeightOneSpectrum (𝓞 L)) (x : integralLocalUnits (comapFinitePlace σ w)) :
    Units.map (finiteConjugateMap σ w) x.val ∈ integralLocalUnits w := by
  let u := comapFinitePlace σ w
  let S : Submonoid (u.adicCompletion L) := Submonoid.ofClass (u.adicCompletionIntegers L)
  let T : Submonoid (w.adicCompletion L) := Submonoid.ofClass (w.adicCompletionIntegers L)
  have hf (a : u.adicCompletion L) (ha : a ∈ S) : finiteConjugateMap σ w a ∈ T := by
    change a ∈ u.adicCompletionIntegers L at ha
    change finiteConjugateMap σ w a ∈ w.adicCompletionIntegers L
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 L) L w).2
      ((valued_finiteConjugateMap σ w a).symm ▸ (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 L) L u).1 ha)
  exact mapsTo_units S T (finiteConjugateMap σ w).toMonoidHom hf x.val x.prop

abbrev IntegralUnitsAbove (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) := (w : finitePlacesAbove L v) → integralLocalUnits w.val

def integralUnitsAboveIncl (v : HeightOneSpectrum (𝓞 K)) :
    IntegralUnitsAbove L v →* FiniteUnitsAbove L v where
  toFun x w := (x w).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem integralUnitsAboveIncl_injective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective (integralUnitsAboveIncl (L := L) v) :=
  fun _ _ h => funext fun w => Subtype.ext (congrFun h w)

private def smulIntegralAbove (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (x : IntegralUnitsAbove L v) : IntegralUnitsAbove L v := fun w => by
  let y := x (finiteConjugatePlace v σ w)
  let z : (w.val.adicCompletion L)ˣ := Units.map (finiteConjugateMap σ w.val) y.val
  have hz : z ∈ integralLocalUnits w.val :=
    finiteConjugateMap_mem_integralLocalUnits σ w.val y
  exact (⟨z, hz⟩ : integralLocalUnits w.val)

private theorem integralUnitsAboveIncl_smul' (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (x : IntegralUnitsAbove L v) :
    integralUnitsAboveIncl v (smulIntegralAbove v σ x) = σ • integralUnitsAboveIncl v x := by
  funext w
  apply Units.ext
  exact (coe_finiteUnitsAbove_smul v σ (integralUnitsAboveIncl v x) w).symm

scoped instance integralUnitsAboveAction (v : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction Gal(L/K) (IntegralUnitsAbove L v) := by
  letI : SMul Gal(L/K) (IntegralUnitsAbove L v) := ⟨smulIntegralAbove v⟩
  exact (integralUnitsAboveIncl_injective v).mulDistribMulAction (integralUnitsAboveIncl v)
    (integralUnitsAboveIncl_smul' v)

theorem integralUnitsAboveIncl_smul (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (x : IntegralUnitsAbove L v) :
    integralUnitsAboveIncl v (σ • x) = σ • integralUnitsAboveIncl v x :=
  integralUnitsAboveIncl_smul' v σ x

def integralLocalUnitsEquiv (w : HeightOneSpectrum (𝓞 L)) :
    integralLocalUnits w ≃* 𝒪[w.adicCompletion L]ˣ :=
  ((Submonoid.ofClass (w.adicCompletionIntegers L)).unitsEquivUnitsType).trans
    (Units.mapEquiv (GlobalTheory.CompanionTheory.LocalField.completionIntegerEquiv w).symm.toMulEquiv)

@[simp] theorem coe_integralLocalUnitsEquiv (w : HeightOneSpectrum (𝓞 L)) (u : integralLocalUnits w) :
    (((integralLocalUnitsEquiv w u : 𝒪[w.adicCompletion L]ˣ) : 𝒪[w.adicCompletion L]) :
      w.adicCompletion L) = (u.val : w.adicCompletion L) :=
  rfl

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.integralUnitsAboveIncl_smul
#print axioms GlobalTheory.Reciprocity.coe_integralLocalUnitsEquiv
