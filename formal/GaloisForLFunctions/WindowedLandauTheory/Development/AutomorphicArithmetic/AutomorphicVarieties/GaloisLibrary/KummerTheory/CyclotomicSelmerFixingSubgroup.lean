import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.AbsoluteValuationSelmer
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.ContinuousPadicQuotientAction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CohomologyContinuousGroupEquiv
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbsoluteFixingSubgroupTopology

/-! The cyclotomic Selmer group of a number field can be computed on
its fixing subgroup in the rational absolute Galois group. The
local subgroups there are intersections with a single valuation
family independent of the number field. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.GaloisCohomology WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Two
open scoped Pointwise Classical

namespace UpperTheory.V.LDataCardLeFinrank

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (l : ℕ) [Fact l.Prime]

def absoluteQzTwist (e : ℤ) : Representation ℤ_[l] (G F Ω) (QZ l) :=
  scalRep (QZ l) (cycZ F Ω l ^ (-e))

theorem contAction_absoluteQzTwist (e : ℤ) : ContAction (absoluteQzTwist F Ω l e) :=
  continuous_padicQuotient_scalar_action l _ _ <|
    Units.continuous_val.comp ((continuous_cycZ F Ω l).zpow (-e))

variable {F Ω l} [IsAlgClosure F Ω]

theorem qzTw_comp_toGS (D : LData F Ω l) (e : ℤ) :
    (qzTw D e).comp (toGS Ω _) = absoluteQzTwist F Ω l e := by
  have h (g : G F Ω) : D.chi (toGS Ω _ g) = cycZ F Ω l g :=
    DFunLike.congr_fun D.hchi g
  ext g x
  change (((D.chi (toGS Ω _ g) ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x) =
    (((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x)
  rw [h]

theorem shaLen_eq_absoluteSelmer (D : LData F Ω l) (e : ℤ) :
    shaLen D e = Module.length ℤ_[l] (absoluteSelmer (absoluteQzTwist F Ω l e) (Above F l)) := by
  let f := resH1 (qzTw D e) (toGS Ω _) (continuous_toGS Ω _)
  have hinj : Function.Injective f := resH1_injective_of_surjective (qzTw D e) _ _
    QuotientGroup.mk_surjective
  have he := map_sha1_inflation D.S D.A D.hA (qzTw D e) (contAction_qzTw D e)
  change (Sha D e).map f = absoluteSelmer ((qzTw D e).comp (toGS Ω _)) (D.S : Set _) at he
  calc
    shaLen D e = Module.length ℤ_[l] ((Sha D e).map f) :=
      (Submodule.equivMapOfInjective f hinj (Sha D e)).length_eq
    _ = _ := by rw [he, qzTw_comp_toGS, D.hS]

variable [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [IsScalarTower ℚ F Ω]

private theorem valuationSelmerSubgroup_comap (A : ValuationSubring Ω) :
    ((valuationSelmerSubgroup ℚ l A).subgroupOf (galOf ℚ F Ω)).comap
      (galOfContinuousMulEquiv ℚ F Ω).toMonoidHom = valuationSelmerSubgroup F l A := by
  by_cases h : A.valuation (l : Ω) < 1
  · rw [valuationSelmerSubgroup, if_pos h, valuationSelmerSubgroup, if_pos h]
    ext σ
    exact Iff.rfl
  · rw [valuationSelmerSubgroup, if_neg h, valuationSelmerSubgroup, if_neg h]
    ext σ
    exact Iff.rfl

def fixingSelmer (e : ℤ) (U : Subgroup (G ℚ Ω)) :
    Submodule ℤ_[l] (H1 ((absoluteQzTwist ℚ Ω l e).comp U.subtype)) :=
  Sha1 ((absoluteQzTwist ℚ Ω l e).comp U.subtype)
    (fun A : ValuationSubring Ω => ((valuationSelmerSubgroup ℚ l A).subgroupOf U).subtype)
    (fun _ => continuous_subtype_val)

theorem shaLen_eq_fixingSelmer (D : LData F Ω l) (e : ℤ) :
    shaLen D e = Module.length ℤ_[l] (fixingSelmer (l := l) e (galOf ℚ F Ω)) := by
  rw [shaLen_eq_absoluteSelmer, absoluteSelmer_eq_valuationSelmer]
  symm
  let U := galOf ℚ F Ω
  let u := galOfContinuousMulEquiv ℚ F Ω
  let ρ := (absoluteQzTwist ℚ Ω l e).comp U.subtype
  have hρ : ρ.comp u.toMonoidHom = absoluteQzTwist F Ω l e := by
    ext σ x
    rfl
  have hc := length_sha1_eq_of_continuousMulEquiv ρ u
    (fun A : ValuationSubring Ω => (valuationSelmerSubgroup ℚ l A).subgroupOf U)
  rw [hρ] at hc
  let φ (J : ValuationSubring Ω → Subgroup (G F Ω)) :=
    Module.length ℤ_[l] (Sha1 (absoluteQzTwist F Ω l e)
      (fun A => (J A).subtype) (fun _ => continuous_subtype_val))
  have hJ : (fun A : ValuationSubring Ω =>
      ((valuationSelmerSubgroup ℚ l A).subgroupOf U).comap u.toMonoidHom) =
        valuationSelmerSubgroup F l := funext (valuationSelmerSubgroup_comap (F := F) (l := l))
  exact hc.trans (congrArg φ hJ)

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.shaLen_eq_fixingSelmer
