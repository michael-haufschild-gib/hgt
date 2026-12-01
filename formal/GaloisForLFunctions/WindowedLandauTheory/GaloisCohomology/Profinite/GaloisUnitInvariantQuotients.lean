import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisOpenNormalFixedFields
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.KummerSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! The invariant units and their quotient action are the units of the finite fixed field. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField

universe u

section ULiftInt

def uliftIntLinearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    A ≃ₗ[ULift.{u} ℤ] B :=
  { uliftIntLinearMap.{u} e.toAddMonoidHom with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

@[simp]
theorem uliftIntLinearEquiv_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (x : A) : uliftIntLinearEquiv.{u} e x = e x :=
  rfl

end ULiftInt

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

section Units

variable (H : Subgroup Gal(L/K))

theorem mem_fixedField_of_mem_invariants_galUnits {v : Additive Lˣ}
    (hv : v ∈ Representation.invariants ((galUnits.{u} K L).ρ.comp H.subtype)) :
    ((Additive.toMul v : Lˣ) : L) ∈ fixedField H :=
  (mem_fixedField_iff _ _).2 fun σ hσ =>
    congrArg (fun w : Additive Lˣ => ((Additive.toMul w : Lˣ) : L)) (hv ⟨σ, hσ⟩)

noncomputable def invariantsGalUnitsAddEquiv :
    Representation.invariants ((galUnits.{u} K L).ρ.comp H.subtype) ≃+
      Additive (fixedField H)ˣ where
  toFun v := Additive.ofMul (Units.mk0 ⟨_, mem_fixedField_of_mem_invariants_galUnits H v.2⟩
    fun h => (Additive.toMul (α := Lˣ) v.1).ne_zero (congrArg Subtype.val h))
  invFun y := ⟨Additive.ofMul (Units.map ((algebraMap (fixedField H) L : _ →+* L) : _ →* L)
      (Additive.toMul y)), fun σ => Additive.toMul.injective (Units.ext
        ((mem_fixedField_iff _ _).1 ((Additive.toMul y : (fixedField H)ˣ) : fixedField H).2
          σ σ.2))⟩
  left_inv _ := Subtype.ext (Additive.toMul.injective (Units.ext rfl))
  right_inv _ := Additive.toMul.injective (Units.ext (Subtype.ext rfl))
  map_add' _ _ := Additive.toMul.injective (Units.ext (Subtype.ext rfl))

@[simp]
theorem coe_invariantsGalUnitsAddEquiv_apply
    (v : Representation.invariants ((galUnits.{u} K L).ρ.comp H.subtype)) :
    (((Additive.toMul (invariantsGalUnitsAddEquiv H v) : (fixedField H)ˣ) : fixedField H) : L) =
      ((Additive.toMul (α := Lˣ) v.1 : Lˣ) : L) :=
  rfl

variable [IsGalois K L]

theorem invariantsGalUnitsAddEquiv_quotientToInvariants (U : OpenNormalSubgroup Gal(L/K))
    (q : Gal(L/K) ⧸ (U : Subgroup Gal(L/K)))
    (v : Representation.invariants ((galUnits.{u} K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
    invariantsGalUnitsAddEquiv (U : Subgroup Gal(L/K))
        (((galUnits.{u} K L).quotientToInvariants (U : Subgroup Gal(L/K))).ρ q v) =
      (galUnits.{u} K (fixedField (U : Subgroup Gal(L/K)))).ρ (quotientEquivGal U q)
        (invariantsGalUnitsAddEquiv (U : Subgroup Gal(L/K)) v) := by
  induction q using QuotientGroup.induction_on with
  | H σ =>
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    exact (quotientEquivGal_mk_apply U σ
      ⟨_, mem_fixedField_of_mem_invariants_galUnits (U : Subgroup Gal(L/K)) v.2⟩).symm

noncomputable def groupCohomologyQuotientGalUnitsIso (U : OpenNormalSubgroup Gal(L/K)) (n : ℕ) :
    groupCohomology ((galUnits.{u} K L).quotientToInvariants (U : Subgroup Gal(L/K))) n ≅
      groupCohomology (galUnits.{u} K (fixedField (U : Subgroup Gal(L/K)))) n :=
  groupCohomology.mapIso (quotientEquivGal U)
    (uliftIntLinearEquiv (invariantsGalUnitsAddEquiv (U : Subgroup Gal(L/K))))
    (fun q => LinearMap.ext fun v => invariantsGalUnitsAddEquiv_quotientToInvariants U q v) n

end Units

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.groupCohomologyQuotientGalUnitsIso
