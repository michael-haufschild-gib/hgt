import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RestrictedIdeleCohomologyDescent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GroupCohomologyProducts
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleProductOverBase

/-! The cohomology of restricted ideles is a product over the infinite places, the selected finite places, and the integral factors at the remaining places. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity GaloisForLFunctions
open IdeleGroup
open scoped GlobalTheory.Reciprocity

attribute [local instance] primeMulAction

abbrev RestrictedIdeleIndex (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Type :=
  InfinitePlace K ⊕ ({v : HeightOneSpectrum (𝓞 K) // v ∈ S} ⊕
    {v : HeightOneSpectrum (𝓞 K) // v ∉ S})

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

def restrictedPlaceRep : RestrictedIdeleIndex K S → Rep ℤ G
  | .inl v => Rep.ofMulDistribMulAction G (InfiniteUnitsAbove L v)
  | .inr (.inl v) => Rep.ofMulDistribMulAction G (FiniteUnitsAbove L v.val)
  | .inr (.inr v) => Rep.ofMulDistribMulAction G (IntegralUnitsAbove L v.val)

local notation "T" => galoisPrimesAbove K L S
local instance : MulDistribMulAction G (sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L)))) := sIdelesGaloisAction T

private def toRestrictedIdele (x : restrictedIdeleRep K L S) : sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L))) :=
  ⟨x.val.toMul, x.property⟩

private def restrictedCoordinate (x : restrictedIdeleRep K L S) :
    (i : RestrictedIdeleIndex K S) → restrictedPlaceRep K L S i
  | .inl v => Additive.ofMul ((sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S x)).1 v)
  | .inr (.inl v) =>
    Additive.ofMul ((sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S x)).2.1 v)
  | .inr (.inr v) =>
    Additive.ofMul ((sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S x)).2.2 v)

def restrictedIdelePlaceProj (i : RestrictedIdeleIndex K S) :
    restrictedIdeleRep K L S ⟶ restrictedPlaceRep K L S i := by
  let A := restrictedIdeleRep K L S
  let B := restrictedPlaceRep K L S i
  letI : Module ℤ A := A.hV2
  letI : Module ℤ B := B.hV2
  let f : A →+ B :=
    { toFun := fun x => restrictedCoordinate K L S x i
      map_zero' := by
        have h : sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S 0) = 1 :=
          map_one (sIdelesBaseProductEquiv (K := K) (L := L) S)
        rcases i with v | v | v <;> simp only [restrictedCoordinate, h] <;> rfl
      map_add' := by
        intro x y
        have h : sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S (x + y)) =
            sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S x) *
              sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S y) :=
          map_mul (sIdelesBaseProductEquiv (K := K) (L := L) S) _ _
        rcases i with v | v | v <;> simp only [restrictedCoordinate, h] <;> rfl }
  let fL : A →ₗ[ℤ] B :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => by
        change f (A.hV2.smul a x) = B.hV2.smul a (f x)
        rw [int_smul_eq_zsmul A.hV2, int_smul_eq_zsmul B.hV2]
        exact map_zsmul f a x }
  refine ConcreteCategory.ofHom (C := Rep ℤ G) (X := A) (Y := B) ⟨fL, ?_⟩
  intro σ
  apply LinearMap.ext
  intro x
  have h := sIdelesBaseProductEquiv_smul (K := K) (L := L) S σ (toRestrictedIdele K L S x)
  change sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S (A.ρ σ x)) = _ at h
  change restrictedCoordinate K L S (A.ρ σ x) i = B.ρ σ (restrictedCoordinate K L S x i)
  rcases i with v | v | v <;> simp only [restrictedCoordinate, h] <;> rfl

theorem restrictedIdelePlaceProj_bijective :
    Function.Bijective fun (x : restrictedIdeleRep K L S) (i : RestrictedIdeleIndex K S) =>
      (restrictedIdelePlaceProj K L S i).hom x := by
  constructor
  · intro x y h
    have hxy : sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S x) =
        sIdelesBaseProductEquiv (K := K) (L := L) S (toRestrictedIdele K L S y) := by
      refine Prod.ext (funext fun v => congrFun h (.inl v)) ?_
      exact Prod.ext (funext fun v => congrFun h (.inr (.inl v)))
        (funext fun v => congrFun h (.inr (.inr v)))
    exact Subtype.ext (congrArg Subtype.val ((sIdelesBaseProductEquiv (K := K) (L := L) S).injective hxy))
  · intro z
    let x : sIdelesBaseProduct (K := K) (L := L) S :=
      (fun v => (z (.inl v)).toMul, fun v => (z (.inr (.inl v))).toMul,
        fun v => (z (.inr (.inr v))).toMul)
    let y := (sIdelesBaseProductEquiv (K := K) (L := L) S).symm x
    refine ⟨⟨Additive.ofMul y.val, y.property⟩, funext fun i => ?_⟩
    have h : sIdelesBaseProductEquiv (K := K) (L := L) S
        (toRestrictedIdele K L S ⟨Additive.ofMul y.val, y.property⟩) = x :=
      (sIdelesBaseProductEquiv (K := K) (L := L) S).apply_symm_apply x
    change restrictedCoordinate K L S ⟨Additive.ofMul y.val, y.property⟩ i = z i
    rcases i with v | v | v <;> simp only [restrictedCoordinate, h] <;> rfl

local instance : DiscreteTopology G :=
  krullTopology_discreteTopology_of_finiteDimensional K L

local instance (A : Rep ℤ G) : IsDiscreteRep A := ⟨fun _ => isOpen_discrete _⟩

theorem restrictedIdeleCohomologyPlaceProj_bijective (n : ℕ) :
    Function.Bijective fun (x : cohomology (restrictedIdeleRep K L S) n)
      (i : RestrictedIdeleIndex K S) => (cohomologyMap (restrictedIdelePlaceProj K L S i) n).hom x :=
  cohomology_pi_bijective (restrictedIdelePlaceProj K L S)
    (restrictedIdelePlaceProj_bijective K L S) n

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.restrictedIdeleCohomologyPlaceProj_bijective
