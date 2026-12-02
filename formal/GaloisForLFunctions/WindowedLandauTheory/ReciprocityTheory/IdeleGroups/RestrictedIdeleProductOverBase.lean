import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IntegralSemilocalUnitActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleGaloisActions

/-! Grouping the restricted idele coordinates by the place below
them gives an equivariant product over the places of the base field. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GaloisForLFunctions GroundTheory.ProfCoh
open scoped NumberField.LiesOver GlobalTheory.Reciprocity

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private def piEquivOverSigma {X Y : Type*} {Z : Y → Type*}
    (e : (Σ y, Z y) ≃ X) (U : X → Type*) [∀ x, Monoid (U x)] :
    (∀ x, U x) ≃* ∀ y (z : Z y), U (e ⟨y, z⟩) where
  toEquiv := (Equiv.piCongrLeft U e).symm.trans (Equiv.piCurry (fun y z => U (e ⟨y, z⟩)))
  map_mul' x y := by ext; rfl

private def infinitePlacesSigmaEquiv :
    (Σ v : InfinitePlace K, infinitePlacesAbove L v) ≃ InfinitePlace L :=
  Equiv.ofBijective (fun p => p.2.val) ⟨by
    rintro ⟨v, w⟩ ⟨u, z⟩ h
    have hw := InfinitePlace.LiesOver.comap_eq w.val v
    have hz := InfinitePlace.LiesOver.comap_eq z.val u
    have huv : v = u := hw.symm.trans
      ((congrArg (fun q : InfinitePlace L => q.comap (algebraMap K L)) h).trans hz)
    subst u
    exact congrArg (Sigma.mk v) (Subtype.ext h), by
    intro w
    let v := w.comap (algebraMap K L)
    exact ⟨⟨v, ⟨w, (mem_infinitePlacesAbove L v w).mpr ⟨rfl⟩⟩⟩, rfl⟩⟩

private def finitePlacesSigmaEquiv (S : Set (HeightOneSpectrum (𝓞 K))) :
    (Σ v : S, finitePlacesAbove L v.val) ≃
      {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) ∈ S} :=
  Equiv.ofBijective (fun p => ⟨p.2.val, by
    rw [(finitePlace_under_eq_iff p.2.val p.1.val).mpr inferInstance]
    exact p.1.2⟩) ⟨by
    rintro ⟨v, w⟩ ⟨u, z⟩ h
    have hw := (finitePlace_under_eq_iff w.val v.val).mpr inferInstance
    have hz := (finitePlace_under_eq_iff z.val u.val).mpr inferInstance
    have hval : w.val = z.val := congrArg Subtype.val h
    have huv : v = u := Subtype.ext (hw.symm.trans
      ((congrArg (fun q : HeightOneSpectrum (𝓞 L) => q.under (𝓞 K)) hval).trans hz))
    subst u
    exact congrArg (Sigma.mk v) (Subtype.ext hval), by
    intro w
    let v : S := ⟨w.val.under (𝓞 K), w.2⟩
    exact ⟨⟨v, ⟨w.val, (mem_finitePlacesAbove L v.val w.val).mpr ⟨rfl⟩⟩⟩, Subtype.ext rfl⟩⟩

variable [IsGalois K L]

local notation "G" => Gal(L/K)
attribute [local instance] primeMulAction

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "T" => galoisPrimesAbove K L S

abbrev sIdelesBaseProduct :=
  ((v : InfinitePlace K) → InfiniteUnitsAbove L v) ×
  ((v : S) → FiniteUnitsAbove L v.val) ×
  ((v : ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) → IntegralUnitsAbove L v.val)

def sIdelesBaseProductEquiv : sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L))) ≃* sIdelesBaseProduct (K := K) (L := L) S := by
  letI : Finite ↥(T : Set (HeightOneSpectrum (𝓞 L))) := inferInstanceAs (Finite T)
  have hT : (T : Set (HeightOneSpectrum (𝓞 L))).Finite := Set.toFinite _
  exact (sIdelesLocalProductEquiv _ hT).trans
    (MulEquiv.prodCongr
      (piEquivOverSigma (infinitePlacesSigmaEquiv (K := K) (L := L)) (fun w => w.Completionˣ))
      (MulEquiv.prodCongr
        (piEquivOverSigma (finitePlacesSigmaEquiv (K := K) (L := L) (S : Set (HeightOneSpectrum (𝓞 K))))
          (fun w => (w.val.adicCompletion L)ˣ))
        (piEquivOverSigma (finitePlacesSigmaEquiv (K := K) (L := L) ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ))
          (fun w => integralLocalUnits w.val))))

local instance : MulDistribMulAction G (sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L)))) := sIdelesGaloisAction T

theorem sIdelesBaseProductEquiv_smul (σ : G) (x : sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L)))) :
    let y := sIdelesBaseProductEquiv (K := K) (L := L) S x
    sIdelesBaseProductEquiv (K := K) (L := L) S (σ • x) =
      (fun v => σ • y.1 v, fun v => σ • y.2.1 v, fun v => σ • y.2.2 v) := by
  apply Prod.ext
  · funext v w
    exact congrFun (infiniteProjAbove_smul v σ x.val) w
  · apply Prod.ext
    · funext v w
      exact congrFun (finiteProjAbove_smul v.val σ x.val) w
    · funext v w
      apply Subtype.ext
      change finiteProjAbove v.val (σ • x.val) w =
        integralUnitsAboveIncl v.val (σ • (sIdelesBaseProductEquiv (K := K) (L := L) S x).2.2 v) w
      rw [integralUnitsAboveIncl_smul]
      exact congrFun (finiteProjAbove_smul v.val σ x.val) w

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.sIdelesBaseProductEquiv_smul
