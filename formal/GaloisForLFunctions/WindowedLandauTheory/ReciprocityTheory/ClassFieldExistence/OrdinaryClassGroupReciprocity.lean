import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.GlobalIdelicArtinOnClasses
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.GlobalArtinInertiaImage
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdelicRayContinuity

/-! Ordinary ideal classes are a finite unramified quotient of the absolute
Galois group. This is the finite-prime part of idelic reciprocity. -/

noncomputable section

open NumberField IsDedekindDomain GlobalTheory.Reciprocity.IdeleGroup FractionalIdeal
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open scoped nonZeroDivisors

namespace GlobalTheory.Reciprocity

variable (K : Type) [Field K] [NumberField K]

private theorem toOrdinaryClassGroup_diagonal (x : Kˣ) :
    toOrdinaryClassGroup K (diagonal K x) = 1 :=
  (toOrdinaryClassGroup_eq_one_iff K).mpr ⟨x, (toFractionalIdeal_diagonal x).symm⟩

private theorem toOrdinaryClassGroup_of_ord_zero {x : IdeleGroup K}
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), ord v x = 0) :
    toOrdinaryClassGroup K x = 1 := by
  have he : toFractionalIdeal x = 1 := toFractionalIdeal_eq_iff.mpr fun v => by
    simpa only [Units.val_one, count_one] using hx v
  change ClassGroup.mk K (toFractionalIdeal x) = 1
  rw [he, map_one]

def ideleClassToOrdinary : IdeleClassGroup K →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift _ (toOrdinaryClassGroup K) (by
    rintro _ ⟨x, rfl⟩
    exact toOrdinaryClassGroup_diagonal K x)

theorem ideleClassToOrdinary_mk (x : IdeleGroup K) :
    ideleClassToOrdinary K (IdeleClassGroup.mk K x) = toOrdinaryClassGroup K x :=
  rfl

theorem isOpen_ker_ideleClassToOrdinary :
    IsOpen ((ideleClassToOrdinary K).ker : Set (IdeleClassGroup K)) := by
  let p := IdeleClassGroup.mk K
  have hk : IsOpen ((toOrdinaryClassGroup K).ker : Set (IdeleGroup K)) :=
    Subgroup.isOpen_mono (H₁ := (toFractionalIdeal (K := K)).ker) (fun x hx => by
      change ClassGroup.mk K (toFractionalIdeal x) = 1
      rw [show toFractionalIdeal x = 1 from hx, map_one]) (IdeleRay.isOpen_ker_toFractionalIdeal (K := K))
  have hpre : p ⁻¹' ((ideleClassToOrdinary K).ker : Set (IdeleClassGroup K)) =
      ((toOrdinaryClassGroup K).ker : Set (IdeleGroup K)) := rfl
  have himage : p '' (p ⁻¹' ((ideleClassToOrdinary K).ker : Set (IdeleClassGroup K))) =
      ((ideleClassToOrdinary K).ker : Set (IdeleClassGroup K)) :=
    Set.image_preimage_eq _ (IdeleClassGroup.mk_surjective K)
  exact himage ▸ IdeleClassGroup.isOpenMap_mk K _ (hpre.symm ▸ hk)

private theorem archPositive_le_ordinaryKer :
    (archPositive K).map (IdeleClassGroup.mk K) ≤ (ideleClassToOrdinary K).ker := by
  rintro _ ⟨x, hx, rfl⟩
  change toOrdinaryClassGroup K x = 1
  apply toOrdinaryClassGroup_of_ord_zero
  intro v
  have he : toFinite K x = 1 := hx.1
  change -WithZero.log (Valued.v ((x : (AdeleRing (𝓞 K) K)).2 v)) = 0
  have e : (x : (AdeleRing (𝓞 K) K)).2 v = 1 :=
    congrArg (fun u => (u.val : FiniteAdeleRing (𝓞 K) K) v) he
  rw [e, map_one, WithZero.log_one, neg_zero]

variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

theorem exists_ordinaryClassArtinFactor
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (ha : IsOpenQuotientMap a) (hm : MatchesFiniteIdelicArtin K Ω a) :
    ∃ c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K),
      IsOpen (c.ker : Set Gal(maximalAbelianExtension K Ω/K)) ∧
      c.comp (a.comp (ideleClassToCompact K)) = ideleClassToOrdinary K := by
  let b := a.comp (ideleClassToCompact K)
  have hb : IsOpenQuotientMap b :=
    ha.comp (isOpenQuotientMap_ideleClassToCompact K)
  have hker : b.ker ≤ (ideleClassToOrdinary K).ker := by
    rw [show b.ker = ((archPositive K).map (IdeleClassGroup.mk K)).topologicalClosure from
      ordinary_globalArtin_ker_eq_archPositive_closure K Ω a ha.continuous hm]
    exact Subgroup.topologicalClosure_minimal _ (archPositive_le_ordinaryKer K)
      (Subgroup.isClosed_of_isOpen _ (isOpen_ker_ideleClassToOrdinary K))
  let e := b.liftOfRightInverse (Function.surjInv hb.surjective)
    (Function.rightInverse_surjInv hb.surjective) (G₃ := ClassGroup (𝓞 K))
  let c := e ⟨ideleClassToOrdinary K, hker⟩
  have hc : c.comp b = ideleClassToOrdinary K :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  have hcopen : IsOpen (c.ker : Set Gal(maximalAbelianExtension K Ω/K)) := by
    have hpre : b ⁻¹' (c.ker : Set Gal(maximalAbelianExtension K Ω/K)) =
        ((ideleClassToOrdinary K).ker : Set (IdeleClassGroup K)) := by
      rw [← hc]
      rfl
    have hs := Set.image_preimage_eq (c.ker : Set Gal(maximalAbelianExtension K Ω/K)) hb.surjective
    exact hs ▸ hb.isOpenMap _ (hpre.symm ▸ isOpen_ker_ideleClassToOrdinary K)
  exact ⟨c, hcopen, hc⟩

theorem ordinaryClassArtinFactor_properties
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (ha : IsOpenQuotientMap a) (hm : MatchesFiniteIdelicArtin K Ω a)
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (hcopen : IsOpen (c.ker : Set Gal(maximalAbelianExtension K Ω/K)))
    (hc : c.comp (a.comp (ideleClassToCompact K)) = ideleClassToOrdinary K) :
    Function.Surjective (c.comp (toMaxAb K Ω)) ∧
      IsOpen ((c.comp (toMaxAb K Ω)).ker : Set Gal(Ω/K)) ∧
      ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)),
        IsPlaceOver A v → ∀ σ ∈ Ine (F := K) A, (c.comp (toMaxAb K Ω)) σ = 1 := by
  let b := a.comp (ideleClassToCompact K)
  refine ⟨?_, hcopen.preimage (continuous_toMaxAb K Ω), ?_⟩
  · have hcs : Function.Surjective c := by
      intro y
      obtain ⟨x, hx⟩ := toOrdinaryClassGroup_surjective K y
      refine ⟨b (IdeleClassGroup.mk K x), ?_⟩
      change (c.comp b) (IdeleClassGroup.mk K x) = y
      rw [hc, ideleClassToOrdinary_mk, hx]
    exact hcs.comp (AlgEquiv.restrictNormalHom_surjective _)
  · intro A v hv σ hσ
    obtain ⟨x, hx, h⟩ := exists_localUnit_of_Ine_artin K Ω a ha.continuous hm hv ⟨σ, hσ⟩
    change c (toMaxAb K Ω σ) = 1
    rw [← h]
    change (c.comp b) (IdeleClassGroup.mk K (finiteEmbedding v x)) = 1
    rw [hc, ideleClassToOrdinary_mk]
    apply toOrdinaryClassGroup_of_ord_zero
    intro w
    by_cases hw : w = v
    · subst w
      rw [ord_finiteEmbedding_self]
      have hval : Valued.v (x : v.adicCompletion K) = 1 := hx.1
      rw [hval, WithZero.log_one, neg_zero]
    · exact ord_finiteEmbedding_of_ne hw x

theorem exists_absoluteGaloisToClassGroup :
    ∃ f : Gal(Ω/K) →* ClassGroup (𝓞 K), Function.Surjective f ∧
      IsOpen (f.ker : Set Gal(Ω/K)) ∧
      ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)),
        IsPlaceOver A v → ∀ σ ∈ Ine (F := K) A, f σ = 1 := by
  obtain ⟨a, ha, hm⟩ := exists_open_quotient_global_idelic_artin K Ω
  obtain ⟨c, hcopen, hc⟩ := exists_ordinaryClassArtinFactor K Ω a ha hm
  exact ⟨c.comp (toMaxAb K Ω), ordinaryClassArtinFactor_properties K Ω a ha hm c hcopen hc⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_absoluteGaloisToClassGroup
