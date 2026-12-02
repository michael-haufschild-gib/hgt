import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CochainConnectingNaturality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

/-! Evaluation of a coinduced representation at the identity gives the
canonical restriction map on cohomology and identifies invariants. -/

namespace GroundTheory.GroupCoh

open CategoryTheory Limits Rep groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

noncomputable def coindEvalOne (B : Rep k S) : res S.subtype (coind S.subtype B) ⟶ B :=
  Rep.ofHom ⟨(LinearMap.proj (1 : G)).comp (Representation.coindV S.subtype B.ρ).subtype,
    fun s => by
      apply LinearMap.ext
      intro f
      change f.1 (1 * (s : G)) = B.ρ s (f.1 1)
      rw [one_mul]
      simpa only [Subgroup.subtype_apply, mul_one] using f.2 s 1⟩

@[simp]
theorem coindEvalOne_hom_apply (B : Rep k S) (f : coind S.subtype B) :
    (coindEvalOne S B).hom f = f.1 1 :=
  rfl

noncomputable def coindCohomologyEval (B : Rep k S) (n : ℕ) :
    groupCohomology (coind S.subtype B) n ⟶ groupCohomology B n :=
  groupCohomology.map S.subtype (coindEvalOne S B) n

theorem coindCohomologyEval_natural {B B' : Rep k S} (f : B ⟶ B') (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) (coindMap S.subtype f) n ≫ coindCohomologyEval S B' n =
      coindCohomologyEval S B n ≫ groupCohomology.map (MonoidHom.id S) f n := by
  unfold coindCohomologyEval
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr rfl rfl n

private theorem coindInvariant_const (B : Rep k S)
    (f : (coind S.subtype B).ρ.invariants) (x : G) : f.1.1 x = f.1.1 1 := by
  have h : f.1.1 (1 * x) = f.1.1 1 :=
    congrArg (fun φ : coind S.subtype B => φ.1 1) (f.2 x)
  rwa [one_mul] at h

private noncomputable def coindInvariantsEval (B : Rep k S) :
    (coind S.subtype B).ρ.invariants →ₗ[k] B.ρ.invariants where
  toFun f := ⟨f.1.1 1, fun s => by
    have h := f.1.2 s 1
    simp only [Subgroup.subtype_apply, mul_one] at h
    rw [← h, coindInvariant_const]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coindInvariantsEval_bijective (B : Rep k S) :
    Function.Bijective (coindInvariantsEval S B) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [coindInvariant_const, coindInvariant_const S B g]
    exact congrArg Subtype.val h
  · intro b
    exact ⟨⟨⟨fun _ => b.1, fun s _ => (b.2 s).symm⟩, fun _ => rfl⟩, rfl⟩

theorem isIso_coindCohomologyEval_zero (B : Rep k S) : IsIso (coindCohomologyEval S B 0) := by
  have h : coindCohomologyEval S B 0 ≫ (H0Iso B).hom =
      (H0Iso (coind S.subtype B)).hom ≫ ModuleCat.ofHom (coindInvariantsEval S B) := by
    apply (cancel_mono (shortComplexH0 B).f).1
    have he : (shortComplexH0 (coind S.subtype B)).f ≫ (coindEvalOne S B).toModuleCatHom =
        ModuleCat.ofHom (coindInvariantsEval S B) ≫ (shortComplexH0 B).f := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ => rfl
    have h₁ := map_H0Iso_hom_f S.subtype (coindEvalOne S B)
    have h₂ := congrArg ((H0Iso (coind S.subtype B)).hom ≫ ·) he
    exact (Category.assoc _ _ _).trans (h₁.trans (h₂.trans (Category.assoc _ _ _).symm))
  haveI : IsIso (ModuleCat.ofHom (coindInvariantsEval S B)) :=
    (LinearEquiv.ofBijective _ (coindInvariantsEval_bijective S B)).toModuleIso.isIso_hom
  haveI : IsIso (coindCohomologyEval S B 0 ≫ (H0Iso B).hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H0Iso B).hom

end GroundTheory.GroupCoh
