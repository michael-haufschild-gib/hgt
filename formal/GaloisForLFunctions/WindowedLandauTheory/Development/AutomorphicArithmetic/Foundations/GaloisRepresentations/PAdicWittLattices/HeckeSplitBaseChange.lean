import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeHodgeTrace

/-! Base change preserves the geometric fibres of an étale splitting
and therefore preserves the trace and descent conditions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace UpperTheory.Gal.G3

variable {B B' X Y W : Scheme.{0}} (g : B ⟶ B')
  {p : X ⟶ B'} {q : Y ⟶ B'} {r : W ⟶ B'}

private theorem isPullback_baseChangeMap (f : Y ⟶ X) (hf : f ≫ p = q) :
    IsPullback (pullback.fst q g) (bcMap g f hf) f (pullback.fst p g) :=
  GlobalTheory.GrpTangent.isPullback_baseChange g (Over.homMk f hf : Over.mk q ⟶ Over.mk p)

private theorem bcMap_eq_comp {s : Y ⟶ X} {c : W ⟶ Y} (hs : s ≫ p = q)
    (hc : c ≫ q = r) (h : (c ≫ s) ≫ p = r) :
    bcMap g (c ≫ s) h = bcMap g c hc ≫ bcMap g s hs := by
  apply pullback.hom_ext
  · rw [bcMap_fst, Category.assoc, bcMap_fst, ← Category.assoc (bcMap g c hc),
      bcMap_fst, Category.assoc]
  · rw [bcMap_snd, Category.assoc, bcMap_snd, bcMap_snd]

theorem Splits.bc {s : Y ⟶ X} [Etale s] {c : W ⟶ X}
    (hs : s ≫ p = q) (hc : c ≫ p = r) {J : Type} {σ : J → (W ⟶ Y)}
    (hσ : ∀ j, σ j ≫ q = r) (h : Splits s c σ) :
    Splits (bcMap g s hs) (bcMap g c hc) (fun j => bcMap g (σ j) (hσ j)) := by
  letI : Etale (bcMap g s hs) :=
    MorphismProperty.of_isPullback (P := @Etale) (isPullback_baseChangeMap g s hs) inferInstance
  have hcomp (j : J) : bcMap g (σ j) (hσ j) ≫ bcMap g s hs = bcMap g c hc := by
    have e : (σ j ≫ s) ≫ p = r := by rw [h.choose j, hc]
    have he : bcMap g (σ j ≫ s) e = bcMap g c hc := by
      apply pullback.hom_ext <;> simp only [bcMap_fst, bcMap_snd, h.choose j]
    exact (bcMap_eq_comp g hs (hσ j) e).symm.trans he
  refine splits_of_geometricPoints _ _ _ hcomp ?_
  intro Ω _ _ x y hxy
  have hf := congrArg (· ≫ pullback.fst p g) hxy
  have hg := congrArg (· ≫ pullback.snd p g) hxy
  simp only [Category.assoc, bcMap_fst] at hf
  simp only [Category.assoc, bcMap_snd] at hg
  obtain ⟨j, hj, hu⟩ := existsUnique_of_splits h Ω
    (x ≫ pullback.fst r g) (y ≫ pullback.fst q g) (by simpa only [Category.assoc] using hf.symm)
  refine ⟨j, ?_, fun j' hj' => hu j' ?_⟩
  · apply pullback.hom_ext
    · simpa only [Category.assoc, bcMap_fst] using hj
    · simpa only [Category.assoc, bcMap_snd] using hg
  · have e := congrArg (· ≫ pullback.fst q g) hj'
    simpa only [Category.assoc, bcMap_fst] using e

theorem IsGalois.bc {c : W ⟶ X} (hc : c ≫ p = r)
    {G : Type} [Group G] {a : G → (W ⟶ W)} (ha : ∀ x, a x ≫ r = r) (h : IsGalois c G a) :
    IsGalois (bcMap g c hc) G (fun x => bcMap g (a x) (ha x)) := by
  have hpb := isPullback_baseChangeMap g c hc
  letI : Etale c := h.2.1
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) hpb h.1,
    MorphismProperty.of_isPullback (P := @Etale) hpb h.2.1,
    MorphismProperty.of_isPullback (P := @Surjective) hpb h.2.2.1, ?_, ?_,
    h.2.2.2.2.2.bc g hc hc ha⟩
  · apply pullback.hom_ext
    · rw [bcMap_fst, h.2.2.2.1, Category.comp_id, Category.id_comp]
    · rw [bcMap_snd, Category.id_comp]
  · intro x y
    have he : (a x ≫ a y) ≫ r = r := by rw [Category.assoc, ha, ha]
    have eq : bcMap g (a (x * y)) (ha (x * y)) = bcMap g (a x ≫ a y) he := by
      apply pullback.hom_ext <;> simp only [bcMap_fst, bcMap_snd, h.2.2.2.2.1]
    exact eq.trans (bcMap_eq_comp g (ha y) (ha x) he)

namespace Th

variable {R : Type} [Field R] (T : Th B R)

theorem isTr_bc {s : Y ⟶ X} [Etale s] (hs : s ≫ p = q) (tr : (T.bc g).H q →ₗ[R] (T.bc g).H p)
    (htr : T.IsTr (pullback.snd p g) (pullback.snd q g) (bcMap g s hs) tr) :
    (T.bc g).IsTr p q s tr := by
  intro W r c hc J _ σ hσ h x
  exact htr (pullback r g) (pullback.snd r g) (bcMap g c hc) (bcMap_snd g c hc)
    J (fun j => bcMap g (σ j) (hσ j)) (fun j => bcMap_snd g (σ j) (hσ j))
    (h.bc g hs hc hσ) x

theorem good_bc (hT : T.Good) : (T.bc g).Good where
  inj := by
    intro Z W p r c hc G _ _ a h
    have ha (x : G) : a x ≫ r = r := by
      rw [← hc, ← Category.assoc, h.2.2.2.2.2.choose x]
    exact hT.inj _ _ _ (bcMap_snd g c hc) G _ (h.bc g hc ha)
  tr := by
    intro Z Y p q s _ _ hs
    have hpb := isPullback_baseChangeMap g s hs
    letI : IsFinite (bcMap g s hs) := MorphismProperty.of_isPullback (P := @IsFinite) hpb inferInstance
    letI : Etale (bcMap g s hs) := MorphismProperty.of_isPullback (P := @Etale) hpb inferInstance
    obtain ⟨tr, htr⟩ := hT.tr _ _ _ (bcMap_snd g s hs)
    exact ⟨tr, T.isTr_bc g hs tr htr⟩

end Th

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.Th.good_bc
