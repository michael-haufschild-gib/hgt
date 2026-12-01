import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleFiniteAlgebraNeighborhood
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.AffineEtaleCoverRefinement
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSectionCoproducts
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Over a finite morphism, a surjective étale cover admits a section
after étale localization on the base. Thus local section lifts through
a sheaf map can be chosen over the whole finite inverse image. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace GlobalTheory.EtC

private theorem affine_neighborhood_section {W V U : Scheme.{0}} [IsAffine U]
    (π : W ⟶ V) [Etale π] [Surjective π] (r : V ⟶ U) [IsFinite r] (x : U) :
    ∃ (E : Scheme.{0}) (g : E ⟶ U), IsAffine E ∧ Etale g ∧ x ∈ Set.range g ∧
      ∃ s : pullback r g ⟶ W, s ≫ π = pullback.fst r g := by
  letI : IsAffine V := isAffine_of_isAffineHom r
  let A := Γ(U, ⊤)
  let B := Γ(V, ⊤)
  let u := U.isoSpec.inv
  let v := V.isoSpec.inv
  let a : A ⟶ B := Spec.preimage (v ≫ r ≫ U.isoSpec.hom)
  have ha : Spec.map a = v ≫ r ≫ U.isoSpec.hom := Spec.map_preimage _
  have hvu : v ≫ r = Spec.map a ≫ u := by simp [ha, u, Category.assoc]
  have hpb : IsPullback v (Spec.map a) r u := IsPullback.of_horiz_isIso ⟨hvu⟩
  letI : IsFinite (Spec.map a) := ha.symm ▸ inferInstanceAs (IsFinite (v ≫ r ≫ U.isoSpec.hom))
  letI : Algebra A B := a.hom.toAlgebra
  letI : Module.Finite A B := (IsFinite.SpecMap_iff a).mp inferInstance
  let f := π ≫ V.isoSpec.hom
  obtain ⟨C, c, h, hEt, hSurj, hh⟩ := exists_affine_etale_refinement f
  letI : Algebra B C := c.hom.toAlgebra
  letI : Algebra.Etale B C := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := c)).mp hEt
  letI : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_comap_surjective hSurj.surj
  let p : PrimeSpectrum A := U.isoSpec.hom x
  obtain ⟨E, _, _, hE, ⟨q, hq⟩, ⟨s⟩⟩ :=
    exists_etaleNeighborhood_section_of_finite A B C p
  let g₀ := Spec.map (CommRingCat.ofHom (algebraMap A E))
  let g := g₀ ≫ u
  letI : Etale g₀ := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hE)
  have hbig := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A B E)).paste_horiz hpb
  have hhπ : h ≫ π = Spec.map c ≫ v := by
    rw [← hh]
    simp [f, v]
  refine ⟨Spec (CommRingCat.of E), g, inferInstance, inferInstance, ⟨q, ?_⟩, ?_⟩
  · change u (g₀ q) = x
    have hq' : g₀ q = p := hq
    rw [hq']
    change U.isoSpec.inv (U.isoSpec.hom x) = x
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  refine ⟨hbig.lift (pullback.fst r g) (pullback.snd r g) pullback.condition ≫
    Spec.map (CommRingCat.ofHom s.toRingHom) ≫ h, ?_⟩
  have hc : c ≫ CommRingCat.ofHom s.toRingHom = CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    ext b
    exact s.commutes b
  rw [Category.assoc, Category.assoc, hhπ, ← Category.assoc (Spec.map _) (Spec.map c) v, ← Spec.map_comp, hc]
  exact hbig.lift_fst _ _ _

theorem finiteMorphism_locally_section {W V U : Scheme.{0}} (π : W ⟶ V) [Etale π]
    [Surjective π] (r : V ⟶ U) [IsFinite r] :
    Loc U fun U' g => ∃ s : pullback r g ⟶ W, s ≫ π = pullback.fst r g := by
  apply (loc_iff_etale_affine_points U _ ?_).2
  · intro x
    obtain ⟨y, hy⟩ := U.affineCover.covers x
    let ι := U.affineCover.f (U.affineCover.idx x)
    obtain ⟨U', g, hU', hg, ⟨z, hz⟩, s, hs⟩ :=
      affine_neighborhood_section (pullback.snd π (pullback.fst r ι)) (pullback.snd r ι) y
    letI := hg
    refine ⟨U', g ≫ ι, hU', inferInstance, ⟨z, ?_⟩, ?_⟩
    · rw [Scheme.Hom.comp_apply, hz]
      exact hy
    let φ : pullback r (g ≫ ι) ⟶ pullback (pullback.snd r ι) g :=
      pullback.lift (pullback.lift (pullback.fst r (g ≫ ι)) (pullback.snd r (g ≫ ι) ≫ g)
        (by rw [Category.assoc, ← pullback.condition]))
        (pullback.snd r (g ≫ ι)) (pullback.lift_snd _ _ _)
    refine ⟨φ ≫ s ≫ pullback.fst π (pullback.fst r ι), ?_⟩
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc s, hs]
    simp only [φ, pullback.lift_fst_assoc, pullback.lift_fst]
  · rintro U' U'' g k ⟨s, hs⟩
    refine ⟨pullback.lift (pullback.fst r (k ≫ g)) (pullback.snd r (k ≫ g) ≫ k)
      (by rw [Category.assoc, pullback.condition]) ≫ s, ?_⟩
    rw [Category.assoc, hs, pullback.lift_fst]

theorem finiteMorphism_locally_lifts_sections {R : Type} [CommRing R] {F G : Shv R}
    (f : F ⟶ G) {V U : Scheme.{0}} (r : V ⟶ U) [IsFinite r] (b : Sec G V)
    (hb : Loc V fun W π => ∃ a : Sec F W, Sec.map f a = Sec.res π b) :
    Loc U fun W g => ∃ a : Sec F (pullback r g), Sec.map f a = Sec.res (pullback.fst r g) b := by
  obtain ⟨W, π, a, hE, hS, ha⟩ := exists_etale_surjective_lift f b hb
  letI := hE
  letI := hS
  apply (finiteMorphism_locally_section π r).imp
  rintro U' g ⟨s, hs⟩
  exact ⟨Sec.res s a, by rw [Sec.map_res, ha, ← Sec.res_comp, hs]⟩

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.finiteMorphism_locally_lifts_sections
