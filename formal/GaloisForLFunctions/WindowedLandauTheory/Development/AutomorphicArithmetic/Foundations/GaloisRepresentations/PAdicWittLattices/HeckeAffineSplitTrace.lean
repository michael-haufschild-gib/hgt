import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeEtaleSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.FiniteEtaleGeometricSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.FiniteEtaleSplitFormTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.AffineFiniteEtaleTrace

/-! On every affine open of a splitting scheme, the pullback of a trace
of relative forms is the sum of the pullbacks along the sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct

namespace UpperTheory.Gal.G3

open GlobalTheory.SchemeCohomology

private theorem point_appLE {X Y : Scheme.{0}} (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ f ⁻¹ᵁ U)
    {Ω : Type} [Field Ω] (x : Γ(Y, V) →+* Ω) :
    (Spec.map (CommRingCat.ofHom x) ≫ hV.fromSpec) ≫ f =
      Spec.map (CommRingCat.ofHom (x.comp (f.appLE U V i).hom)) ≫ hU.fromSpec := by
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV i, ← Category.assoc,
    ← Spec.map_comp]
  rfl

theorem preimage_le_of_comp {Z Y W : Scheme.{0}} {f : Y ⟶ Z} {c : W ⟶ Z}
    {σ : W ⟶ Y} (h : σ ≫ f = c) (U : Z.Opens) :
    c ⁻¹ᵁ U ≤ σ ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, h]

private theorem sectionRes_pullback_apply {k : Type} [CommRing k]
    {X Y : Scheme.{0}} {p : X ⟶ sp k} {q : Y ⟶ sp k} {f : Y ⟶ X}
    (hf : f ≫ p = q) {U : X.Opens} {V : Y.Opens} (i : V ≤ f ⁻¹ᵁ U) (a : SectionRing p U) :
    sectionRes q (homOfLE i) (sectionPullback hf U a) = (f.appLE U V i).hom a := by
  change (f.app U ≫ Y.presheaf.map (homOfLE i).op).hom a = _
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]

private theorem appLE_eq_of_hom_eq {X Y : Scheme.{0}} {f g : Y ⟶ X}
    (h : f = g) {U : X.Opens} {V : Y.Opens} (a : V ≤ f ⁻¹ᵁ U) (b : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V a = g.appLE U V b := by
  subst g
  rfl

variable {k : Type} [Field k] {Z Y W : Scheme.{0}} {p : Z ⟶ sp k}
  {q : Y ⟶ sp k} {r : W ⟶ sp k} {s : Y ⟶ Z} [IsFinite s] [Etale s]
  {c : W ⟶ Z} {J : Type} [Fintype J] {σ : J → (W ⟶ Y)}

theorem affineFormTrace_split_restrict (hs : s ≫ p = q) (hc : c ≫ p = r)
    (hσ : ∀ j, σ j ≫ s = c) (hσr : ∀ j, σ j ≫ q = r) (hsp : Splits s c σ)
    {U : Z.Opens} (hU : IsAffineOpen U) {V : W.Opens} (hV : IsAffineOpen V)
    (i : V ≤ c ⁻¹ᵁ U) (n : ℕ) (ω : FormsOn q (s ⁻¹ᵁ U) n) :
    ExteriorDifferentials.map ((sectionRes r (homOfLE i)).comp (sectionPullback hc U)) n
        (affineFormTrace hs hU n ω) =
      ∑ j, ExteriorDifferentials.map
        ((sectionRes r (homOfLE (i.trans (preimage_le_of_comp (hσ j) U)))).comp
          (sectionPullback (hσr j) (s ⁻¹ᵁ U))) n ω := by
  let A := SectionRing p U
  let B := SectionRing q (s ⁻¹ᵁ U)
  let C := SectionRing r V
  let g := (sectionRes r (homOfLE i)).comp (sectionPullback hc U)
  let τ (j : J) := (sectionRes r (homOfLE (i.trans (preimage_le_of_comp (hσ j) U)))).comp
    (sectionPullback (hσr j) (s ⁻¹ᵁ U))
  letI : Algebra A B := (s.app U).hom.toAlgebra
  letI : Algebra A C := (c.appLE U V i).hom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun a => ((sectionPullback hs U).commutes a).symm
  haveI : IsScalarTower k A C := .of_algebraMap_eq fun a =>
    ((g.commutes a).symm.trans (sectionRes_pullback_apply hc i _))
  let D := C ⊗[A] B
  letI : Algebra B D := Algebra.TensorProduct.rightAlgebra
  haveI : Module.Finite A B := s.finite_app U hU
  haveI : Algebra.Etale A B := by
    have he := s.etale_appLE hU (hU.preimage s) le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at he
    exact he
  have hτ (j : J) : (τ j).toRingHom =
      ((σ j).appLE (s ⁻¹ᵁ U) V (i.trans (preimage_le_of_comp (hσ j) U))).hom :=
    RingHom.ext <| sectionRes_pullback_apply (hσr j) _
  have hcomm (j : J) : s.app U ≫
      (σ j).appLE (s ⁻¹ᵁ U) V (i.trans (preimage_le_of_comp (hσ j) U)) = c.appLE U V i := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_of_hom_eq (hσ j) _ _
  let γ (j : J) : B →ₐ[A] C :=
    { toRingHom := (τ j).toRingHom
      commutes' a := by
        change (τ j).toRingHom ((s.app U).hom a) = (c.appLE U V i).hom a
        rw [hτ]
        exact congrArg (fun f => CommRingCat.Hom.hom f a) (hcomm j) }
  have hY : IsAffineOpen (s ⁻¹ᵁ U) := hU.preimage s
  letI : IsOpenImmersion hY.fromSpec := hY.isOpenImmersion_fromSpec
  obtain ⟨e, he⟩ := exists_etaleTensorProduct_split γ (by
    intro Ω _ _ x y hxy
    let x' := Spec.map (CommRingCat.ofHom x) ≫ hV.fromSpec
    let y' := Spec.map (CommRingCat.ofHom y) ≫ hY.fromSpec
    have hc' : x' ≫ c =
        Spec.map (CommRingCat.ofHom (x.comp (algebraMap A C))) ≫ hU.fromSpec :=
      point_appLE c hU hV i x
    have hs' : y' ≫ s =
        Spec.map (CommRingCat.ofHom (y.comp (algebraMap A B))) ≫ hU.fromSpec := by
      change y' ≫ s = Spec.map (CommRingCat.ofHom (y.comp (s.app U).hom)) ≫ hU.fromSpec
      rw [Scheme.Hom.app_eq_appLE]
      exact point_appLE s hU hY le_rfl y
    obtain ⟨j, hj, hu⟩ := existsUnique_of_splits hsp Ω x' y' (by rw [hc', hs', hxy])
    have hpoint (j : J) : x' ≫ σ j =
        Spec.map (CommRingCat.ofHom (x.comp (γ j).toRingHom)) ≫ hY.fromSpec := by
      change _ = Spec.map (CommRingCat.ofHom (x.comp (τ j).toRingHom)) ≫ hY.fromSpec
      rw [hτ]
      exact point_appLE (σ j) hY hV _ x
    refine ⟨j, ?_, fun j' hj' => hu j' ?_⟩
    swap
    · change x' ≫ σ j' = y'
      change x.comp (γ j').toRingHom = y at hj'
      rw [hpoint, hj']
    rw [hpoint] at hj
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hY.fromSpec).mp hj)))
  have hg : IsScalarTower.toAlgHom k A C = g :=
    AlgHom.ext fun a => (sectionRes_pullback_apply hc i a).symm
  have hγ (j : J) : (γ j).restrictScalars k = τ j := AlgHom.ext fun _ => rfl
  have h := finiteEtaleFormTrace_split (D := D) e γ he n ω
  rw [hg] at h
  change ExteriorDifferentials.map g n (finiteEtaleFormTrace k A B n ω) =
    ∑ j, ExteriorDifferentials.map (τ j) n ω
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun a => ExteriorDifferentials.map a n ω) (hγ j)

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.affineFormTrace_split_restrict
