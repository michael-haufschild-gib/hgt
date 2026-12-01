import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeAffineSplitTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.RelativeFormsTrace

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The affine splitting formula gives an identity of morphisms of sheaves of forms. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace UpperTheory.Gal.G3

open GlobalTheory.SchemeCohomology

variable {k : Type} [Field k] {Z Y W : Scheme.{0}} {p : Z ⟶ sp k}
  {q : Y ⟶ sp k} {r : W ⟶ sp k} {s : Y ⟶ Z} {c : W ⟶ Z}

def liftFormsPullback {σ : W ⟶ Y} (hσ : σ ≫ s = c) (hσr : σ ≫ q = r) (n : ℕ) :
    (Scheme.Modules.pushforward s).obj (relativeForms q n) ⟶
      (Scheme.Modules.pushforward c).obj (relativeForms r n) :=
  (Scheme.Modules.pushforward s).map (relativeFormsPullback hσr n) ≫
    (Scheme.Modules.pushforwardComp σ s).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr hσ).hom.app _

theorem liftFormsPullback_refl_app {σ : W ⟶ Y} (hσr : σ ≫ q = r)
    (n : ℕ) (U : Z.Opens) (x : Γ(relativeForms q n, s ⁻¹ᵁ U)) :
    (liftFormsPullback (rfl : σ ≫ s = σ ≫ s) hσr n).app U x =
      (relativeFormsPullback hσr n).app (s ⁻¹ᵁ U) x := by
  let G := relativeForms r n
  let eq := (Scheme.Modules.pushforwardCongr (rfl : σ ≫ s = σ ≫ s)).hom.app G
  have h : eq.app U = 𝟙 _ := by
    change ((Scheme.Modules.pushforwardCongr (rfl : σ ≫ s = σ ≫ s)).hom.app G).app U = _
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]
    have hi : (eqToHom (rfl : (σ ≫ s) ⁻¹ᵁ U = (σ ≫ s) ⁻¹ᵁ U)).op =
        𝟙 (op ((σ ≫ s) ⁻¹ᵁ U)) := Subsingleton.elim _ _
    rw [hi]
    exact G.presheaf.map_id _
  change (eq.app U) ((relativeFormsPullback hσr n).app (s ⁻¹ᵁ U) x) = _
  rw [h, ConcreteCategory.id_apply]

private theorem liftFormsPullback_app {σ : W ⟶ Y} (hσ : σ ≫ s = c) (hσr : σ ≫ q = r)
    (n : ℕ) (U : Z.Opens) (ω : FormsOn q (s ⁻¹ᵁ U) n) :
    (liftFormsPullback hσ hσr n).app U (formsOnToSections q n (s ⁻¹ᵁ U) ω) =
      (relativeForms r n).presheaf.map (homOfLE (preimage_le_of_comp hσ U)).op
        (formsOnToSections r n (σ ⁻¹ᵁ (s ⁻¹ᵁ U))
          (ExteriorDifferentials.map (sectionPullback hσr (s ⁻¹ᵁ U)) n ω)) := by
  subst c
  have hi : (homOfLE (preimage_le_of_comp (rfl : σ ≫ s = σ ≫ s) U)).op =
      𝟙 (op (σ ⁻¹ᵁ (s ⁻¹ᵁ U))) := Subsingleton.elim _ _
  rw [hi]
  let G := relativeForms r n
  let V := σ ⁻¹ᵁ (s ⁻¹ᵁ U)
  let y : Γ(G, V) :=
    formsOnToSections r n V (ExteriorDifferentials.map (sectionPullback hσr (s ⁻¹ᵁ U)) n ω)
  have hy : G.presheaf.map (𝟙 (op V)) y = y :=
    ConcreteCategory.congr_hom (G.presheaf.map_id (op V)) y
  calc
    _ = (relativeFormsPullback hσr n).app (s ⁻¹ᵁ U) (formsOnToSections q n (s ⁻¹ᵁ U) ω) :=
      liftFormsPullback_refl_app hσr n U _
    _ = y := relativeFormsPullback_app hσr n _ ω
    _ = _ := hy.symm

private theorem sum_module_app {F G : Z.Modules} {J : Type} (S : Finset J)
    (f : J → (F ⟶ G)) (U : Z.Opens) (x : Γ(F, U)) :
    (∑ j ∈ S, f j).app U x = ∑ j ∈ S, (f j).app U x := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Scheme.Modules.Hom.add_app]
    exact congrArg ((f j).app U x + ·) ih

theorem relativeFormsTrace_split [IsFinite s] [Etale s] (hs : s ≫ p = q) (hc : c ≫ p = r)
    {J : Type} [Fintype J] {σ : J → (W ⟶ Y)} (hσ : ∀ j, σ j ≫ s = c)
    (hσr : ∀ j, σ j ≫ q = r) (hsp : Splits s c σ) (n : ℕ) :
    relativeFormsTrace hs n ≫ relativeFormsPullback hc n =
      ∑ j, liftFormsPullback (hσ j) (hσr j) n := by
  apply moduleHom_ext_affine
  intro U hU x
  obtain ⟨ω, rfl⟩ := (affineFormsSections q n (hU.preimage s)).surjective x
  rw [sum_module_app]
  change (relativeFormsPullback hc n).app U
    ((relativeFormsTrace hs n).app U (formsOnToSections q n (s ⁻¹ᵁ U) ω)) = _
  rw [relativeFormsTrace_app hs n hU, relativeFormsPullback_app hc]
  let M := relativeForms r n
  let A := SheafOfModules.toSheaf W.ringCatSheaf
  let μ (j : J) := M.presheaf.map (homOfLE (preimage_le_of_comp (hσ j) U)).op
    (formsOnToSections r n (σ j ⁻¹ᵁ (s ⁻¹ᵁ U))
      (ExteriorDifferentials.map (sectionPullback (hσr j) (s ⁻¹ᵁ U)) n ω))
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun j _ => liftFormsPullback_app (hσ j) (hσr j) n U ω)).symm
  change formsOnToSections r n (c ⁻¹ᵁ U)
    (ExteriorDifferentials.map (sectionPullback hc U) n (affineFormTrace hs hU n ω)) = ∑ j, μ j
  let opens := {V : W.Opens // IsAffineOpen V ∧ V ≤ c ⁻¹ᵁ U}
  refine TopCat.Sheaf.eq_of_locally_eq' (A.obj M) (fun i : opens => i.1) (c ⁻¹ᵁ U)
    (fun i => homOfLE i.2.2) ?_ _ _ ?_
  · intro x hx
    obtain ⟨V, hV, hxV, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV, hle⟩, hxV⟩
  · rintro ⟨V, hV, i⟩
    let pull := ExteriorDifferentials.map (sectionPullback hc U) n (affineFormTrace hs hU n ω)
    let pullσ (j : J) := ExteriorDifferentials.map (sectionPullback (hσr j) (s ⁻¹ᵁ U)) n ω
    let iσ (j : J) := homOfLE (preimage_le_of_comp (hσ j) U)
    let m := M.presheaf.map (homOfLE i).op
    change m (formsOnToSections r n (c ⁻¹ᵁ U) pull) =
      m (∑ j, M.presheaf.map (iσ j).op (formsOnToSections r n _ (pullσ j)))
    rw [formsOnToSections_res, map_sum]
    have hj (j : J) :
        m (M.presheaf.map (iσ j).op (formsOnToSections r n _ (pullσ j))) =
          formsOnToSections r n V (ExteriorDifferentials.map
            (sectionRes r (homOfLE (i.trans (preimage_le_of_comp (hσ j) U)))) n (pullσ j)) := by
      change M.presheaf.map (homOfLE i).op
        (M.presheaf.map (iσ j).op (formsOnToSections r n _ (pullσ j))) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact formsOnToSections_res r n _ _
    simp only [hj, ← map_sum]
    apply congrArg (formsOnToSections r n V)
    simpa only [ExteriorDifferentials.map_comp, pull, pullσ] using
      affineFormTrace_split_restrict hs hc hσ hσr hsp hU hV i n ω

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.relativeFormsTrace_split
