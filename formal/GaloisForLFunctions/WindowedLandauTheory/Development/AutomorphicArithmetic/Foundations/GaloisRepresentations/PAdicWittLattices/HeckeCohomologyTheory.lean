import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeTowerBaseChange
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.QuasicoherentCohomology.HodgePullbackIdentity
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! A pullback theory on schemes over a base can be evaluated
on their base changes. Hodge cohomology gives such a theory
over the spectrum of the coefficient field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits GlobalTheory.SchemeCohomology

namespace UpperTheory.Gal.G3

universe u

structure Th (B : Scheme.{0}) (R : Type) [Field R] where
  H : ∀ {X : Scheme.{0}}, (X ⟶ B) → ModuleCat.{u} R
  pull : ∀ {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} (f : Y ⟶ X),
    f ≫ p = q → (H p →ₗ[R] H q)
  pull_id : ∀ {X : Scheme.{0}} (p : X ⟶ B) (h : 𝟙 X ≫ p = p) (x : H p), pull (𝟙 X) h x = x
  pull_comp : ∀ {X Y Z : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}
      (g : Z ⟶ Y) (f : Y ⟶ X) (hg : g ≫ q = r) (hf : f ≫ p = q) (h : (g ≫ f) ≫ p = r) (x : H p),
    pull (g ≫ f) h x = pull g hg (pull f hf x)

def hodge (k : Type) [Field k] (a b : ℕ) : Th.{0} (sp k) k where
  H p := ModuleCat.of k (HodgeCohomology p a b)
  pull _ h := hodgePullback h a b
  pull_id _ h x := hodgePullback_id h a b x
  pull_comp _ _ hg hf h x := (hodgePullback_comp hf hg h a b x).symm

namespace Th

variable {B : Scheme.{0}} {R : Type} [Field R] (T : Th.{u} B R)

def bc {B' : Scheme.{0}} (g : B ⟶ B') : Th.{u} B' R where
  H p := T.H (pullback.snd p g)
  pull f h := T.pull (bcMap g f h) (bcMap_snd g f h)
  pull_id p h x := by
    have e : bcMap g (𝟙 _) h = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [bcMap_fst, Category.comp_id, Category.id_comp]
      · rw [bcMap_snd, Category.id_comp]
    simp only [e]
    exact T.pull_id _ _ x
  pull_comp {_ _ _ p q r} g' f hg hf h x := by
    have e : bcMap g (g' ≫ f) h = bcMap g g' hg ≫ bcMap g f hf := by
      apply pullback.hom_ext
      · rw [bcMap_fst, Category.assoc, bcMap_fst, ← Category.assoc (bcMap g g' hg),
          bcMap_fst, Category.assoc]
      · rw [bcMap_snd, Category.assoc, bcMap_snd, bcMap_snd]
    simp only [e]
    exact T.pull_comp _ _ _ _ _ x

end Th

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.hodge
