import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeCohomologyTheory
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeTowerGaloisCover
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.QuasicoherentCohomology.HodgePullbackFiniteEtaleDegree

/-! The trace condition expresses its pullback as a sum over a splitting.
Hodge pullback along a Galois cover is injective in characteristic zero. -/

noncomputable section

open AlgebraicGeometry CategoryTheory GlobalTheory.SchemeCohomology

namespace UpperTheory.Gal.G3

namespace Th

variable {B : Scheme.{0}} {R : Type} [Field R] (T : Th B R)

def IsTr {Z Y : Scheme.{0}} (p : Z ⟶ B) (q : Y ⟶ B) (s : Y ⟶ Z)
    (tr : T.H q →ₗ[R] T.H p) : Prop :=
  ∀ (W : Scheme.{0}) (r : W ⟶ B) (c : W ⟶ Z) (hc : c ≫ p = r)
    (J : Type) [Fintype J] (σ : J → (W ⟶ Y)) (hσ : ∀ j, σ j ≫ q = r),
    Splits s c σ → ∀ x, T.pull c hc (tr x) = ∑ j, T.pull (σ j) (hσ j) x

structure Good : Prop where
  inj : ∀ {Z W : Scheme.{0}} (p : Z ⟶ B) (r : W ⟶ B) (c : W ⟶ Z) (hc : c ≫ p = r)
    (G : Type) [Group G] [Finite G] (a : G → (W ⟶ W)),
    IsGalois c G a → Function.Injective (T.pull c hc)
  tr : ∀ {Z Y : Scheme.{0}} (p : Z ⟶ B) (q : Y ⟶ B) (s : Y ⟶ Z) [IsFinite s] [Etale s],
    s ≫ p = q → ∃ tr, T.IsTr p q s tr

end Th

theorem IsGalois.hodge_injective {k : Type} [Field k] [CharZero k] {W X : Scheme.{0}}
    {p : X ⟶ sp k} {q : W ⟶ sp k} {c : W ⟶ X} (hc : c ≫ p = q)
    {G : Type} [Group G] [Finite G] {a : G → (W ⟶ W)} (h : IsGalois c G a)
    (i j : ℕ) : Function.Injective ((hodge k i j).pull c hc) := by
  haveI : IsFinite c := h.1
  haveI : Etale c := h.2.1
  exact hodgePullback_injective_of_constant_rank hc i j (Nat.card G) h.finrank_eq
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.IsGalois.hodge_injective
