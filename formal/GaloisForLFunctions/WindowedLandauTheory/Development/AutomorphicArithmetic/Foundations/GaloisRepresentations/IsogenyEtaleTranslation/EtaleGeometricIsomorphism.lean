import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Geometric points detect isomorphisms of étale schemes.
Unique lifts make the étale diagonal surjective, hence an isomorphism. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace GlobalTheory

def geomPt (X : Scheme.{0}) (x : X) : Spec (CommRingCat.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) ≫
    X.fromSpecResidueField x

theorem geomPt_apply (X : Scheme.{0}) (x : X)
    (s : Spec (CommRingCat.of (AlgebraicClosure (X.residueField x)))) : geomPt X x s = x := by
  exact Scheme.fromSpecResidueField_apply x _

private theorem surj_of_pts {Y Z : Scheme.{0}} (f : Y ⟶ Z)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Spec (CommRingCat.of Ω) ⟶ Z), ∃! y : Spec (CommRingCat.of Ω) ⟶ Y, y ≫ f = z) : Surjective f := by
  constructor
  intro z
  obtain ⟨y, hy, -⟩ := h (AlgebraicClosure (Z.residueField z)) (geomPt Z z)
  obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure (Z.residueField z)))) := ⟨IsLocalRing.closedPoint _⟩
  have key : (y ≫ f) s = geomPt Z z s := by rw [hy]
  rw [Scheme.Hom.comp_apply, geomPt_apply] at key
  exact ⟨y s, key⟩

private theorem diag_surj {Y Z : Scheme.{0}} (f : Y ⟶ Z)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Spec (CommRingCat.of Ω) ⟶ Z), ∃! y : Spec (CommRingCat.of Ω) ⟶ Y, y ≫ f = z) :
    Surjective (pullback.diagonal f) := by
  constructor
  intro p
  obtain ⟨y, hy, huniq⟩ := h _ (geomPt (pullback f f) p ≫ pullback.fst f f ≫ f)
  have e1 : geomPt (pullback f f) p ≫ pullback.fst f f = geomPt (pullback f f) p ≫ pullback.snd f f := by
    rw [huniq (geomPt (pullback f f) p ≫ pullback.fst f f) (by dsimp only; rw [Category.assoc]),
      huniq (geomPt (pullback f f) p ≫ pullback.snd f f)
        (by dsimp only; rw [Category.assoc, pullback.condition])]
  have e2 : (geomPt (pullback f f) p ≫ pullback.fst f f) ≫ pullback.diagonal f = geomPt (pullback f f) p := by
    apply pullback.hom_ext
    · simp
    · simp [e1]
  obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure ((pullback f f).residueField p)))) :=
    ⟨IsLocalRing.closedPoint _⟩
  have key : ((geomPt (pullback f f) p ≫ pullback.fst f f) ≫ pullback.diagonal f) s =
      geomPt (pullback f f) p s := by rw [e2]
  rw [Scheme.Hom.comp_apply, geomPt_apply] at key
  exact ⟨_, key⟩

/-- An étale morphism with exactly one lift of each geometric point is an isomorphism. -/
theorem isIso_of_existsUnique_geometricPointLift {Y Z : Scheme.{0}} (f : Y ⟶ Z) [Etale f]
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : Spec (CommRingCat.of Ω) ⟶ Z),
      ∃! y : Spec (CommRingCat.of Ω) ⟶ Y, y ≫ f = z) : IsIso f := by
  have hd : IsIso (pullback.diagonal f) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, diag_surj f h⟩
  have : Mono f := (pullback.isIso_diagonal_iff f).1 hd
  have : IsOpenImmersion f := IsOpenImmersion.of_flat_of_mono f
  exact (isIso_iff_isOpenImmersion_and_surjective f).2 ⟨this, surj_of_pts f h⟩

end GlobalTheory

#print axioms GlobalTheory.isIso_of_existsUnique_geometricPointLift
