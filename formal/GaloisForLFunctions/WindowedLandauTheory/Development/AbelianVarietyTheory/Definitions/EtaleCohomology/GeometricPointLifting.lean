import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateSectionLabels
import GaloisForLFunctions.HTGeometry.NullstellensatzPoint
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! An algebraically closed point lifts to every nonempty fibre of
a locally finite type morphism. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace GlobalTheory.EtC

private theorem affine_section_of_algClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsAffine X] [Nonempty X] (p : X ⟶ gp Ω) [LocallyOfFiniteType p] :
    ∃ s : gp Ω ⟶ X, s ≫ p = 𝟙 _ := by
  let e := X.isoSpec
  let a := Spec.preimage (e.inv ≫ p)
  have ha : Spec.map a = e.inv ≫ p := Spec.map_preimage _
  letI : LocallyOfFiniteType (Spec.map a) := ha.symm ▸
    inferInstanceAs (LocallyOfFiniteType (e.inv ≫ p))
  letI : Algebra Ω Γ(X, ⊤) := a.hom.toAlgebra
  haveI : Algebra.FiniteType Ω Γ(X, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := a)).mp inferInstance
  obtain ⟨v⟩ := ‹Nonempty X›
  letI : Nontrivial Γ(X, ⊤) := @Scheme.component_nontrivial X ⊤ ⟨⟨v, trivial⟩⟩
  obtain ⟨f⟩ := GaloisForLFunctions.HTGeometry.exists_algHom_of_finiteType_of_isAlgClosed
    (C := Ω) (E := Γ(X, ⊤))
  refine ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ e.inv, ?_⟩
  rw [Category.assoc, ← ha, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  exact f.commutes r

private theorem section_of_algClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [Nonempty X] (p : X ⟶ gp Ω) [LocallyOfFiniteType p] :
    ∃ s : gp Ω ⟶ X, s ≫ p = 𝟙 _ := by
  obtain ⟨v⟩ := ‹Nonempty X›
  let A := X.affineCover
  let j := A.idx v
  obtain ⟨w, _⟩ := A.covers v
  letI : Nonempty (A.X j) := ⟨w⟩
  obtain ⟨s, hs⟩ := affine_section_of_algClosed (A.f j ≫ p)
  exact ⟨s ≫ A.f j, by rw [Category.assoc, hs]⟩

theorem exists_geometric_lift {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X S : Scheme.{0}} (p : X ⟶ S) [LocallyOfFiniteType p] (x : gp Ω ⟶ S)
    (hx : pt x ∈ Set.range p) :
    ∃ y : gp Ω ⟶ X, y ≫ p = x := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := x)
    v (IsLocalRing.closedPoint Ω) hv
  letI : Nonempty ↥(pullback p x) := ⟨w⟩
  obtain ⟨s, hs⟩ := section_of_algClosed (pullback.snd p x)
  refine ⟨s ≫ pullback.fst p x, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.exists_geometric_lift
