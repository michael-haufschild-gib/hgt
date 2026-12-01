import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Geometric fibres of finite scheme morphisms have finitely many
rational points, including when the fibre is nonreduced. -/

open CategoryTheory Limits AlgebraicGeometry

namespace GlobalTheory.FinEt

universe u

/-- A pullback identifies lifts of a point with lifts of its composite. -/
theorem fibre_bijOn_of_isPullback {V U Z S T : Scheme.{u}}
    {v : V ⟶ Z} {r : V ⟶ U} {p : Z ⟶ S} {u : U ⟶ S}
    (h : IsPullback v r p u) (x : T ⟶ U) :
    Set.BijOn (fun z : T ⟶ V => z ≫ v) {z | z ≫ r = x} {z | z ≫ p = x ≫ u} := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun y hy => ?_⟩
  · change z ≫ r = x at hz
    change (z ≫ v) ≫ p = x ≫ u
    rw [Category.assoc, h.w, ← Category.assoc, hz]
  · exact h.hom_ext he (Eq.trans hz (Eq.symm hz'))
  · exact ⟨h.lift y x hy, by simpa only [Set.mem_setOf_eq] using h.lift_snd y x hy,
      h.lift_fst y x hy⟩

private theorem finite_spec_sections {k : Type u} [Field k] {B : CommRingCat.{u}}
    (a : CommRingCat.of k ⟶ B) [IsFinite (Spec.map a)] :
    {z : Spec (CommRingCat.of k) ⟶ Spec B | z ≫ Spec.map a = 𝟙 _}.Finite := by
  letI : Algebra k B := a.hom.toAlgebra
  haveI : Module.Finite k B := (IsFinite.SpecMap_iff a).mp inferInstance
  apply (Set.finite_range (fun g : B →ₐ[k] k => Spec.map (CommRingCat.ofHom g.toRingHom))).subset
  intro z hz
  obtain ⟨b, rfl⟩ := Spec.map_surjective z
  have h : a ≫ b = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_id]
    exact hz)
  let f : B →ₐ[k] k :=
    { toRingHom := b.hom
      commutes' := fun v => congrArg (fun u : CommRingCat.of k ⟶ CommRingCat.of k => u.hom v) h }
  exact ⟨f, rfl⟩

private theorem finite_sections {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsFinite p] :
    {z : Spec (CommRingCat.of k) ⟶ X | z ≫ p = 𝟙 _}.Finite := by
  letI : IsAffine X := isAffine_of_isAffineHom p
  let e := X.isoSpec
  let a := Spec.preimage (e.inv ≫ p)
  have ha : Spec.map a = e.inv ≫ p := Spec.map_preimage _
  letI : IsFinite (Spec.map a) := ha.symm ▸ inferInstanceAs (IsFinite (e.inv ≫ p))
  apply ((finite_spec_sections a).image (fun z => z ≫ e.inv)).subset
  intro z hz
  refine ⟨z ≫ e.hom, ?_, by simp⟩
  change (z ≫ e.hom) ≫ Spec.map a = 𝟙 _
  simpa only [ha, Category.assoc, Iso.hom_inv_id_assoc] using (show z ≫ p = 𝟙 _ from hz)

theorem finite_geometric_fibre {X S : Scheme.{u}} (p : X ⟶ S) [IsFinite p]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S) :
    {z : Spec (CommRingCat.of k) ⟶ X | z ≫ p = x}.Finite := by
  have h := (fibre_bijOn_of_isPullback (IsPullback.of_hasPullback p x) (𝟙 _)).image_eq
  rw [Category.id_comp] at h
  rw [← h]
  exact (finite_sections (pullback.snd p x)).image _

end GlobalTheory.FinEt

#print axioms GlobalTheory.FinEt.finite_geometric_fibre
