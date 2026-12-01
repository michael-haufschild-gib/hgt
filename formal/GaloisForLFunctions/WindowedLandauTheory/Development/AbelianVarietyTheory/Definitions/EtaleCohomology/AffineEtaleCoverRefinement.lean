import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Over an affine scheme a surjective étale map admits an affine
surjective étale refinement. Compactness gives finitely many affine
opens in the source whose images cover the base. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace GlobalTheory.EtC

theorem exists_affine_etale_refinement {A : CommRingCat.{0}} {V : Scheme.{0}}
    (f : V ⟶ Spec A) [Etale f] [Surjective f] :
    ∃ (B : CommRingCat.{0}) (a : A ⟶ B) (h : Spec B ⟶ V),
      Etale (Spec.map a) ∧ Surjective (Spec.map a) ∧ h ≫ f = Spec.map a := by
  let C := V.affineCover
  have hopen (i : C.I₀) : IsOpen (Set.range (C.f i ≫ f)) :=
    (C.f i ≫ f).isOpenMap.isOpen_range
  have hcov : Set.univ ⊆ ⋃ i : C.I₀, Set.range (C.f i ≫ f) := by
    intro y _
    obtain ⟨v, rfl⟩ := f.surjective y
    obtain ⟨x, hx⟩ := C.covers v
    exact Set.mem_iUnion.mpr ⟨C.idx v, ⟨x, by rw [Scheme.Hom.comp_apply, hx]⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  let Y (i : t) := C.X i.1
  let u (i : t) : Y i ⟶ V := C.f i.1
  letI (i : t) : IsAffine (Y i) := inferInstanceAs (IsAffine (Spec _))
  letI (i : t) : IsOpenImmersion (u i) := inferInstanceAs (IsOpenImmersion (C.f i.1))
  letI : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  letI : Etale (Sigma.desc u) := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  have hc : Sigma.desc u ≫ f = Sigma.desc (fun i => u i ≫ f) := by
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc_assoc, Sigma.ι_desc]
  letI : Surjective (Sigma.desc u ≫ f) := by
    rw [hc]
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    apply Set.eq_univ_of_univ_subset
    intro y hy
    obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hm⟩
  let B := Γ(∐ Y, ⊤)
  let h : Spec B ⟶ V := (∐ Y).isoSpec.inv ≫ Sigma.desc u
  let a := Spec.preimage (h ≫ f)
  have ha : Spec.map a = h ≫ f := Spec.map_preimage _
  have he : Etale (h ≫ f) := by
    rw [show h = (∐ Y).isoSpec.inv ≫ Sigma.desc u from rfl, Category.assoc]
    infer_instance
  have hs : Surjective (h ≫ f) := by
    rw [show h = (∐ Y).isoSpec.inv ≫ Sigma.desc u from rfl, Category.assoc]
    infer_instance
  exact ⟨B, a, h, ha.symm ▸ he, ha.symm ▸ hs, ha.symm⟩

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.exists_affine_etale_refinement
