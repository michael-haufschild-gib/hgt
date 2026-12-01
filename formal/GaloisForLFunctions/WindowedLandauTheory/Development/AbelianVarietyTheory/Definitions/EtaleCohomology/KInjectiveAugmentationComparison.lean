import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Comparing a resolution with a K-injective complex in nonnegative degrees.
Maps from a stalk in degree zero that are homotopic agree as chain maps. -/

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

private theorem eq_of_homotopy_from_single_zero (A : C) {I : CochainComplex C ℤ}
    [I.IsStrictlyGE 0] {f g : (singleFunctor C 0).obj A ⟶ I} (h : Homotopy f g) : f = g := by
  ext n
  by_cases hn : n = 0
  · subst n
    have hnext : ((singleFunctor C 0).obj A).d 0 1 = 0 :=
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 A 1 (by omega)).eq_of_tgt _ _
    have hprev : h.hom 0 (-1) = 0 :=
      (I.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_tgt _ _
    have he := h.comm 0
    rw [dNext_eq _ (i' := 1) (by rfl), prevD_eq _ (j' := -1) (by rfl)] at he
    simpa only [hnext, hprev, zero_comp, zero_add] using he
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 A n hn).eq_of_src _ _

/-- A map from a sheaf concentrated in degree zero extends over a quasi-isomorphic
augmentation to a K-injective complex supported in nonnegative degrees. -/
theorem extend_from_single_zero (A : C) (T I : CochainComplex C ℤ)
    [I.IsKInjective] [I.IsStrictlyGE 0] (ε : (singleFunctor C 0).obj A ⟶ T) [QuasiIso ε]
    (f : (singleFunctor C 0).obj A ⟶ I) :
    ∃ m : T ⟶ I, ε ≫ m = f := by
  letI := HasDerivedCategory.standard C
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := C)
  haveI : IsIso (L.map (Q.map ε)) := (DerivedCategory.isIso_Qh_map_iff _).2
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff ε).2
      ((HomologicalComplex.mem_quasiIso_iff ε).2 inferInstance))
  obtain ⟨a, ha⟩ := (IsKInjective.Qh_map_bijective (Q.obj T) I).surjective
    (inv (L.map (Q.map ε)) ≫ L.map (Q.map f))
  have hcomp : Q.map ε ≫ a = Q.map f := by
    apply (IsKInjective.Qh_map_bijective _ I).injective
    rw [Functor.map_comp, ha, IsIso.hom_inv_id_assoc]
  obtain ⟨m, hm⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective a
  refine ⟨m, eq_of_homotopy_from_single_zero A (HomotopyCategory.homotopyOfEq _ _ ?_)⟩
  change Q.map (ε ≫ m) = Q.map f
  have hm' : Q.map m = a := hm
  rw [Functor.map_comp, hm', hcomp]

end CochainComplex

#print axioms CochainComplex.extend_from_single_zero
