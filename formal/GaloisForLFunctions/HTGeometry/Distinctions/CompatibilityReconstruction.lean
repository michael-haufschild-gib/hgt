import GaloisForLFunctions.HTGeometry.Distinctions.ProfileSymmetries
import GaloisForLFunctions.HTGeometry.Distinctions.ExtendVisibleRegions

/-!
# What the compatibility relation determines

When there is a strict inclusion between visible regions,
any symmetry of compatibility acts by a unique Boolean
isomorphism on their supports. Within each support the
labelling is free. Nonzero invisible losses can also be
permuted arbitrarily.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B C : Type*} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {u v w : Loss B} {x y r s : B}

namespace Profiles

variable {f : Loss B ≃ Loss C}

theorem core_bounds {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    {m n : B ≃o C} (b : Rich B) (t : ∀ p : Core B, m p.val = n p.val)
    (x : B) (k : Wide x) : m x ≤ n x := by
  apply m.symm.le_iff_le.mp
  rw [m.symm_apply_apply]
  apply (b.dense k).mpr
  intro p l
  apply m.le_iff_le.mp
  rw [m.apply_symm_apply,t]
  exact n.monotone l

theorem core_unique {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
    {m n : B ≃o C} (b : Rich B) (t : ∀ p : Core B, m p.val = n p.val) : m = n :=
  extend_unique b.ample fun x k =>
    le_antisymm (core_bounds b t x k) (core_bounds b (fun p => (t p).symm) x k)

def OnVisible (f : Loss B ≃ Loss C) (i : B ≃o C) :=
  ∀ u : Loss B, Visible u → i u.support = (f u).support

theorem OnVisible.on_region {i : B ≃o C} (k : OnVisible f i) (p : Core B) :
    i p.val = (f (forget p.val)).support := by
  have a := k _ (region_visible p)
  rwa [supported_region p.property.1] at a

theorem Preserves.reconstruct (h : Preserves f) (b : Rich B) :
    ∃! i : B ≃o C, OnVisible f i := by
  have l : OnVisible f (h.dual.lift b) := fun u a =>
    (h.dual.acts b ⟨u.support,Profiles.visible.mp a⟩).trans (h.equivalent a)
  exact ⟨_,l,fun i k => core_unique b fun p =>
    (k.on_region p).trans (l.on_region p).symm⟩

theorem apart_cases :
    u.Apart v ↔ u = ⊥ ∨ v = ⊥ ∨ Visible u ∧ Visible v ∧ Disjoint u.support v.support := by
  rw [support_disjoint]
  constructor
  · intro t
    by_cases a : u = ⊥
    · exact .inl a
    by_cases b : v = ⊥
    · exact .inr (.inl b)
    exact .inr (.inr ⟨⟨a,_,b,support_disjoint.mpr t⟩,
      ⟨b,_,a,support_disjoint.mpr t.symm⟩,t⟩)
  rintro (a|a|⟨_,_,d⟩)
  · rw [supported_exact.mpr a]; exact disjoint_bot_left
  · rw [supported_exact.mpr a]; exact disjoint_bot_right
  exact d

theorem compatible_maps (b : Rich B) :
    Preserves f ↔ (∀ u, f u = ⊥ ↔ u = ⊥) ∧ (∀ u, Visible (f u) ↔ Visible u) ∧
      ∃! i : B ≃o C, OnVisible f i := by
  refine ⟨fun h => ⟨h.zero,h.visible,h.reconstruct b⟩,?_⟩
  rintro ⟨z,a,i,k,_⟩ u v
  rw [apart_cases,apart_cases,z,z,a,a]
  by_cases l : Visible u
  · by_cases m : Visible v
    · rw [← k _ l,← k _ m,← le_compl_iff_disjoint_right,← map_not,i.le_iff_le,
        le_compl_iff_disjoint_right]
    simp only [m,false_and,and_false]
  simp only [l,false_and]

#print axioms core_unique
#print axioms OnVisible.on_region
#print axioms Preserves.reconstruct
#print axioms apart_cases
#print axioms compatible_maps

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
