import GaloisForLFunctions.HTGeometry.Distinctions.TransferAcrossCuts
import Mathlib.SetTheory.Cardinal.Order

/-!
# A cardinal threshold for arbitrary gluing

A named cut names every subset, wherever placed, whose size
fits on both sides of the cut. The least size of a missing
set therefore describes the entire family of named subsets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

open Cardinal

theorem Transferable.fit (t : Transferable B) (r : Represented P)
    (h : #Q ≤ #P) (k : #Q ≤ #(Pᶜ : Set (Point B))) : Represented Q := by
  obtain ⟨x,rfl⟩ := r
  have a : Represented (Q ∩ points x) := by
    apply t xᶜ
    · rw [neg,compl_compl]
      exact Set.inter_subset_right
    rw [neg]
    exact ((le_def _ _).mp ((mk_le_mk_of_subset Set.inter_subset_left).trans k)).some
  have b : Represented (Q ∩ (points x)ᶜ) := by
    apply t x _ Set.inter_subset_right
    exact ((le_def _ _).mp ((mk_le_mk_of_subset Set.inter_subset_left).trans h)).some
  simpa only [Set.inter_union_compl] using a.union b

/-- The same cardinal threshold on positive and negative answers. -/
def Threshold (B : Type u) [BooleanAlgebra B] (κ : Cardinal.{u}) :=
  ∀ P : Set (Point B), Represented P ↔ #P < κ ∨ #(Pᶜ : Set (Point B)) < κ

def missing (B : Type u) [BooleanAlgebra B] : Set Cardinal.{u} :=
  {κ | ∃ P : Set (Point B), ¬ Represented P ∧ #P = κ}

theorem missing_least (h : ¬ Represented P) : sInf (missing B) ≤ #P :=
  csInf_le (show BddBelow (missing B) from ⟨⊥,fun _ _ => bot_le⟩) ⟨P,h,rfl⟩

theorem Transferable.threshold (t : Transferable B) (h : (missing B).Nonempty) :
    Threshold B (sInf (missing B)) := by
  obtain ⟨Q,n,q⟩ := csInf_mem h
  intro P
  constructor
  · intro p
    by_contra! e
    rw [← q] at e
    exact n (t.fit p e.1 e.2)
  rintro (a|a)
  · exact by_contra fun n => (missing_least n).not_gt a
  have b : Represented Pᶜ := by_contra fun n => (missing_least n).not_gt a
  simpa only [compl_compl] using b.negate

theorem cardinal_criterion :
    Transferable B ↔ ∃ κ, Threshold B κ := by
  constructor
  · intro t
    by_cases h : (missing B).Nonempty
    · exact ⟨_,t.threshold h⟩
    obtain ⟨κ,r⟩ := exists_gt #(Point B)
    exact ⟨κ,fun P => iff_of_true (by_contra fun a => h ⟨_,P,a,rfl⟩)
      (.inl ((mk_set_le P).trans_lt r))⟩
  rintro ⟨κ,m⟩ x P a e
  apply (m P).mpr
  left
  rcases (m _).mp (represented x) with b|b
  · exact ((le_def _ _).mpr ⟨e⟩).trans_lt b
  exact (mk_le_mk_of_subset a).trans_lt b

theorem gluing_threshold [IsAtomic B] : Joins B ↔ ∃ κ, Threshold B κ :=
  gluing.trans cardinal_criterion

#print axioms Transferable.fit
#print axioms missing_least
#print axioms Transferable.threshold
#print axioms cardinal_criterion
#print axioms gluing_threshold

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
