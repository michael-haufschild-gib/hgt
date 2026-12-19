import GaloisForLFunctions.HTGeometry.Distinctions.VectorAndComposition
import GaloisForLFunctions.HTGeometry.Distinctions.BinaryUnion

/-!
# Specializations to regional erasures and binary changes

For erasures, commutation is sufficient. For binary losses
a common binary upper bound is necessary and sufficient.
Recovery is the special case where the common lower record
is exact.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

namespace Simultaneous

variable {w : Loss B} {S : Set (Loss B)}

open Readings.Incidence

theorem comparable_nested (l : u ≤ v) : Nested u v :=
  fun x _ => le_sup_of_le_left (inf_le_of_left_le (order.mp l x))

theorem regional (r s : B) :
    Nested (forget r) (forget s) ↔ Disjoint r s ∨ r ≤ s ∨ s ≤ r := by
  refine ⟨fun t => laminar.mp t.once.commutes,?_⟩
  rintro (d|m|m)
  · exact OnePass.nested (confined le_rfl le_rfl d).composite
  · exact comparable_nested (forget_mono m)
  exact (comparable_nested (forget_mono m)).symm

theorem Nested.cross (h : Nested u v) (a : u.Binary) (b : v.Binary) : Cross u v := by
  intro x y d
  refine (inf_eq_left.mpr (h x y)).ge.trans ?_
  rw [inf_sup_left]
  apply sup_le
  · exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (monotone_two.mp (Loss.binary.mpr b) _ _ d)
  exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
    (monotone_two.mp (Loss.binary.mpr a) _ _ d)

theorem binary_nesting (a : u.Binary) (b : v.Binary) :
    Nested u v ↔ SameWhereMoved u v := by
  refine ⟨fun k => (upper_binary a b).mpr ?_,fun m =>
    OnePass.nested (m.cross a b).both⟩
  have p := k.cross a b
  exact ⟨_,p.binary a b,p.permutes.least.mp le_rfl⟩

theorem binary_vector (a : u.Binary) (b : v.Binary) :
    (∃! w, answers w = vector {u,v}) ↔ ∃ t : Loss B, t.Binary ∧ u ≤ t ∧ v ≤ t := by
  rw [← pair_reciprocal,raw_criterion,binary_nesting a b,upper_binary a b]

theorem exact_vector : answers (⊥ : Loss B) = vector {u,v} ↔ u.Apart v := by
  rw [pair]
  refine ⟨fun k => same_input.mpr fun x => ?_,fun h x => ?_⟩
  · apply disjoint_iff.mpr
    rw [doubt,doubt,inf_inf_inf_comm,← k x,← k xᶜ,exact_may,exact_may,inf_compl_eq_bot]
  rw [exact_may,u.range x,v.range x,← sup_inf_left,(h x x).eq_bot,sup_bot_eq]

theorem common_exact (h : Nested u v) : h.common = ⊥ ↔ Recovers {u,v} := by
  rw [recovery,← exact_vector,← h.vector_eq]
  exact ⟨fun t => by rw [t],fun e => (faithful e).symm⟩

#print axioms comparable_nested
#print axioms regional
#print axioms Nested.cross
#print axioms binary_nesting
#print axioms binary_vector
#print axioms exact_vector
#print axioms common_exact

end Simultaneous

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
