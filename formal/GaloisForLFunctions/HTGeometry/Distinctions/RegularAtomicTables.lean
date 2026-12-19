import GaloisForLFunctions.HTGeometry.Distinctions.CountingAtomicRegions
import GaloisForLFunctions.HTGeometry.Distinctions.ConcurrentProducts

/-!
# Atomic systems with arbitrary products

For a proper small or co-small algebra, regularity of
the threshold is exactly what upgrades gluing of partial
exchanges to arbitrary products of independent losses.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

open Readings.Incidence.Unions

open Cardinal

variable {κ μ : Cardinal.{v}}

open Elementary Atoms

variable {D E : Set (Point B)}

variable [IsAtomic B]

theorem small_joins_atoms (k : κ.IsRegular) (h : Threshold B κ) : SmallJoins B κ := by
  intro U m
  let s := ⋃ i : U, points i.val
  have a : Represented s := by
    apply (h s).mpr
    by_cases y : ∀ i : U, #(points i.val) < κ
    · exact .inl ((card_iUnion_lt_iff_forall_of_isRegular k m).mpr y)
    obtain ⟨i,l⟩ := not_forall.mp y
    have r := ((h _).mp (represented i.val)).resolve_left l
    have t : points i.val ⊆ s := fun _ g => Set.mem_iUnion.mpr ⟨i,g⟩
    exact .inr ((mk_le_mk_of_subset (Set.compl_subset_compl.mpr t)).trans_lt r)
  obtain ⟨z,e⟩ := a
  refine ⟨z,fun x b => inclusion.mp ?_,fun x b => inclusion.mp ?_⟩
  · rw [e]
    exact fun _ l => Set.mem_iUnion.mpr ⟨⟨x,b⟩,l⟩
  rw [e]
  intro i l
  obtain ⟨j,t⟩ := Set.mem_iUnion.mp l
  exact inclusion.mpr (b j.property) t

theorem helly_of_regular (k : κ.IsRegular) (h : Threshold B κ) : Helly B := by
  have b := small_joins_atoms k h
  exact (((atomic_size_test b).mpr h).crossing b).solutions.helly

theorem atomic_classification (a : ¬CompleteInside (⊤ : B)) :
    Helly B ↔ ∃ κ, κ.IsRegular ∧ Threshold B κ := by
  obtain ⟨κ,g⟩ := first_gap.mp a
  refine ⟨fun h => ⟨κ,g.regular,(atomic_size_test g.1).mp ((size_test g).mp h)⟩,?_⟩
  rintro ⟨_,k,l⟩
  exact helly_of_regular k l

theorem regular_test (b : ℵ₀ ≤ κ) (h : Threshold B κ) :
    Products B ↔ #(Point B) < κ ∨ κ.IsRegular := by
  rw [products,← size_complete b h]
  refine ⟨fun k => or_iff_not_imp_left.mpr fun n => ?_,?_⟩
  · obtain ⟨μ,m,t⟩ := (atomic_classification n).mp k
    exact (unique_size n m.aleph0_le t b h) ▸ m
  rintro (a|a)
  · exact classification.mpr (.inl a)
  exact helly_of_regular a h

#print axioms small_joins_atoms
#print axioms helly_of_regular
#print axioms atomic_classification
#print axioms regular_test

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
