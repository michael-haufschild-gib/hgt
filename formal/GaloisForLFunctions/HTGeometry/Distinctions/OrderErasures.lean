import GaloisForLFunctions.HTGeometry.Distinctions.CubeDistances
import GaloisForLFunctions.HTGeometry.Distinctions.NonnegativeErasures
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Antichain

/-!
# Record families of partial orders

Take every lower set as a record. Antichains are precisely the
independently adjustable directions. Arbitrary signed erasure
is always possible. Positive erasure of the complement of a
region is possible exactly when that region is order convex.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

namespace OrderRecords

variable {I R : Type*} [PartialOrder I] {A B S T o : Set I} {i j k : I}

def ideals (I : Type*) [PartialOrder I] := {S : Set I | IsLowerSet S}

def below (A : Set I) := {i | ∃ j ∈ A, i ≤ j}

theorem contains_below (m : i ∈ A) : i ∈ below A := ⟨i,m,le_rfl⟩

theorem below_closed (A : Set I) : IsLowerSet (below A) := by
  rintro i j h ⟨k,m,l⟩
  exact ⟨_,m,h.trans l⟩

theorem antichain (s : A ∈ shattered (ideals I)) : IsAntichain (· ≤ ·) A := by
  intro i a j b n p
  obtain ⟨T,t,e⟩ := s {j}
  have k := (match_iff.mp e j b).mpr rfl
  exact n ((match_iff.mp e i a).mp (t p k))

theorem realizable (h : IsAntichain (· ≤ ·) A) : A ∈ fixedOutside (ideals I) := by
  refine ⟨below A,fun T t k j l u => ?_⟩
  have r : k ∈ below A := by
    by_cases a : k ∈ A
    · exact contains_below a
    exact (match_iff.mp t k a).mp u
  by_cases m : j ∈ A
  · obtain ⟨i,b,p⟩ := r
    have e : j = i := by_contra fun n => h m b n (l.trans p)
    exact (le_antisymm l (p.trans e.ge)).symm ▸ u
  exact (match_iff.mp t j m).mpr (below_closed A l r)

theorem free : A ∈ shattered (ideals I) ↔ IsAntichain (· ≤ ·) A :=
  ⟨antichain,fun h => fixed_shatters (realizable h)⟩

theorem independent (I : Type*) [PartialOrder I] : Independent (ideals I) :=
  fun _ h => realizable (antichain h)

theorem retained (h : Allowed (ideals I) A o) : A.OrdConnected := by
  have t : IsLowerSet (patch A o Set.univ) := h _ isLowerSet_univ
  have u : IsLowerSet (patch A o ∅) := h _ isLowerSet_empty
  refine ⟨fun i a k b j p => ?_⟩
  by_contra n
  have r := t p.2 (Or.inr ⟨trivial,b⟩)
  have l := r.resolve_right fun g => n g.2
  exact (u p.1 (Or.inl l)).elim (fun w => w.2 a) (fun w => w.1.elim)

theorem lower_default (p : A.OrdConnected) : Allowed (ideals I) A (below A) := by
  rintro S s k i l (⟨⟨j,m,u⟩,n⟩|⟨b,a⟩)
  · exact .inl ⟨⟨j,m,l.trans u⟩,fun t => n (p.out t m ⟨l,u⟩)⟩
  by_cases h : i ∈ A
  · exact .inr ⟨s l b,h⟩
  exact .inl ⟨⟨_,a,l⟩,h⟩

theorem convex_iff : (∃ o, Allowed (ideals I) A o) ↔ A.OrdConnected :=
  ⟨fun ⟨_,h⟩ => retained h,fun p => ⟨_,lower_default p⟩⟩

theorem positive [Fintype I] [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    [Nontrivial R] : PositiveAt (ideals I) A R ↔ A.OrdConnected :=
  positive_at.trans convex_iff

#print axioms antichain
#print axioms realizable
#print axioms free
#print axioms independent
#print axioms retained
#print axioms lower_default
#print axioms convex_iff
#print axioms positive

end OrderRecords

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
