import GaloisForLFunctions.HTGeometry.Distinctions.ObservationAndReset

/-!
# Compatibility of partial assignments

A plan can settle a place positively or negatively or leave it
open. Plans commute precisely in the absence of contradictory
settlements. With a conflict, a single binary test distinguishes
the two orders.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

namespace Plan

variable {p q r : Plan I}

theorem associative (p q r : Plan I) : (p.next q).next r = p.next (q.next r) := by
  apply faithful
  intro S
  simp only [replace_next]

theorem redundancy (p q : Plan I) : (p.next q).next p = p.next q := by
  apply faithful
  intro S
  rw [replace_next,replace_next,replace_next]
  ext i
  simp only [replace,Set.mem_union,Set.mem_sdiff]
  tauto

theorem fixed (p : Plan I) : p.next p = p := by
  apply faithful
  intro S
  rw [replace_next]
  ext i
  simp only [replace,Set.mem_union,Set.mem_sdiff]
  tauto

def Consistent (p q : Plan I) := Disjoint p.every q.some ∧ Disjoint q.every p.some

theorem agree (i : I) :
    (∀ S, i ∈ (p.next q).replace S ↔ i ∈ (q.next p).replace S) ↔
      ¬(i ∈ p.every ∧ i ∈ q.some) ∧ ¬(i ∈ q.every ∧ i ∈ p.some) := by
  have a : i ∈ p.every → i ∉ p.some := fun m => Set.disjoint_left.mp p.apart m
  have b : i ∈ q.every → i ∉ q.some := fun m => Set.disjoint_left.mp q.apart m
  constructor
  · intro h
    have k := h ∅
    simp only [positive_part,next,Set.mem_union,Set.mem_sdiff] at k
    tauto
  intro h S
  rw [replace_next,replace_next]
  simp only [replace,Set.mem_union,Set.mem_sdiff]
  tauto

theorem commute : p.next q = q.next p ↔ Consistent p q := by
  constructor
  · intro h
    have m (i : I) := (agree (p := p) (q := q) i).mp (by rw [h]; exact fun _ => Iff.rfl)
    exact ⟨Set.disjoint_left.mpr fun _ s t => (m _).1 ⟨s,t⟩,
      Set.disjoint_left.mpr fun _ s t => (m _).2 ⟨s,t⟩⟩
  intro h
  exact faithful fun S => Set.ext fun i => (agree i).mpr
    ⟨fun k => Set.disjoint_left.mp h.1 k.1 k.2,fun k => Set.disjoint_left.mp h.2 k.1 k.2⟩ S

theorem commute_actions :
    (∀ C, Commuting C → q.check (p.check C) = p.check (q.check C)) ↔ Consistent p q := by
  rw [← commute,on_all]
  exact forall_congr' fun _ => forall_congr' fun h => by rw [apply_next h,apply_next h]

def empty (I : Type*) : Plan I := require ∅

def normal : List (Plan I) → Plan I
  | [] => empty I
  | p :: w => p.next (normal w)

def run : List (Plan I) → Set (Set I) → Set (Set I)
  | [], C => C
  | p :: w, C => run w (p.check C)

theorem words (h : Commuting C) (w : List (Plan I)) :
    run w C = (normal w).check C := by
  induction w generalizing C with
  | nil => rw [run,normal,empty,require_check,rooms_empty]
  | cons p w ih => rw [run,normal,ih (invariant h p),apply_next h]

theorem equal_words (w v : List (Plan I)) :
    (∀ C, Commuting C → run w C = run v C) ↔ normal w = normal v := by
  rw [on_all]
  exact forall_congr' fun _ => forall_congr' fun h => by rw [words h,words h]

end Plan

#print axioms Plan.associative
#print axioms Plan.redundancy
#print axioms Plan.fixed
#print axioms Plan.agree
#print axioms Plan.commute
#print axioms Plan.commute_actions
#print axioms Plan.words
#print axioms Plan.equal_words

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
