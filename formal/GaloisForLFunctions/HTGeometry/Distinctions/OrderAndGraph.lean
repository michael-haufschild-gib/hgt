import GaloisForLFunctions.HTGeometry.Distinctions.ObservableUnit

/-!
# Interacting labels form an ordered graph

First occurrences give a strict order. For each later label
a prior label either contributes a reversal before that label
or does not. Since every pair is ordered, these choices are a
single arbitrary set of unordered pairs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

variable {k : I} {E : Set (Slot I)}

theorem precedes_cons (i j k : I) (w : List I) :
    i ∈ earlier (k :: w) j ↔ k ≠ j ∧ (i = k ∨ i ∈ earlier w j) := by
  by_cases e : k = j
  · subst k
    rw [first_iff.mpr (rfl : j = j)]
    exact iff_of_false (Set.notMem_empty _) (fun t => t.1 rfl)
  rw [earlier_cons e,Set.mem_insert_iff,and_iff_right e]

theorem precedes_ne (p : i ∈ earlier w j) : i ≠ j :=
  fun e => prior_avoids j w (e ▸ p)

theorem precedes_trans (a : i ∈ earlier w j) (b : j ∈ earlier w k) : i ∈ earlier w k := by
  induction w with
  | nil => exact ((List.mem_nil_iff _).mp a).elim
  | cons l w h =>
    rw [precedes_cons] at a b ⊢
    exact ⟨b.1,a.2.imp_right fun m => h m (b.2.resolve_left (Ne.symm a.1))⟩

theorem precedes_asymm (a : i ∈ earlier w j) : j ∉ earlier w i :=
  fun b => precedes_ne (precedes_trans a b) rfl

theorem precedes_total (m : i ∈ letters w) (n : i ≠ j) :
    i ∈ earlier w j ∨ j ∈ earlier w i := by
  induction w with
  | nil => exact ((List.mem_nil_iff _).mp m).elim
  | cons k w h =>
    rw [precedes_cons,precedes_cons]
    by_cases a : k = i
    · subst k; exact Or.inl ⟨n,Or.inl rfl⟩
    by_cases b : k = j
    · subst k; exact Or.inr ⟨a,Or.inl rfl⟩
    exact (h ((List.mem_cons.mp m).resolve_left (Ne.symm a))).imp
      (fun t => ⟨b,Or.inr t⟩) (fun t => ⟨a,Or.inr t⟩)

def joins (E : Set (Slot I)) (i j : I) := ∃ n : i ≠ j, duo n ∈ E

theorem joins_iff (n : i ≠ j) : joins E i j ↔ duo n ∈ E :=
  ⟨fun ⟨_,e⟩ => e,fun e => ⟨n,e⟩⟩

theorem joins_symm : joins E i j ↔ joins E j i :=
  ⟨fun ⟨n,t⟩ => ⟨n.symm,by rw [duo_rev]; exact t⟩,
   fun ⟨n,t⟩ => ⟨n.symm,by rw [duo_rev]; exact t⟩⟩

def graph (T : Good I) :=
  {e : Slot I | ∃ i j, ∃ n : i ≠ j, e = duo n ∧ i ∈ (datum T).front j}

theorem graph_iff (T : Good I) (i j : I) :
    joins (graph T) i j ↔ i ∈ (datum T).front j ∨ j ∈ (datum T).front i := by
  constructor
  · rintro ⟨n,x,y,p,e,t⟩
    rcases (duo_eq n p).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl t
    exact Or.inr t
  rintro (h|h)
  · have n := precedes_ne ((datum T).bounded _ h)
    exact ⟨n,i,j,n,rfl,h⟩
  have n := precedes_ne ((datum T).bounded _ h)
  exact ⟨n.symm,j,i,n,duo_rev n,h⟩

theorem front_iff (T : Good I) (i j : I) :
    i ∈ (datum T).front j ↔ i ∈ earlier (datum T).order j ∧ joins (graph T) i j := by
  rw [graph_iff]
  exact ⟨fun t => ⟨(datum T).bounded _ t,Or.inl t⟩,fun t =>
    t.2.resolve_right fun h => precedes_asymm t.1 ((datum T).bounded _ h)⟩

#print axioms precedes_ne
#print axioms precedes_trans
#print axioms precedes_total
#print axioms graph_iff
#print axioms front_iff

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
