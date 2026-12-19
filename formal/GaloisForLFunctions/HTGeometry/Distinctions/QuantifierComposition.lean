import GaloisForLFunctions.HTGeometry.Distinctions.AllWitnessOrders

/-!
# The law of any succession of quantifier tests

A place already tested never changes again. Each place has
three outcomes, untouched, tested universally, or tested for
existence. No ordering of the other places survives.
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

structure Plan (I : Type*) where
  every : Set I
  some : Set I
  apart : Disjoint every some

namespace Plan

variable {p q r : Plan I}

theorem ext (h : p.every = q.every) (k : p.some = q.some) : p = q := by
  cases p; cases q
  dsimp only at h k
  cases h; cases k
  rfl

def check (p : Plan I) (C : Set (Set I)) := possible (rooms C p.every) p.some

def next (p q : Plan I) : Plan I where
  every := p.every ∪ (q.every \ p.some)
  some := p.some ∪ (q.some \ p.every)
  apart := by
    apply Set.disjoint_left.mpr
    rintro i (a|a) (b|b)
    · exact Set.disjoint_left.mp p.apart a b
    · exact b.2 a
    · exact a.2 b
    exact Set.disjoint_left.mp q.apart a.1 b.1

theorem cut_first (p q : Plan I) :
    (p.every ∪ q.every) \ p.some = (p.next q).every := by
  ext i
  exact ⟨fun t => t.1.imp_right (fun h => ⟨h,t.2⟩),
    fun t => t.elim (fun h => ⟨.inl h,Set.disjoint_left.mp p.apart h⟩)
      (fun h => ⟨.inr h.1,h.2⟩)⟩

theorem cut_other (p q : Plan I) :
    (p.some ∪ q.some) \ (p.next q).every = (p.next q).some := by
  ext i
  constructor
  · intro t
    exact t.1.imp_right fun h => ⟨h,fun k => t.2 (.inl k)⟩
  exact fun t => ⟨Or.imp_right And.left t,Set.disjoint_right.mp (p.next q).apart t⟩

theorem apply_next (h : Commuting C) (p q : Plan I) :
    q.check (p.check C) = (p.next q).check C := by
  have l : Disjoint (p.next q).every p.some :=
    Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp (p.next q).apart a (.inl b)
  rw [check,check,← h _ _ p.apart,join,universal_project,cut_first,h _ _ l,merge,
    project_universal,cut_other]
  rfl

def require (A : Set I) : Plan I := ⟨A,∅,Set.disjoint_left.mpr fun _ _ a => a.elim⟩

def allow (A : Set I) : Plan I := ⟨∅,A,Set.disjoint_left.mpr fun _ a => a.elim⟩

theorem require_check (A : Set I) (C : Set (Set I)) : (require A).check C = rooms C A :=
  possible_empty _

theorem allow_check (A : Set I) (C : Set (Set I)) : (allow A).check C = possible C A := by
  simp only [allow,check,rooms_empty]

theorem invariant (h : Commuting C) (p : Plan I) : Commuting (p.check C) := by
  intro A B t
  rw [← allow_check,← require_check,← require_check A (p.check C),← allow_check,
    apply_next h,apply_next h,apply_next h,apply_next h]
  apply congrArg (fun q => check q C)
  apply ext <;> ext i <;>
    simp only [next,require,allow,Set.mem_union,Set.mem_sdiff,Set.notMem_empty] <;>
    have g : i ∈ A → i ∉ B := fun u => Set.disjoint_left.mp t u <;> tauto

end Plan

#print axioms Plan.cut_first
#print axioms Plan.cut_other
#print axioms Plan.apply_next
#print axioms Plan.require_check
#print axioms Plan.allow_check
#print axioms Plan.invariant

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
