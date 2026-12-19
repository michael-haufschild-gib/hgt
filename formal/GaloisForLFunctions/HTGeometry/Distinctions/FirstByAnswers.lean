import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfTwoExchanges

/-!
# First changes measured on questions

Whether first changes measured on the questions coincide
with those measured on the items depends on singular changes
that disturb exactly two questions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

def FirstAnswer (H : Set (Set X)) (f : X → X) :=
  Admissible H f ∧ f ≠ id ∧ ∀ g, Admissible H g → g ≠ id →
    changed H g ⊆ changed H f → changed H f ⊆ changed H g

def SameFirst (a : Q → Set X) :=
  ∀ f, FirstMove (Set.range a) f ↔ FirstAnswer (Set.range a) f

theorem swap_moved (n : i ≠ j) : moved (swap i j) = ({i,j} : Set Q) := by
  ext z
  change (¬ swap i j z = z) ↔ z ∈ _
  rw [swap_fixed,Set.mem_insert_iff,Set.mem_singleton_iff]
  grind only

theorem Code.fewer_answers (d : Reduced a) (u : Code a f s) (v : Code a g t) :
    changed (Set.range a) f ⊆ changed (Set.range a) g ↔ moved s ⊆ moved t := by
  constructor
  · exact fun k _ m => (v.affects d).mp (k ((u.affects d).mpr m))
  intro k D b
  obtain ⟨i,rfl⟩ := b.1
  exact (v.affects d).mpr (k ((u.affects d).mp b))

theorem NoCopy.two (h : NoCopy a) (p : Valid a s) (k : s ≠ id) :
    ∃ i j, i ≠ j ∧ i ∈ moved s ∧ j ∈ moved s := by
  obtain ⟨i,n⟩ := Function.ne_iff.mp k
  by_contra m
  have e : s = send i (s i) := by
    funext z
    by_cases t : z = i
    · rw [t,sends]
    rw [unchanged t]
    exact by_contra fun b => m ⟨i,z,Ne.symm t,n,b⟩
  exact h i _ (Ne.symm n) (e ▸ p)

theorem first_answer (d : Reduced a) (h : Pure a) (u : Code a f s) :
    FirstAnswer (Set.range a) f ↔ ∃ i j, i ≠ j ∧ moved s = {i,j} := by
  have k := h.no_copy d
  constructor
  · intro m
    obtain ⟨i,j,n,b,c⟩ := k.two u.valid (mt (u.trivial d).mpr m.2.1)
    obtain ⟨g,l⟩ := valid.mp (h.1 i j)
    have r : moved (swap i j) ⊆ moved s := by
      rw [swap_moved n]
      rintro _ (rfl|rfl)
      · exact b
      exact c
    have e := m.2.2 g l.admissible (mt (l.trivial d).mp (swap_ne n)) ((l.fewer_answers d u).mpr r)
    exact ⟨i,j,n,(Set.Subset.antisymm ((u.fewer_answers d l).mp e) r).trans (swap_moved n)⟩
  rintro ⟨i,j,n,e⟩
  refine ⟨u.admissible,fun y => ?_,fun g v m t => ?_⟩
  · have b : s i ≠ i := e.ge (.inl rfl)
    exact b (congrFun ((u.trivial d).mp y) i)
  obtain ⟨t',w⟩ := admissible_iff.mp v
  obtain ⟨p,q,b,c,r⟩ := k.two w.valid (mt (w.trivial d).mpr m)
  apply (u.fewer_answers d w).mpr
  have l := ((w.fewer_answers d u).mp t).trans e.le
  have z : p = i ∨ p = j := l c
  have y : q = i ∨ q = j := l r
  rw [e]
  intro x m
  have z' : x = i ∨ x = j := m
  rcases (show x = p ∨ x = q by grind only) with rfl|rfl
  · exact c
  exact r

#print axioms swap_moved
#print axioms Code.fewer_answers
#print axioms NoCopy.two
#print axioms first_answer

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
