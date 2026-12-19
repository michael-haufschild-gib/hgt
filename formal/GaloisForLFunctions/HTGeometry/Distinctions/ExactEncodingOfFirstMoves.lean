import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringATransformation

/-!
# The encoding reflects minimal movement

Every smaller movement automatically fixes the reference
items. Thus taking a first nonidentity action in an arbitrary
transformation monoid commutes with unary encoding.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {F G : Carrier X → Carrier X} {i j : Marker X} {P Q : Set (X × X)}

theorem available (k : Closed M) (i : Marker X) : ∃ P, accepts M i P := by
  cases i with
  | data => exact ⟨_,rfl⟩
  | row x => exact ⟨_,rfl⟩
  | cylinder => exact ⟨_,∅,rfl⟩
  | graph => exact ⟨_,id,k.1,rfl⟩

theorem differentiates (x y : X) (i : Marker X) :
    ∃ D ∈ table M, Sum.inl (x,y) ∈ D ∧ Sum.inr i ∉ D := by
  by_cases l : i = .data
  · exact ⟨_,stamped (show accepts M (.row x) {p : X × X | p.1 = x} from rfl),
      rfl,fun n => nomatch l.symm.trans (stamp_test.mp n)⟩
  exact ⟨_,stamped (show accepts M .data Set.univ from rfl),Set.mem_univ (x,y),fun n =>
    l (stamp_test.mp n)⟩

theorem table_separates (k : Closed M) : Separates (table M) := by
  rintro (⟨x,y⟩|i) (⟨v,w⟩|j) h
  · have a : v = x := (h _ (stamped
      (show accepts M (.row x) {p : X × X | p.1 = x} from rfl))).mp rfl
    have b : w = y := (h _ (stamped
      (show accepts M .cylinder (Prod.snd ⁻¹' {y}) from ⟨{y},rfl⟩))).mp rfl
    rw [a,b]
  · obtain ⟨_,t,l,n⟩ := differentiates (M := M) x y j
    exact (n ((h _ t).mp l)).elim
  · obtain ⟨_,t,l,n⟩ := differentiates (M := M) v w i
    exact (n ((h _ t).mpr l)).elim
  obtain ⟨P,l⟩ := available k i
  have a : j = i := stamp_test.mp ((h _ (stamped l)).mp rfl)
  rw [a]

theorem action_trivial : action f = id ↔ f = id := by
  rw [← action_id,action_injective.eq_iff]

theorem action_support : moved (action f) ⊆ moved (action g) ↔ moved f ⊆ moved g := by
  rw [fewer,fewer]
  constructor
  · intro h x k
    have t := h (.inl (x,x)) (by rw [action,k])
    exact congrArg Prod.snd (Sum.inl.inj t)
  rintro t (⟨x,y⟩|i) e
  · have q : g y = y := congrArg Prod.snd (Sum.inl.inj e)
    rw [action,t y q]
  rfl

theorem all_below (k : Closed M) :
    (Admissible (table M) F ∧ moved F ⊆ moved (action f)) ↔
      ∃ g ∈ M, moved g ⊆ moved f ∧ F = action g := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨g,⟨t,rfl⟩,_⟩ := (realize k).mp ⟨a,fun i => fewer.mp h (.inr i) rfl⟩
    exact ⟨_,t,action_support.mp h,rfl⟩
  rintro ⟨g,t,h,rfl⟩
  exact ⟨action_admissible k t,action_support.mpr h⟩

def FirstIn (M : Set (X → X)) (f : X → X) :=
  f ∈ M ∧ f ≠ id ∧ ∀ g ∈ M, g ≠ id → moved g ⊆ moved f → moved f ⊆ moved g

theorem first_iff (k : Closed M) : FirstMove (table M) (action f) ↔ FirstIn M f := by
  refine ⟨fun h => ⟨diagonal k h.1,mt action_trivial.mpr h.2.1,fun g t n l =>
    action_support.mp (h.2.2 _ (action_admissible k t) (mt action_trivial.mp n)
      (action_support.mpr l))⟩,?_⟩
  rintro ⟨m,d,t⟩
  refine ⟨action_admissible k m,mt action_trivial.mp d,fun F a n r => ?_⟩
  obtain ⟨g,p,l,rfl⟩ := (all_below k).mp ⟨a,r⟩
  exact action_support.mpr (t _ p (mt action_trivial.mpr n) l)

#print axioms table_separates
#print axioms action_trivial
#print axioms action_support
#print axioms all_below
#print axioms first_iff

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
