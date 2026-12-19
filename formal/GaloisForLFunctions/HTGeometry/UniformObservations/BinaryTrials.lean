import GaloisForLFunctions.HTGeometry.UniformObservations.Neighbourhoods

/-!
# A binary law from comparisons of single trials

A response takes two original alternatives as inputs. On an excluded
pair it returns one of them. With one input held fixed the possible
outputs exclude each other. Changing which slot is held fixed at the
same alternative gives mutually compatible outputs away from it.
These tests never reuse an output as an input.

The tests force a rectangular band. Every excluded pair returns its
two members in the two orders. A compatible pair returns its two
common blockers. There are no further choices beyond global reversal.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Binary

open LocalTests

variable {E : Type*} {N : Set (Set E)} {m n : E → E → E} {x y z : E}

/-- All three tests compare unnested input pairs and their answers. -/
def Responds (N : Set (Set E)) (m : E → E → E) : Prop :=
  (∀ x y, Touch N x y → m x y = x ∨ m x y = y) ∧
  (∀ x y z, Touch N (m x y) (m x z) ∧ Touch N (m y x) (m z x)) ∧
  ∀ x y z, Touch N (m x y) (m z x) → m x y = x ∨ m z x = x

def reverse (m : E → E → E) (x y : E) := m y x

/-- The graph predicts the unordered response directly. -/
def Answer (N : Set (Set E)) (x y z : E) : Prop :=
  (Touch N x y ∧ (z = x ∨ z = y)) ∨ (¬ Touch N x y ∧ Touch N x z ∧ Touch N z y)

namespace Responds

variable (h : Responds N m)

include h

theorem reversed : Responds N (reverse m) :=
  ⟨fun _ _ t => (h.1 _ _ t.flip).symm,fun x y z => (h.2.1 x y z).symm,
    fun _ _ _ t => (h.2.2 _ _ _ t.flip).symm⟩

theorem self (x : E) : m x x = x := (h.1 _ _ (.inl rfl)).elim id id

theorem reaches (x y : E) : Touch N x (m x y) := by
  have p := (h.2.1 x x y).1
  rwa [h.self] at p

theorem connected : Connected N := fun x y =>
  (Relation.ReflTransGen.single (h.reaches x y)).tail (h.reversed.reaches y x).flip

theorem holds (e : m x y = z) : m z x = x := by
  subst z
  rcases h.1 _ _ (h.reaches x y).flip with q|q
  · have u := h.2.2 x y (m x y) (Or.inl q.symm)
    exact u.elim (fun a => q.trans a) id
  exact q

theorem symm (e : m x y = y) : m y x = x := h.holds e

theorem trans (a : m x y = y) (b : m y z = z) : m x z = z := by
  have xy : Touch N x y := a ▸ h.reaches x y
  have xz := (h.2.1 y x z).1
  rw [h.symm a,b] at xz
  rcases h.1 _ _ xz with e|e
  · have t : Touch N (m z y) (m x z) := by rwa [h.symm b,e,touch_symm]
    rcases h.2.2 z y x t with p|p
    · exact (h.symm b).symm.trans p ▸ a
    · exact p
  exact e

def side : Setoid E where
  r x y := m x y = y
  iseqv := ⟨h.self,fun p => h.symm p, fun a b => h.trans a b⟩

def roles : Roles N where
  left := h.side
  right := h.reversed.side
  cover x y := by
    change Touch N x y ↔ m x y = y ∨ m y x = y
    constructor
    · intro t
      rcases h.1 _ _ t with a|a
      · exact .inr (h.reversed.symm (x := y) (y := x) a)
      exact .inl a
    · rintro (p|p)
      · exact p ▸ h.reaches x y
      · exact p ▸ (h.reversed.reaches x y : Touch N x (m y x))
  separate x y a b := by
    change m x y = y at a
    change m y x = y at b
    exact (h.symm a).symm.trans b

theorem incident (x y : E) : h.roles.left x (m x y) ∧ h.roles.right y (m x y) :=
  ⟨h.symm (h.holds (x := x) (y := y) rfl),
    h.reversed.symm (h.reversed.holds (x := y) (y := x) rfl)⟩

theorem fills : Fills h.roles := fun a _ c _ _ => ⟨_,h.incident a c⟩

theorem output_iff : m x y = z ↔ h.roles.left x z ∧ h.roles.right y z := by
  refine ⟨by rintro rfl; exact h.incident _ _,fun p => ?_⟩
  have q := h.incident x y
  exact h.roles.separate (h.roles.left.iseqv.trans (h.roles.left.iseqv.symm q.1) p.1)
    (h.roles.right.iseqv.trans (h.roles.right.iseqv.symm q.2) p.2)

/-- Each nesting retains only its two outer inputs. -/
theorem collapse (x y z : E) : m (m x y) z = m x z ∧ m x (m y z) = m x z := by
  have a := h.incident x z
  exact ⟨h.output_iff.mpr ⟨h.roles.left.iseqv.trans
      (h.roles.left.iseqv.symm (h.incident x y).1) a.1,a.2⟩,
    h.output_iff.mpr ⟨a.1,h.roles.right.iseqv.trans
      (h.roles.right.iseqv.symm (h.incident y z).2) a.2⟩⟩

theorem associative (x y z : E) : m (m x y) z = m x (m y z) :=
  (h.collapse x y z).1.trans (h.collapse x y z).2.symm

theorem distinct (e : m x y = m y x) : x = y := by
  have t := h.incident x y
  rw [e] at t
  have u := h.incident y x
  exact h.roles.separate (h.roles.left.iseqv.trans t.1 (h.roles.left.iseqv.symm u.1))
    (h.roles.right.iseqv.trans u.2 (h.roles.right.iseqv.symm t.2))

theorem possible (x y : E) : Answer N x y (m x y) := by
  by_cases e : Touch N x y
  · exact .inl ⟨e,h.1 _ _ e⟩
  · exact .inr ⟨e,h.reaches _ _,(h.reversed.reaches _ _).flip⟩

theorem unordered : Answer N x y z ↔ z = m x y ∨ z = m y x := by
  constructor
  · rintro (⟨p,a⟩|⟨p,u,v⟩)
    · rcases h.1 x y p with b|b
      · have e : m y x = y := h.reversed.symm (x := y) (y := x) b
        rwa [b,e]
      · rw [h.symm b,b]
        exact a.symm
    rcases (h.roles.cover _ _).mp u with a|a <;> rcases (h.roles.cover _ _).mp v with b|b
    · exact (p ((h.roles.cover _ _).mpr (.inl (h.roles.left.iseqv.trans a b)))).elim
    · exact .inl (h.output_iff.mpr ⟨a,h.roles.right.iseqv.symm b⟩).symm
    · exact .inr (h.output_iff.mpr ⟨h.roles.left.iseqv.symm b,a⟩).symm
    · exact (p ((h.roles.cover _ _).mpr (.inr (h.roles.right.iseqv.trans a b)))).elim
  · rintro (rfl|rfl)
    · exact h.possible x y
    · have u := h.reversed.possible x y
      exact u

theorem classification (g : Responds N n) : n = m ∨ n = reverse m := by
  rcases g.roles.unique h.connected h.roles with e|e
  · left
    funext x y
    apply g.output_iff.mpr
    rw [e]
    exact h.incident x y
  · right
    funext x y
    apply g.output_iff.mpr
    rw [e]
    exact (h.incident y x).symm

theorem orientation (g : Responds N n) (ne : x ≠ y) (e : n x y = m x y) : n = m := by
  rcases h.classification g with u|u
  · exact u
  · subst n
    exact (ne (h.distinct e.symm)).elim

/-- The previously studied alternating composition is the restriction of
the binary response to an alternating pair of contacts. -/
theorem restriction (a b c d : E) :
    table h.roles a b c d ↔ m b a = b ∧ m b c = c ∧ m a c = d := by
  rw [h.output_iff (x := a) (y := c)]
  rfl

end Responds

/-- An unlabelled geometric test for existence of the binary operation. -/
theorem exists_iff (N : Set (Set E)) :
    (∃ m, Responds N m) ↔ Connected N ∧ NoClaw N ∧ NoDiamond N ∧ Squares N := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨h.connected,h.roles.noClaw,h.roles.noDiamond,(fills_iff_squares _).mp h.fills⟩
  · rintro ⟨c,k,d,sq⟩
    obtain ⟨s⟩ := roles_of_local c k d sq
    have cl := (fills_iff_closed s).mp ((fills_iff_squares s).mpr sq)
    have pick (x y : E) : ∃ z, s.left x z ∧ s.right y z := by
      obtain ⟨z,a,b⟩ := s.generated s.observed_at cl (c x y)
      exact ⟨z,Quotient.exact a.symm, Quotient.exact b.symm⟩
    choose m p using pick
    have same {x y z} (u : s.left x z) (v : s.right y z) : m x y = z :=
      s.separate (s.left.iseqv.trans (s.left.iseqv.symm (p x y).1) u)
        (s.right.iseqv.trans (s.right.iseqv.symm (p x y).2) v)
    refine ⟨m,fun x y t => ?_,fun x y z => ?_,fun x y z t => ?_⟩
    · rcases (s.cover _ _).mp t with a|a
      · exact .inr (same a (s.right.iseqv.refl _))
      · exact .inl (same (s.left.iseqv.refl _) (s.right.iseqv.symm a))
    · exact ⟨(s.cover _ _).mpr (.inl (s.left.iseqv.trans
        (s.left.iseqv.symm (p x y).1) (p x z).1)),
        (s.cover _ _).mpr (.inr (s.right.iseqv.trans
          (s.right.iseqv.symm (p y x).2) (p z x).2))⟩
    · rcases (s.cover _ _).mp t with a|a
      · exact .inr (s.separate (s.left.iseqv.symm (s.left.iseqv.trans (p x y).1 a))
          (s.right.iseqv.symm (p z x).2))
      · exact .inl (s.separate (s.left.iseqv.symm (p x y).1)
          (s.right.iseqv.trans a (s.right.iseqv.symm (p z x).2)))

#print axioms Responds.collapse
#print axioms Responds.associative
#print axioms Responds.unordered
#print axioms Responds.classification
#print axioms Responds.orientation
#print axioms Responds.restriction
#print axioms exists_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Binary
