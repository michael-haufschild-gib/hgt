import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Insert

/-!
# Transporting a binary choice through exclusions

Input is any family of jointly feasible subsets of alternatives. A link is
a forbidden pair of distinct alternatives. At two links sharing an end,
a forbidden pair of other ends preserves a sign, a feasible pair reverses
it. There is a consistent assignment exactly when no closed walk reverses
the sign. Its ambiguity is one simultaneous flip per connected component
containing a link.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E : Type*} {N : Set (Set E)}

/-- Reflexive closure of pairwise exclusion. -/
def Touch (N : Set (Set E)) (x y : E) : Prop := x = y ∨ {x,y} ∉ N

theorem touch_symm (N : Set (Set E)) (x y : E) : Touch N x y ↔ Touch N y x := by
  rw [Touch, Touch, Set.pair_comm x y, eq_comm]

abbrev Joined (N : Set (Set E)) := Relation.ReflTransGen (Touch N)
def Connected (N : Set (Set E)) : Prop := ∀ x y, Joined N x y

theorem joined_reverse {x y : E} (h : Joined N x y) : Joined N y x := by
  induction h with
  | refl => exact .refl
  | tail _ p ih => exact (Relation.ReflTransGen.single ((touch_symm N _ _).mp p)).trans ih

structure Link (N : Set (Set E)) where
  src : E
  dst : E
  ne : src ≠ dst
  touch : Touch N src dst

def Link.reverse (i : Link N) : Link N :=
  ⟨i.dst, i.src, i.ne.symm, (touch_symm N _ _).mp i.touch⟩

/-- The bit records the parity of turns with compatible outer alternatives. -/
inductive Walk {E : Type*} {N : Set (Set E)} : Link N → Link N → Bool → Prop
  | refl (i) : Walk i i false
  | reverse (i) : Walk i i.reverse false
  | keep {i j} : i.src = j.src → Touch N i.dst j.dst → Walk i j false
  | change {i j} : i.src = j.src → ¬ Touch N i.dst j.dst → Walk i j true
  | symm {i j p} : Walk i j p → Walk j i p
  | trans {i j k p q} : Walk i j p → Walk j k q → Walk i k (p ^^ q)

def Consistent (N : Set (Set E)) : Prop := ∀ i : Link N, ¬ Walk i i true

def Colours (f : Link N → Bool) : Prop :=
  ∀ ⦃i j p⦄, Walk i j p → (f i ^^ f j) = p

variable {i j k : Link N} {p q : Bool} {f g : Link N → Bool}

theorem Consistent.parity (h : Consistent N) (a : Walk i j p) (b : Walk i j q) : p = q := by
  have e := a.trans b.symm
  cases p <;> cases q
  · rfl
  · exact (h i e).elim
  · exact (h i e).elim
  · rfl

def components (N : Set (Set E)) : Setoid (Link N) where
  r i j := ∃ p, Walk i j p
  iseqv := ⟨fun i => ⟨_, .refl i⟩, fun ⟨p, h⟩ => ⟨p, h.symm⟩,
    fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.trans b⟩⟩

theorem Colours.consistent (c : Colours f) : Consistent N := by
  intro i h
  exact Bool.false_ne_true ((Bool.xor_self _).symm.trans (c h))

/-- Choose a reference link in each component. The parity from it is well-defined. -/
theorem colours_iff (N : Set (Set E)) : (∃ f : Link N → Bool, Colours f) ↔ Consistent N := by
  refine ⟨fun ⟨_, c⟩ => c.consistent, fun h => ?_⟩
  let root (i : Link N) := Quotient.out (Quotient.mk (components N) i)
  have paths (i : Link N) : ∃ p, Walk (root i) i p :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (components N) i))
  choose f hf using paths
  refine ⟨f, ?_⟩
  intro i j p w
  have e : root i = root j := congrArg Quotient.out
    (Quotient.sound (s := components N) (a := i) (b := j) ⟨p, w⟩)
  have left := hf i
  rw [e] at left
  exact h.parity (left.symm.trans (hf j)) w

theorem same_origin (e : i.src = j.src) : components N i j := by
  by_cases t : Touch N i.dst j.dst
  · exact ⟨_, .keep e t⟩
  · exact ⟨_, .change e t⟩

theorem path_of_joined (h : Joined N i.src j.src) : components N i j := by
  have aux (x : E) (p : Joined N i.src x) : ∀ k : Link N, k.src = x → components N i k := by
    induction p with
    | refl => exact fun k e => same_origin e.symm
    | @tail y z _ t ih =>
      intro k e
      by_cases eq : y = z
      · exact ih k (e.trans eq.symm)
      let l : Link N := ⟨y, z, eq, t⟩
      have a := ih l rfl
      have b : components N l l.reverse := ⟨_, .reverse _⟩
      exact (components N).iseqv.trans a
        ((components N).iseqv.trans b (same_origin e.symm))
  exact aux _ h j rfl

private theorem xor_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem Colours.reverse (c : Colours f) (i : Link N) : f i = f i.reverse :=
  (xor_false_iff _ _).mp (c (.reverse i))

theorem Colours.turn (c : Colours f) (e : i.src = j.src) :
    f i = f j ↔ Touch N i.dst j.dst := by
  rw [← xor_false_iff]
  refine ⟨fun a => ?_, fun t => c (.keep e t)⟩
  by_contra ht
  exact Bool.false_ne_true (a.symm.trans (c (.change e ht)))

theorem Colours.relative (a : Colours f) (b : Colours g) (h : Joined N i.src j.src) :
    (f i ^^ g i) = (f j ^^ g j) := by
  obtain ⟨p, w⟩ := path_of_joined h
  have eq := (a w).trans (b w).symm
  generalize f i = x, f j = y, g i = z, g j = t at *
  cases x <;> cases y <;> cases z <;> cases t <;> first | rfl | contradiction

theorem colours_unique (h : Connected N) (a : Colours f) (b : Colours g) :
    f = g ∨ ∀ i, f i = !(g i) := by
  by_cases eq : f = g
  · exact .inl eq
  right
  obtain ⟨i, ne⟩ := Function.ne_iff.mp eq
  intro j
  have e := a.relative b (i := i) (j := j) (h _ _)
  rw [show (f i ^^ g i) = true from Bool.eq_true_of_not_eq_false
    (fun p => ne ((xor_false_iff _ _).mp p))] at e
  cases x : f j <;> cases y : g j <;> rw [x, y] at e <;> first | rfl | contradiction

#print axioms colours_iff
#print axioms path_of_joined
#print axioms Colours.relative
#print axioms colours_unique

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
