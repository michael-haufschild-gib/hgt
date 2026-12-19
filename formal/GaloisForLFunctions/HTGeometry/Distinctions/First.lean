import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Setoid.Basic

/-!
# The first distinctions of a set

Take every unary observation into an arbitrary set. A first distinction
is visible under relabelling but loses all information under any
irreversible processing of its attained values. Its number of values
is a conclusion. Neither a particular distinction nor the names of
its two values are fixed by the underlying set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y Z : Type*} {f : X → Y}

/-- A relabelling of the source can never be detected. -/
def Silent (f : X → Y) : Prop := ∀ e : Equiv.Perm X, f ∘ e = f

/-- Every postprocessing that leaves a detectable observation is reversible
on the values that occur. Endomaps of the answer set suffice as tests. -/
def First (f : X → Y) : Prop :=
  ¬ Silent f ∧ ∀ u : Y → Y, ¬ Silent (u ∘ f) → ∃ v : Y → Y, v ∘ u ∘ f = f

theorem silent_iff : Silent f ↔ ∀ x y, f x = f y := by
  constructor
  · intro h x y
    have e := congrFun (h (Equiv.swap x y)) x
    rw [Function.comp_apply,Equiv.swap_apply_left] at e
    exact e.symm
  exact fun h e => funext fun x => h (e x) x

theorem detected : ¬ Silent f ↔ ∃ x y, f x ≠ f y := by
  simp only [silent_iff, not_forall]

/-- A visible postprocessing of two values admits decoding in any target. -/
theorem decode {a b : X} (cover : ∀ x, f x = f a ∨ f x = f b)
    (u : Y → Z) (hu : ¬ Silent (u ∘ f)) : ∃ v : Z → Y, v ∘ u ∘ f = f := by
  have h : u (f a) ≠ u (f b) := by
    intro e
    apply hu
    have t (x : X) : u (f x) = u (f a) := by
      rcases cover x with r|r
      · rw [r]
      rw [r,e]
    exact silent_iff.mpr fun x y => (t x).trans (t y).symm
  refine ⟨fun z => if z = u (f a) then f a else f b, ?_⟩
  funext x
  change (if u (f x) = u (f a) then f a else f b) = f x
  rcases cover x with r|r
  · rw [r,if_pos rfl]
  rw [r,if_neg h.symm]

theorem First.covers (h : First f) {a b : X} (n : f a ≠ f b) (x : X) :
    f x = f a ∨ f x = f b := by
  let u : Y → Y := fun y => if y = f a then f a else f b
  have seen : ¬ Silent (u ∘ f) := by
    refine detected.mpr ⟨a,b,?_⟩
    simpa [u,n.symm] using n
  obtain ⟨v,hv⟩ := h.2 u seen
  by_cases g : f x = f a
  · exact .inl g
  right
  have same : u (f x) = u (f b) := by simp only [u,if_neg g,if_neg n.symm]
  exact (congrFun hv x).symm.trans ((congrArg v same).trans (congrFun hv b))

theorem first_iff :
    First f ↔ ∃ a b : X, f a ≠ f b ∧ ∀ x, f x = f a ∨ f x = f b := by
  constructor
  · intro h
    obtain ⟨a,b,n⟩ := detected.mp h.1
    exact ⟨a,b,n,h.covers n⟩
  rintro ⟨a,b,n,c⟩
  exact ⟨detected.mpr ⟨a,b,n⟩,decode c⟩

theorem First.recover (h : First f) (u : Y → Z) (hu : ¬ Silent (u ∘ f)) :
    ∃ v : Z → Y, v ∘ u ∘ f = f := by
  obtain ⟨_,_,_,c⟩ := first_iff.mp h
  exact decode c u hu

theorem First.other (h : First f) (x : X) : ∃ y, f x ≠ f y := by
  obtain ⟨a,b,n⟩ := detected.mp h.1
  by_cases e : f x = f a
  · exact ⟨b,e ▸ n⟩
  exact ⟨a,e⟩

/-- Every visible reading has a first distinction as a consequence. -/
theorem first_below (h : ¬ Silent f) :
    ∃ u : Y → Y, First (u ∘ f) := by
  obtain ⟨a,b,n⟩ := detected.mp h
  refine ⟨fun y => if y = f a then f a else f b,first_iff.mpr ⟨a,b,?_,?_⟩⟩
  · simpa [n.symm] using n
  intro x
  simp only [Function.comp_apply,if_true,if_neg n.symm]
  split
  · exact .inl rfl
  exact .inr rfl

/-- A cut needs no chosen names for its two sides. -/
def question (s : Set X) : X → Prop := fun x => x ∈ s

theorem question_first {s : Set X} :
    First (question s) ↔ s.Nonempty ∧ sᶜ.Nonempty := by
  constructor
  · intro h
    obtain ⟨a,b,n⟩ := detected.mp h.1
    by_cases r : a ∈ s
    · exact ⟨⟨a,r⟩, b, fun t => n (propext ⟨fun _ => t,fun _ => r⟩)⟩
    exact ⟨⟨b,of_not_not fun t => n (propext (iff_of_false r t))⟩,a,r⟩
  rintro ⟨⟨a,u⟩,b,v⟩
  refine first_iff.mpr ⟨a,b,fun e => v (Eq.mp e u),fun x => ?_⟩
  by_cases p : x ∈ s
  · exact .inl (propext (iff_of_true p u))
  exact .inr (propext (iff_of_false p v))

/-- Distinctions are compared up to a change of their answer names. -/
def SameInformation (f : X → Y) (g : X → Z) : Prop :=
  ∀ x y, f x = f y ↔ g x = g y

theorem First.cut (h : First f) (a : X) :
    SameInformation f (question {x | f x = f a}) := by
  obtain ⟨b,n⟩ := h.other a
  intro x y
  change f x = f y ↔ (f x = f a) = (f y = f a)
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  rcases h.covers n x with u|u
  · exact u.trans (Eq.mp e u).symm
  rcases h.covers n y with v|v
  · exact (Eq.mpr e v).trans v.symm
  exact u.trans v.symm

/-- A relabelling-invariant information content is either silent or
fully separating. This also forbids choosing a cut up to complementation
on a set with at least three elements. -/
theorem anonymous_iff :
    (∀ e : Equiv.Perm X, SameInformation f (f ∘ e)) ↔ Silent f ∨ Function.Injective f := by
  constructor
  · intro h
    by_cases v : Silent f
    · exact .inl v
    right
    intro a b eq
    by_contra ne
    apply v
    apply silent_iff.mpr
    intro x y
    by_cases k : x = y
    · rw [k]
    let s := Equiv.swap a x
    have sx : s a = x := Equiv.swap_apply_left _ _
    have bx : s b ≠ x := fun e => ne (s.injective (sx.trans e.symm))
    let t := Equiv.swap (s b) y
    have tx : t x = x := Equiv.swap_apply_of_ne_of_ne bx.symm k
    have ty : t (s b) = y := Equiv.swap_apply_left _ _
    have w : f (t (s a)) = f (t (s b)) := (h (s.trans t) _ _).mp eq
    rwa [sx,tx,ty] at w
  rintro (u|u) e x y
  · exact iff_of_true (silent_iff.mp u x y) (silent_iff.mp u (e x) (e y))
  exact ⟨fun p => congrArg (f ∘ e) (u p), fun p => congrArg f (e.injective (u p))⟩

#print axioms silent_iff
#print axioms first_iff
#print axioms First.recover
#print axioms first_below
#print axioms question_first
#print axioms First.cut
#print axioms anonymous_iff

end GaloisForLFunctions.HTGeometry.Distinctions
