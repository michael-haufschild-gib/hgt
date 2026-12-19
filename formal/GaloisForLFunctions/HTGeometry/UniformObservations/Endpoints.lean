import GaloisForLFunctions.HTGeometry.UniformObservations.Exclusions

/-!
# Reconstructing endpoint types from an untyped exclusion table

Two endpoint names coincide at an alternative if they agree under both
equivalence relations. Distinct alternatives exclude one another exactly
when one endpoint coincides. Existence of such relations is characterized
by the absence of an odd transport loop. On a connected table the two
relations are unique up to exchange, even with missing pairs.
-/

open scoped Classical

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E : Type*} {N : Set (Set E)}

/-- A representation of pairwise exclusion by two endpoint equivalences. -/
structure Roles (N : Set (Set E)) where
  left : Setoid E
  right : Setoid E
  cover : ∀ x y, Touch N x y ↔ left x y ∨ right x y
  separate : ∀ ⦃x y⦄, left x y → right x y → x = y

variable {f : Link N → Bool} {x y z : E}

def Shares (f : Link N → Bool) (b : Bool) (x y : E) : Prop :=
  x = y ∨ ∃ (ne : x ≠ y) (t : Touch N x y), f ⟨x, y, ne, t⟩ = b

/-- A same-colour turn forces the third link and its colour. -/
def Colours.side (c : Colours f) (b : Bool) : Setoid E where
  r := Shares f b
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro x y (eq | ⟨ne, t, h⟩)
      · exact .inl eq.symm
      · exact .inr ⟨ne.symm, (touch_symm N _ _).mp t,
          (c.reverse ⟨x, y, ne, t⟩).symm.trans h⟩
    · rintro x y z (rfl | ⟨ne, t, h⟩) g
      · exact g
      rcases g with rfl | ⟨ne', t', h'⟩
      · exact .inr ⟨ne, t, h⟩
      by_cases eq : x = z
      · exact .inl eq
      let i : Link N := ⟨x, y, ne, t⟩
      let j : Link N := ⟨y, z, ne', t'⟩
      have a : Touch N x z := (c.turn (i := i.reverse) (j := j) rfl).mp
        ((c.reverse i).symm.trans (h.trans h'.symm))
      exact .inr ⟨eq, a, ((c.turn (i := i) (j := ⟨x, z, eq, a⟩) rfl).mpr t').symm.trans h⟩

def Colours.roles (c : Colours f) : Roles N where
  left := c.side false
  right := c.side true
  cover x y := by
    change Touch N x y ↔ Shares f false x y ∨ Shares f true x y
    constructor
    · intro t
      by_cases eq : x = y
      · exact .inl (.inl eq)
      cases e : f ⟨x, y, eq, t⟩
      · exact .inl (.inr ⟨eq, t, e⟩)
      · exact .inr (.inr ⟨eq, t, e⟩)
    · rintro ((h | ⟨_, t, _⟩) | (h | ⟨_, t, _⟩))
      · exact .inl h
      · exact t
      · exact .inl h
      · exact t
  separate := by
    rintro x y (eq | ⟨_, _, a⟩) (e | ⟨_, _, b⟩)
    · exact eq
    · exact eq
    · exact e
    · exact (Bool.false_ne_true (a.symm.trans b)).elim

namespace Roles

variable (s : Roles N) (i j : Link N)

def swap : Roles N where
  left := s.right
  right := s.left
  cover x y := (s.cover x y).trans or_comm
  separate _ _ a b := s.separate b a

noncomputable def colour (i : Link N) : Bool := if s.left i.src i.dst then false else true

theorem left_iff : s.left i.src i.dst ↔ s.colour i = false := by simp [colour]

theorem right_iff : s.right i.src i.dst ↔ s.colour i = true := by
  constructor
  · intro h
    exact if_neg fun l => i.ne (s.separate l h)
  · intro h
    exact ((s.cover _ _).mp i.touch).resolve_left
      fun l => Bool.false_ne_true (((s.left_iff i).mp l).symm.trans h)

private theorem through (r : Setoid E) (a : r i.src i.dst) (b : r j.src j.dst)
    (e : i.src = j.src) : r i.dst j.dst := by
  rw [← e] at b
  exact r.iseqv.trans (r.iseqv.symm a) b

theorem turn (e : i.src = j.src) :
    s.colour i = s.colour j ↔ Touch N i.dst j.dst := by
  rw [s.cover]
  constructor
  · intro eq
    cases a : s.colour i with
    | false => exact .inl (through i j _ ((s.left_iff i).mpr a)
        ((s.left_iff j).mpr (eq.symm.trans a)) e)
    | true => exact .inr (through i j _ ((s.right_iff i).mpr a)
        ((s.right_iff j).mpr (eq.symm.trans a)) e)
  · intro h
    have aux (r : Setoid E) (p : r i.dst j.dst) : r i.src i.dst ↔ r j.src j.dst := by
      rw [← e]
      exact ⟨fun a => r.iseqv.trans a p, fun a => r.iseqv.trans a (r.iseqv.symm p)⟩
    have bit : ∀ a b c : Bool, (a = c ↔ b = c) → a = b := by decide
    rcases h with h|h
    · exact bit _ _ false ((s.left_iff i).symm.trans
        ((aux s.left h).trans (s.left_iff j)))
    · exact bit _ _ true ((s.right_iff i).symm.trans
        ((aux s.right h).trans (s.right_iff j)))

theorem colours : Colours s.colour := by
  intro i j p w
  induction w with
  | refl i => exact Bool.xor_self _
  | reverse i =>
    have eq : s.colour i = s.colour i.reverse := by
      rcases (s.cover _ _).mp i.touch with h|h
      · exact ((s.left_iff i).mp h).trans
          ((s.left_iff i.reverse).mp (s.left.iseqv.symm h)).symm
      · exact ((s.right_iff i).mp h).trans
          ((s.right_iff i.reverse).mp (s.right.iseqv.symm h)).symm
    rw [eq, Bool.xor_self]
  | keep e a => rw [(s.turn _ _ e).mpr a, Bool.xor_self]
  | @change i j e a =>
    have ne := mt (s.turn i j e).mp a
    cases hi : s.colour i <;> cases hj : s.colour j <;>
      first | rfl | exact (ne (hi.trans hj.symm)).elim
  | symm _ ih => rw [Bool.xor_comm, ih]
  | trans _ _ a b => rw [← a, ← b, Bool.xor_assoc, ← Bool.xor_assoc (s.colour _)
      (s.colour _) (s.colour _), Bool.xor_self, Bool.false_xor]

theorem swap_colour : s.swap.colour i = !s.colour i := by
  cases h : s.colour i with
  | false => exact (s.swap.right_iff i).mp ((s.left_iff i).mpr h)
  | true => exact (s.swap.left_iff i).mp ((s.right_iff i).mpr h)

theorem ext_colour {s t : Roles N} (h : s.colour = t.colour) : s = t := by
  have ext (r p : Setoid E)
      (share : ∀ x y, r x y ∨ p x y → Touch N x y)
      (eq : ∀ i : Link N, r i.src i.dst ↔ p i.src i.dst) : r = p := by
    apply Setoid.ext
    intro x y
    by_cases e : x = y
    · subst y
      exact iff_of_true (r.iseqv.refl _) (p.iseqv.refl _)
    exact ⟨fun a => (eq ⟨x, y, e, share x y (.inl a)⟩).mp a,
      fun a => (eq ⟨x, y, e, share x y (.inr a)⟩).mpr a⟩
  have l : s.left = t.left := ext _ _
    (fun x y a => a.elim (fun b => (s.cover x y).mpr (.inl b))
      (fun b => (t.cover x y).mpr (.inl b)))
    (fun i => by rw [s.left_iff i, t.left_iff i, h])
  have r : s.right = t.right := ext _ _
    (fun x y a => a.elim (fun b => (s.cover x y).mpr (.inr b))
      (fun b => (t.cover x y).mpr (.inr b)))
    (fun i => by rw [s.right_iff i, t.right_iff i, h])
  cases s
  cases t
  cases l
  cases r
  rfl

theorem unique (h : Connected N) (t : Roles N) : s = t ∨ s = t.swap := by
  rcases colours_unique h s.colours t.colours with e|e
  · exact .inl (ext_colour e)
  · exact .inr (ext_colour (funext fun i => (e i).trans (t.swap_colour i).symm))

theorem swap_ne (i : Link N) : s.swap ≠ s := by
  intro e
  have h := s.swap_colour i
  rw [e] at h
  cases h' : s.colour i <;> rw [h'] at h <;> contradiction

end Roles

theorem roles_iff (N : Set (Set E)) : Nonempty (Roles N) ↔ Consistent N := by
  refine ⟨fun ⟨s⟩ => s.colours.consistent, fun h => ?_⟩
  obtain ⟨f, c⟩ := (colours_iff N).mpr h
  exact ⟨c.roles⟩

#print axioms roles_iff
#print axioms Roles.unique
#print axioms Roles.swap_ne

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
