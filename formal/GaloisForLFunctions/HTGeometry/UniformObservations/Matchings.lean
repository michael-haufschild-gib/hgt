import GaloisForLFunctions.HTGeometry.UniformObservations.Endpoints
import GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility
import Mathlib.Data.Fintype.Quotient

/-!
# Which joint feasibility data encode partial matchings?

For an arbitrary family of feasible sets, including all higher arities,
there is an injective presentation by pairs in which feasible sets are
exactly partial matchings iff feasibility is determined by pairs and the
exclusion walk passes the parity test. Both endpoint types are quotients
of the original alternatives.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

universe u
variable {E : Type u} {N : Set (Set E)}

/-- A family is determined by the absence of forbidden pairs of distinct members. -/
def Flag (N : Set (Set E)) : Prop :=
  ∀ s, s ∈ N ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → Touch N x y → x = y

variable {X Y : Type*} {l : E → X} {r : E → Y}

/-- All recorded alternatives remain distinguishable. Joint readings must be
exactly partial one-to-one correspondences on the recorded pairs. -/
def Presents (N : Set (Set E)) (l : E → X) (r : E → Y) : Prop :=
  Function.Injective (fun x => (l x, r x)) ∧
    ∀ s, s ∈ N ↔ Set.InjOn l s ∧ Set.InjOn r s

theorem Presents.touch (h : Presents N l r) (x y : E) :
    Touch N x y ↔ l x = l y ∨ r x = r y := by
  rw [Touch, h.2, Set.injOn_pair, Set.injOn_pair]
  by_cases e : x = y
  · subst y
    exact iff_of_true (.inl rfl) (.inl rfl)
  simp only [e, false_or, imp_false, not_and_or, not_not]

def Presents.roles (h : Presents N l r) : Roles N where
  left := Setoid.ker l
  right := Setoid.ker r
  cover := h.touch
  separate _ _ a b := h.1 (Prod.ext a b)

theorem Presents.flag (h : Presents N l r) : Flag N := by
  intro s
  rw [h.2]
  constructor
  · rintro ⟨a, b⟩ x hx y hy t
    exact ((h.touch _ _).mp t).elim (a hx hy) (b hx hy)
  · intro p
    exact ⟨fun x hx y hy e => p hx hy ((h.touch _ _).mpr (.inl e)),
      fun x hx y hy e => p hx hy ((h.touch _ _).mpr (.inr e))⟩

namespace Roles

variable (s : Roles N)

abbrev L := Quotient s.left
abbrev R := Quotient s.right
def row (e : E) : s.L := Quotient.mk s.left e
def col (e : E) : s.R := Quotient.mk s.right e

theorem touch (x y : E) : Touch N x y ↔ s.row x = s.row y ∨ s.col x = s.col y := by
  rw [s.cover, row, row, col, col, Quotient.eq, Quotient.eq]

theorem row_onto : Function.Surjective s.row := Quotient.mk_surjective
theorem col_onto : Function.Surjective s.col := Quotient.mk_surjective

theorem separates : Function.Injective (fun x => (s.row x, s.col x)) :=
  fun _ _ h => s.separate (Quotient.exact (congrArg Prod.fst h))
    (Quotient.exact (congrArg Prod.snd h))

theorem presents (h : Flag N) : Presents N s.row s.col := by
  refine ⟨s.separates, fun t => ?_⟩
  rw [h t]
  constructor
  · intro p
    exact ⟨fun x hx y hy e => p hx hy ((s.touch _ _).mpr (.inl e)),
      fun x hx y hy e => p hx hy ((s.touch _ _).mpr (.inr e))⟩
  · rintro ⟨a, b⟩ x hx y hy e
    exact ((s.touch _ _).mp e).elim (a hx hy) (b hx hy)

end Roles

/-- An intrinsic test, without endpoint types or an assigned orientation on the right. -/
theorem presentation_iff (N : Set (Set E)) :
    (∃ (X Y : Type u) (l : E → X) (r : E → Y),
      Function.Surjective l ∧ Function.Surjective r ∧ Presents N l r) ↔
      Flag N ∧ Consistent N := by
  constructor
  · rintro ⟨_, _, _, _, _, _, h⟩
    exact ⟨h.flag, (roles_iff N).mp ⟨h.roles⟩⟩
  · rintro ⟨a, b⟩
    obtain ⟨s⟩ := (roles_iff N).mpr b
    exact ⟨_, _, _, _, s.row_onto, s.col_onto, s.presents a⟩

theorem presentation_unique {U V : Type*} {p : E → U} {q : E → V}
    (c : Connected N) (a : Presents N l r) (b : Presents N p q) :
    (Setoid.ker l = Setoid.ker p ∧ Setoid.ker r = Setoid.ker q) ∨
    (Setoid.ker l = Setoid.ker q ∧ Setoid.ker r = Setoid.ker p) := by
  rcases a.roles.unique c b.roles with h|h
  · exact .inl ⟨congrArg Roles.left h, congrArg Roles.right h⟩
  · exact .inr ⟨congrArg Roles.left h, congrArg Roles.right h⟩

/-- A feasibility table may itself come from positive tests on points. -/
theorem from_tests {P : Type*} (A : E → P → Prop) :
    (∃ (X Y : Type u) (l : E → X) (r : E → Y),
      Function.Surjective l ∧ Function.Surjective r ∧ Presents (Compatibility.nerve A) l r) ↔
      Flag (Compatibility.nerve A) ∧ Consistent (Compatibility.nerve A) :=
  presentation_iff _

#print axioms presentation_iff
#print axioms presentation_unique
#print axioms from_tests

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
