import Mathlib.Order.WellFounded
import Mathlib.Data.List.Perm.Basic

/-!
# Unique label multiplicities from a local exchange square

No product, division, arithmetic of labels or rank function is used.
A rising system can reach any upper endpoint by successive steps.
At a fork below that endpoint, the first steps either agree or can be
taken in the opposite order to reach a common second step. Then all
routes to the endpoint have the same list of labels up to permutation.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exchange

variable {V L : Type*} (E : V → V → L → Prop)

/-- A possibly empty route, recording the labels in order. -/
def Route (x z : V) : List L → Prop
  | [] => x = z
  | a :: l => ∃ y, E x y a ∧ Route y z l

variable [PartialOrder V]

def Rising : Prop := ∀ ⦃x y a⦄, E x y a → x < y

def Progress : Prop := ∀ ⦃x z⦄, x < z → ∃ y a, E x y a ∧ y ≤ z

/-- A local square must fit below every common upper bound. -/
def Diamond : Prop :=
  ∀ ⦃x y w z a b⦄, E x y a → E x w b → y ≤ z → w ≤ z →
    (y = w ∧ a = b) ∨ ∃ t, t ≤ z ∧ E y t b ∧ E w t a

variable {E} {x y z : V} {l k : List L}

theorem route_le (up : Rising E) (h : Route E x z l) : x ≤ z := by
  induction l generalizing x with
  | nil => exact le_of_eq h
  | cons a l ih =>
    obtain ⟨y, e, p⟩ := h
    exact le_trans (up e).le (ih p)

variable [WellFoundedGT V]

theorem reachable (up : Rising E) (next : Progress E) (h : x ≤ z) :
    ∃ l, Route E x z l := by
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    rcases lt_or_eq_of_le h with lt | rfl
    · obtain ⟨y, a, e, le⟩ := next lt
      obtain ⟨l, p⟩ := ih y (up e) le
      exact ⟨a :: l, y, e, p⟩
    · exact ⟨[], rfl⟩

theorem route_perm (up : Rising E) (next : Progress E) (square : Diamond E)
    (p : Route E x z l) (q : Route E x z k) : l.Perm k := by
  induction x using WellFoundedGT.induction generalizing l k with
  | ind x ih =>
    cases l with
    | nil =>
      cases k with
      | nil => exact List.Perm.nil
      | cons b k =>
        obtain ⟨w, f, g⟩ := q
        exact (not_lt_of_ge (le_of_eq (Eq.symm p))
          (lt_of_lt_of_le (up f) (route_le up g))).elim
    | cons a l =>
      obtain ⟨y, e, r⟩ := p
      cases k with
      | nil =>
        exact (not_lt_of_ge (le_of_eq (Eq.symm q))
          (lt_of_lt_of_le (up e) (route_le up r))).elim
      | cons b k =>
        obtain ⟨w, f, s⟩ := q
        rcases square e f (route_le up r) (route_le up s) with
          ⟨rfl, rfl⟩ | ⟨t, tz, yt, wt⟩
        · exact List.Perm.cons a (ih y (up e) r s)
        · obtain ⟨m, tm⟩ := reachable up next tz
          have lft : l.Perm (b :: m) := ih y (up e) r ⟨t, yt, tm⟩
          have rgt : k.Perm (a :: m) := ih w (up f) s ⟨t, wt, tm⟩
          exact (List.Perm.cons a lft).trans
            ((List.Perm.swap b a m).trans (List.Perm.cons b rgt.symm))

#print axioms reachable
#print axioms route_perm

end GaloisForLFunctions.HTGeometry.UniformObservations.Exchange
