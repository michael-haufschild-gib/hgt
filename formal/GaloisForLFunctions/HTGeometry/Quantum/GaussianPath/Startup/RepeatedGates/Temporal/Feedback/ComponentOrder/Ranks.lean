import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.RepeatedBudget

/-! # Independent choices of the order at each component merger -/

namespace GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
variable {V : Type*} [DecidableEq V]

def touched (e : V×V) (i : V) : Prop := i=e.1 ∨ i=e.2

instance (e : V×V) (i : V) : Decidable (touched e i) := inferInstanceAs (Decidable (_ ∨ _))

def degree : List (V×V) → V → ℕ
  | [], _ => 0
  | e::w, i => degree w i+if touched e i then 1 else 0

/-- All indices of one old component shift together. The new bit
dominates every earlier rank difference. -/
def rank (b : ℕ → Bool) : List (V×V) → V → ℕ
  | [], _ => 0
  | e::w, v => rank b w v+
      if label w v=label w (if b w.length then e.1 else e.2) then 2^w.length else 0

theorem rank_lt (b : ℕ → Bool) (w : List (V×V)) (v : V) : rank b w v<2^w.length := by
  induction w with
  | nil => simp [rank]
  | cons e w ih =>
    by_cases h : label w v=label w (if b w.length then e.1 else e.2) <;>
      simp only [rank,List.length_cons,Nat.pow_succ,h,if_true,if_false,Nat.add_zero] <;> omega

theorem lift_order (b : ℕ → Bool) (e : V×V) (w : List (V×V)) {x z : V}
    (hc : label w z=label w x) (h : rank b w z<rank b w x) :
    rank b (e::w) z<rank b (e::w) x := by
  simp only [rank,hc,Nat.add_lt_add_iff_right,h]

/-- Distinct old components identified by one call are precisely its
two endpoint components. -/
theorem joined_sides (e : V×V) (w : List (V×V)) {x y : V}
    (hc : label (e::w) x=label (e::w) y) (hh : label w x≠label w y) :
    (label w x=label w e.1 ∧ label w y=label w e.2) ∨
    (label w x=label w e.2 ∧ label w y=label w e.1) := by
  by_cases hx : label w x=label w e.2 <;> by_cases hy : label w y=label w e.2
  · exact (hh (hx.trans hy.symm)).elim
  · exact Or.inr ⟨hx,(by simpa only [label,if_pos hx,if_neg hy] using hc.symm)⟩
  · exact Or.inl ⟨(by simpa only [label,if_neg hx,if_pos hy] using hc),hy⟩
  · exact (hh (by simpa only [label,if_neg hx,if_neg hy] using hc)).elim

/-- One prescribed bit places every wire in the incoming component
strictly below the distinguished old component. -/
theorem choose_side (e : V×V) (w : List (V×V)) (x y : V)
    (hx : label (e::w) x=label (e::w) y) (hxy : label w x≠label w y) :
    ∃ a : Bool, ∀ b : ℕ → Bool, b w.length=a →
      ∀ z, label w z=label w y → rank b (e::w) z<rank b (e::w) x := by
  obtain h|h := joined_sides e w hx hxy
  · refine ⟨true,fun b hb z hz => ?_⟩
    simp only [rank,hb,if_true,if_pos h.1,
      if_neg (show label w z≠label w e.1 from fun he => hxy (h.1.trans (he.symm.trans hz))),Nat.add_zero]
    exact (rank_lt b w z).trans_le (Nat.le_add_left ..)
  · refine ⟨false,fun b hb z hz => ?_⟩
    simp only [rank,hb,Bool.false_eq_true,if_false,if_pos h.1,
      if_neg (show label w z≠label w e.2 from fun he => hxy (h.1.trans (he.symm.trans hz))),Nat.add_zero]
    exact (rank_lt b w z).trans_le (Nat.le_add_left ..)

#print axioms choose_side
end GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
