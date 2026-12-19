import GaloisForLFunctions.HTGeometry.UniformObservations.Swap

/-!
# Conservation of distance under exchange

On a graph passing the pair test every point is at distance at most
two from every other point. A single additive observable is obtained
from the distance to a reference point whenever the binary response
exists. Its converse will use just the two outer distance layers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} {N : Set (Set E)} {o x y z a b : E} {m : E → E → E}

def distance (N : Set (Set E)) (o x : E) : ℕ :=
  if o = x then 0 else if Touch N o x then 1 else 2

theorem distance_bound (N : Set (Set E)) (o x : E) : distance N o x ≤ 2 := by
  unfold distance
  split <;> [decide; split <;> decide]

theorem distance_zero : distance N o x = 0 ↔ o = x := by
  unfold distance
  split
  · exact iff_of_true rfl (by assumption)
  · split <;> exact iff_of_false (by decide) (by assumption)

theorem distance_one : distance N o x = 1 ↔ o ≠ x ∧ Touch N o x := by
  by_cases e : o = x
  · simp [distance,e]
  rw [distance,if_neg e,and_iff_right e]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

theorem distance_two : distance N o x = 2 ↔ ¬ Touch N o x := by
  constructor
  · intro e t
    unfold distance at e
    rw [if_pos t] at e
    split at e <;> contradiction
  · intro n
    exact (if_neg (fun e => n (.inl e))).trans (if_neg n)

/-- Additivity across a pair and the full set of its two blockers. -/
def Conserved {V : Type*} [AddCommMonoid V] (N : Set (Set E)) (w : E → V) : Prop :=
  ∀ ⦃x y a b⦄, Opposite N x y a b → w x + w y = w a + w b

theorem Activation.Pairs.square (p : Pairs N) (n : ¬ Touch N x y)
    (l : Touch N x a) (r : Touch N a y) (u : Touch N x b) (v : Touch N b y) (e : a ≠ b) :
    Opposite N x y a b := by
  obtain ⟨z,g⟩ := p.second n l r
  have q := p.reciprocal n g
  rcases (q.2 b).mp ⟨u,v⟩ with eq|eq
  · exact (e eq.symm).elim
  · exact eq.symm ▸ q

namespace Binary.Responds

variable (h : Responds N m)
include h

theorem other (n : ¬ Touch N x y) : Opposite N x y (m x y) (m y x) := by
  refine ⟨n,fun a => ?_⟩
  rw [← h.unordered,Answer,or_iff_right (fun q => n q.1),and_iff_right n]

theorem two_choices (p : Opposite N x y a b) :
    (m x y = a ∧ m y x = b) ∨ (m x y = b ∧ m y x = a) := by
  have t := h.other p.1
  have ne : m x y ≠ m y x := fun e => p.1 (.inl (h.distinct e))
  rcases (p.2 _).mp t.left with l|l <;> rcases (p.2 _).mp t.right with r|r
  · exact (ne (l.trans r.symm)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  · exact (ne (l.trans r.symm)).elim

theorem conserved_iff {V : Type*} [AddCommMonoid V] (w : E → V) :
    Conserved N w ↔ ∀ x y, w x + w y = w (m x y) + w (m y x) := by
  constructor
  · intro p x y
    by_cases t : Touch N x y
    · rcases h.1 _ _ t with l|l
      · have r : m y x = y := h.reversed.symm (x := y) (y := x) l
        rw [l,r]
      rw [h.symm l,l,add_comm]
    exact p (h.other t)
  · intro k x y a b p
    rw [k]
    rcases h.two_choices p with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    · rw [l,r,add_comm]

theorem distance_eq (o x : E) : distance N o x =
    (if h.roles.left o x then 0 else 1) + (if h.roles.right o x then 0 else 1) := by
  by_cases e : o = x
  · subst x
    rw [distance_zero.mpr rfl,if_pos (h.roles.left.iseqv.refl _),
      if_pos (h.roles.right.iseqv.refl _)]
  rw [distance,if_neg e,h.roles.cover]
  by_cases l : h.roles.left o x
  · have r : ¬ h.roles.right o x := fun p => e (h.roles.separate l p)
    rw [if_pos (.inl l),if_pos l,if_neg r]
  · rw [if_neg l,or_iff_right l]
    split <;> rfl

theorem conserves_distance (o : E) : Conserved N (distance N o) := by
  rw [h.conserved_iff]
  have eq {r : Setoid E} {x y} (a : r x y) : r o y ↔ r o x :=
    ⟨fun t => r.iseqv.trans t (r.iseqv.symm a),fun t => r.iseqv.trans t a⟩
  intro x y
  simp only [h.distance_eq,eq (h.incident x y).1,eq (h.incident x y).2,
    eq (h.incident y x).1,eq (h.incident y x).2]
  omega

/-- Every conserved scalar splits on the two recovered classes. -/
theorem split_value {V : Type*} [AddCommMonoid V] {w : E → V}
    (c : Conserved N w) (o x : E) : w x + w o = w (m x o) + w (m o x) :=
  (h.conserved_iff _).mp c x o

end Binary.Responds

#print axioms Activation.Pairs.square
#print axioms Binary.Responds.conserved_iff
#print axioms Binary.Responds.distance_eq
#print axioms Binary.Responds.conserves_distance
#print axioms Binary.Responds.split_value

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
