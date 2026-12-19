import GaloisForLFunctions.HTGeometry.UniformObservations.Experiments

/-!
# How many questions must be read together?

If all proper joint counts agree, each unit of discrepancy in the full
count costs at least one column for each binary pattern across the two
tables. Thus on fewer than 2^k points, counts through arity k recover the
whole experiment up to a single relabelling.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility

variable {I X Y : Type*} {A : I → X → Prop} {B : I → Y → Prop}

def gap (a b : ℕ) := (a-b) + (b-a)

/-- Splitting on a question preserves the discrepancy on the positive half
and reverses it on the negative half. -/
theorem discrepancy (s : Finset I) (p : Finset X) (q : Finset Y)
    (proper : ∀ t, t ⊂ s → jointCount A p t = jointCount B q t) :
    2 ^ s.card * gap (jointCount A p s) (jointCount B q s) ≤ p.card + q.card := by
  induction s using Finset.induction_on generalizing p q with
  | empty =>
    rw [card_empty, pow_zero, one_mul, joint_empty, joint_empty, gap]
    omega
  | @insert i s hi ih =>
    have sub (t : Finset I) (ht : t ⊂ s) : insert i t ⊂ insert i s :=
      ⟨insert_subset_insert _ ht.1, fun e => ht.2 ((insert_subset_insert_iff hi).mp e)⟩
    have yes := ih (p.filter (A i)) (q.filter (B i)) (fun t ht => by
      rw [joint_yes, joint_yes, proper _ (sub t ht)])
    rw [joint_yes, joint_yes] at yes
    have no := ih (p.filter fun x => ¬ A i x) (q.filter fun y => ¬ B i y) (fun t ht => by
      have ht' : t ⊂ insert i s :=
        ⟨Subset.trans ht.1 (subset_insert _ _), fun e => ht.2 (Subset.trans (subset_insert _ _) e)⟩
      apply Nat.add_left_cancel (n := jointCount A p (insert i t))
      rw [joint_split, proper _ (sub t ht), joint_split, proper t ht'])
    have same : gap (jointCount A (p.filter fun x => ¬ A i x) s)
        (jointCount B (q.filter fun y => ¬ B i y) s) =
        gap (jointCount A p (insert i s)) (jointCount B q (insert i s)) := by
      have a := joint_split A p i s
      have b := joint_split B q i s
      have c := proper s (ssubset_insert hi)
      unfold gap
      omega
    rw [same] at no
    have a := card_filter_add_card_filter_not (s := p) (A i)
    have b := card_filter_add_card_filter_not (s := q) (B i)
    rw [card_insert_of_notMem hi, pow_succ, mul_comm _ 2, mul_assoc]
    omega

variable [Fintype X] [Fintype Y]

def AgreeThrough (k : ℕ) (A : I → X → Prop) (B : I → Y → Prop) : Prop :=
  ∀ s : Finset I, s.card ≤ k → jointCount A univ s = jointCount B univ s

theorem AgreeThrough.card_eq {k : ℕ} (h : AgreeThrough k A B) :
    Fintype.card X = Fintype.card Y := by
  have e := h ∅ (by rw [card_empty]; exact Nat.zero_le _)
  rwa [joint_empty, joint_empty, card_univ, card_univ] at e

/-- Counts through this order are enough for a single simultaneous relabelling,
regardless of the number of available questions. -/
theorem recover {k : ℕ} (small : Fintype.card X < 2 ^ k) (h : AgreeThrough k A B) :
    Isomorphic A B := by
  apply (isomorphic_iff A B).mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases short : s.card ≤ k
    · exact h s short
    have big : 2 ^ (k+1) ≤ 2 ^ s.card :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt (lt_of_not_ge short))
    have d := discrepancy (A := A) (B := B) s univ univ ih
    rw [card_univ, card_univ, ← h.card_eq] at d
    by_contra ne
    have pos : 0 < gap (jointCount A univ s) (jointCount B univ s) := by unfold gap; omega
    have lim := big.trans ((Nat.le_mul_of_pos_right _ pos).trans d)
    rw [pow_succ] at lim
    omega

theorem recover_iff {k : ℕ} (small : Fintype.card X < 2 ^ k) :
    Isomorphic A B ↔ AgreeThrough k A B :=
  ⟨fun e s _ => (isomorphic_iff _ _).mp e s, recover small⟩

#print axioms discrepancy
#print axioms recover
#print axioms recover_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility
