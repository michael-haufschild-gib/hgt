import GaloisForLFunctions.HTGeometry.Distinctions.MetricIntervals
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Shortest histories and internal rearrangements

For a change of 2d answers the first nonzero power of the
adjacency matrix occurs at d. Its entry is the square of d!,
the number of internal permutations giving that change.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset

variable {X : Type*} [DecidableEq X] {k i : ℕ}

def shell (X : Type*) [DecidableEq X] (k : ℕ) (R : Type*) [Zero R] [One R] (d : ℕ) :
    Matrix (State X k) (State X k) R :=
  Matrix.of fun s t => if gap s t = d then 1 else 0

abbrev step (X : Type*) [DecidableEq X] (k : ℕ) (R : Type*) [Zero R] [One R] :=
  shell X k R 1

theorem shell_at {R : Type*} [Zero R] [One R] (s t : State X k) (d : ℕ) :
    shell X k R d s t = if gap s t = d then 1 else 0 := rfl

theorem shell_zero (X : Type*) [DecidableEq X] (k : ℕ) (R : Type*) [Zero R] [One R] :
    shell X k R 0 = 1 := by
  apply Matrix.ext
  intro s t
  simp only [shell_at,Matrix.one_apply,gap_zero]

theorem step_at {R : Type*} [Zero R] [One R] (s t : State X k) :
    step X k R s t = if gap s t = 1 then 1 else 0 := rfl

theorem sum_test {V R : Type*} [Fintype V] [AddCommMonoidWithOne R]
    (p : V → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : R) else 0) = (Fintype.card {x // p x} : R) := by
  rw [sum_boole,Fintype.card_subtype]

variable [Fintype X] {R : Type*} [Semiring R]

theorem row_sum (s : State X k) (i : ℕ) :
    ∑ u, shell X k R i s u = ((k.choose i * (Fintype.card X - k).choose i : ℕ) : R) := by
  simp only [shell_at]
  rw [sum_test,sphere_size]

theorem degree (s : State X k) :
    ∑ u, step X k R s u = ((k * (Fintype.card X - k) : ℕ) : R) := by
  rw [step,row_sum,Nat.choose_one_right,Nat.choose_one_right]

theorem shell_leading (s t : State X k) (i j : ℕ) (h : gap s t = i + j) :
    (shell X k R i * shell X k R j) s t = (((gap s t).choose i ^ 2 : ℕ) : R) := by
  rw [Matrix.mul_apply,← interval_size s t i,← sum_test]
  apply sum_congr rfl
  intro u _
  rw [shell_at,shell_at]
  by_cases n : gap s u = i
  · have e : (gap s u = i ∧ gap s u + gap u t = gap s t) ↔ gap u t = j := by omega
    simp only [if_pos n,one_mul,e]
  simp only [zero_mul,n,false_and,if_false]

theorem no_shorter (s t : State X k) (m : i < gap s t) : (step X k R ^ i) s t = 0 := by
  induction i generalizing s with
  | zero =>
    have d : s ≠ t := fun e => (Nat.ne_of_gt m) ((gap_zero _ _).mpr e)
    rw [pow_zero,Matrix.one_apply,if_neg d]
  | succ i ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply sum_eq_zero
    intro u _
    by_cases v : gap s u = 1
    · have l := triangle s u t
      rw [ih u (by omega),mul_zero]
    rw [step_at,if_neg v,zero_mul]

theorem shortest (s t : State X k) (e : gap s t = i) :
    (step X k R ^ i) s t = ((i.factorial ^ 2 : ℕ) : R) := by
  induction i generalizing s with
  | zero =>
    rw [(gap_zero s t).mp e,pow_zero,Matrix.one_apply_eq,Nat.factorial_zero,one_pow,Nat.cast_one]
  | succ i ih =>
    have a : gap s t = 1 + i := by omega
    have b := shell_leading (R := R) s t 1 i a
    rw [Nat.choose_one_right,e] at b
    rw [pow_succ',Nat.factorial_succ,mul_pow,Nat.cast_mul,← b,Matrix.mul_apply,
      Matrix.mul_apply,sum_mul]
    apply sum_congr rfl
    intro u _
    by_cases v : gap s u = 1
    · have l := triangle s u t
      rw [step_at,shell_at,if_pos v,one_mul,one_mul,shell_at]
      by_cases q : gap u t = i
      · rw [if_pos q,one_mul,ih u q]
      rw [if_neg q,zero_mul,no_shorter u t (by omega)]
    rw [step_at,shell_at,if_neg v,zero_mul,zero_mul,zero_mul]

theorem distance (s t : State X k) :
    IsLeast {i : ℕ | (step X k ℕ ^ i) s t ≠ 0} (gap s t) := by
  constructor
  · change _ ≠ _
    rw [shortest s t rfl,Nat.cast_id]
    exact pow_ne_zero _ (Nat.factorial_ne_zero _)
  intro i h
  exact Nat.le_of_not_lt (fun m => h (no_shorter s t m))

theorem history_count (s t : State X k) (n : s ≠ t) :
    (step X k ℕ ^ gap s t) s t =
      Nat.card (Actual (answer s) (changed (answer s) (answer t))) ∧
    (step X k ℕ ^ gap s t) s t =
      Nat.card (Assembly (answer s) (changed (answer s) (answer t))) ^ 2 := by
  obtain ⟨a,b⟩ := multiplicities s t n
  rw [shortest s t rfl,Nat.cast_id,a,b]
  exact ⟨rfl,rfl⟩

#print axioms degree
#print axioms shell_leading
#print axioms no_shorter
#print axioms shortest
#print axioms distance
#print axioms history_count

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
