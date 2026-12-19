import GaloisForLFunctions.HTGeometry.Distinctions.InclusionModes

/-!
# Exact projection multiplicities and orthogonality

Intertwining preserves the trace of every carried projection.
The residual trace is the increase in the number of states. It
is strictly positive through the middle level. Distinct energies
and Hermitian symmetry force orthogonality.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

theorem modes_trace (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    (modes X k i).trace = (multiplicity (Fintype.card X) i : ℂ) := by
  induction k generalizing i with
  | zero =>
    rw [show i = 0 by omega,modes,Matrix.trace_one,states,Nat.choose_zero_right,multiplicity]
  | succ k ih =>
    have g (j : ℕ) (h : j ≤ k) :
        (carry j (modes X k j)).trace = (modes X k j).trace :=
      trace_carry (modes_energy (by omega) h) h m
    rcases Nat.eq_or_lt_of_le l with rfl|w
    · have t : ∑ j ∈ range (k+1), (carry j (modes X k j)).trace =
          ∑ j ∈ range (k+1), (modes X k j).trace :=
        sum_congr rfl fun j h => g j (Nat.le_of_lt_succ (mem_range.mp h))
      rw [modes_new,Matrix.trace_sub,Matrix.trace_one,Matrix.trace_sum,t,
        ← Matrix.trace_sum,resolution,Matrix.trace_one,states,states,multiplicity,
        Nat.cast_sub (choose_increasing m).le]
    have q := Nat.le_of_lt_succ w
    rw [modes_old q,g i q,ih (by omega) q]

theorem modes_ne (m : 2*k ≤ Fintype.card X) (l : i ≤ k) : modes X k i ≠ 0 := by
  intro h
  have g := modes_trace m l
  rw [h,Matrix.trace_zero] at g
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mult_pos
    (show 2*i ≤ Fintype.card X by omega))) : (multiplicity (Fintype.card X) i : ℂ) ≠ 0) g.symm

omit [DecidableEq X] in
theorem energy_inj (m : 2*k ≤ Fintype.card X) (h : i ≤ k) (g : j ≤ k) :
    energy X i = energy X j ↔ i = j := by
  refine ⟨fun p => ?_,fun e => congrArg _ e⟩
  rcases lt_trichotomy i j with l|l|l
  · exact (distinct l (by omega) p).elim
  · exact l
  exact (distinct l (by omega) p.symm).elim

theorem modes_left (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    lap X k * modes X k i = energy X i • modes X k i := modes_energy m l

theorem modes_right (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    modes X k i * lap X k = energy X i • modes X k i := by
  have e := congrArg Matrix.conjTranspose (modes_left m l)
  rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,modes_star,energy_star,lap_star] at e

omit [Fintype X] [DecidableEq X] in
theorem scalar_eq {a b : ℂ} {P : Kernel X k} (e : a • P = b • P) (p : P ≠ 0) :
    a = b := by
  by_contra n
  apply p
  apply Matrix.ext
  intro s t
  have h := congrArg (fun M : Kernel X k => M s t) e
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact by_contra fun g => n (mul_right_cancel₀ g h)

theorem orthogonal (m : 2*k ≤ Fintype.card X) (l : i ≤ k) (h : j ≤ k) (n : i ≠ j) :
    modes X k i * modes X k j = 0 := by
  have e := Matrix.mul_assoc (modes X k i) (lap X k) (modes X k j)
  rw [modes_right m l,modes_left m h,Matrix.smul_mul,Matrix.mul_smul] at e
  exact by_contra fun p => n ((energy_inj m l h).mp (scalar_eq e p))

theorem idempotent (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    modes X k i * modes X k i = modes X k i := by
  have e := congrArg (fun P : Kernel X k => P * modes X k i) (resolution X k)
  rw [Matrix.sum_mul,Matrix.one_mul,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le l))
    (fun _ h n => orthogonal m (Nat.le_of_lt_succ (mem_range.mp h)) l n)] at e
  exact e

theorem project (m : 2*k ≤ Fintype.card X) (l : i ≤ k) (h : j ≤ k) :
    modes X k i * modes X k j = if i = j then modes X k i else 0 := by
  split
  · next e => rw [← e,idempotent m l]
  next n => exact orthogonal m l h n

theorem decompose (m : 2*k ≤ Fintype.card X) :
    lap X k = ∑ i ∈ range (k+1), energy X i • modes X k i := by
  calc
    _ = lap X k * ∑ i ∈ range (k+1), modes X k i := by rw [resolution,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      exact sum_congr rfl fun _ h => modes_left m (Nat.le_of_lt_succ (mem_range.mp h))

#print axioms modes_trace
#print axioms modes_ne
#print axioms energy_inj
#print axioms orthogonal
#print axioms idempotent
#print axioms project
#print axioms decompose

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
