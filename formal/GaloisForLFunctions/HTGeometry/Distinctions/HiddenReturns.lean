import GaloisForLFunctions.HTGeometry.Distinctions.BalancedReturns
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exact times of return and hidden motion

Use the phase exp(it), with unit edge strength. A marked
return in a positive balanced population occurs exactly at
integer multiples of π. At populations two and three, the
unnamed return occurs earlier and induces a nontrivial unitary
of order three or five on the marked states.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def turn (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

def evolution (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (t : ℝ) :=
  phase X k (turn t)

theorem turn_mul (s t : ℝ) : turn (s+t) = turn s * turn t := by
  rw [turn,Complex.ofReal_add,add_mul,Complex.exp_add,turn,turn]

theorem turn_unit (t : ℝ) : star (turn t) * turn t = 1 := by
  rw [turn,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,mul_neg,neg_add_cancel,Complex.exp_zero]

theorem turn_zero : turn 0 = 1 := by
  rw [turn,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

theorem time_group (m : 2*k ≤ Fintype.card X) (s t : ℝ) :
    evolution X k (s+t) = evolution X k s * evolution X k t := by
  rw [evolution,turn_mul,phase_mul m,evolution,evolution]

theorem time_unitary (m : 2*k ≤ Fintype.card X) (t : ℝ) :
    (evolution X k t)ᴴ * evolution X k t = 1 ∧ evolution X k t * (evolution X k t)ᴴ = 1 :=
  phase_unitary m (turn_unit _)

theorem turn_period (t : ℝ) (d : ℕ) :
    turn t ^ d = 1 ↔ ∃ r : ℤ, (d : ℝ) * t = r * (2 * Real.pi) := by
  rw [turn,← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  apply exists_congr
  intro r
  have h : (d : ℝ) * t = (r : ℝ) * (2 * Real.pi) ↔
      (((d : ℝ) * t : ℝ) : ℂ) = (((r : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
    Complex.ofReal_injective.eq_iff.symm
  rw [h,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_ofNat,← mul_assoc,← mul_assoc]
  exact ⟨fun a => mul_right_cancel₀ Complex.I_ne_zero a,fun a => by rw [a]⟩

theorem half_turn (t : ℝ) (d : ℕ) :
    turn t ^ (2*d) = 1 ↔ ∃ r : ℤ, (d : ℝ) * t = r * Real.pi := by
  rw [turn_period]
  apply exists_congr
  intro r
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_left_comm (r : ℝ)]
  exact ⟨mul_left_cancel₀ two_ne_zero,fun h => by rw [h]⟩

theorem fractional_order {d : ℕ} (p : 0 < d) (r : ℕ) :
    (turn (Real.pi / d)^2)^r = 1 ↔ d ∣ r := by
  have q : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  rw [← pow_mul,half_turn,← Int.natCast_dvd_natCast]
  change _ ↔ ∃ u : ℤ, (r : ℤ) = (d : ℤ) * u
  apply exists_congr
  intro u
  rw [← mul_div_assoc,div_eq_iff q,mul_comm ((u : ℝ) * Real.pi),← mul_assoc]
  have g : (r : ℤ) = (d : ℤ) * u ↔ (((r : ℤ) : ℝ)) = (((d : ℤ) * u : ℤ) : ℝ) :=
    (Int.cast_injective (α := ℝ)).eq_iff.symm
  rw [g,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact ⟨mul_right_cancel₀ Real.pi_ne_zero,fun h => by rw [h]⟩

variable (b : 2*k = Fintype.card X)
include b

theorem full_times (p : 0 < k) (t : ℝ) :
    evolution X k t = 1 ↔ ∃ r : ℤ, t = r * Real.pi := by
  rw [evolution,marked_balanced b p]
  simpa only [mul_one,Nat.cast_one,one_mul] using half_turn t 1

theorem short_times (p : 2 ≤ k) (q : k ≤ 3) (t : ℝ) :
    SameOnQuestions (evolution X k t) 1 ↔
      ∃ r : ℤ, ((Fintype.card X - 1 : ℕ) : ℝ) * t = r * Real.pi :=
  (small_balanced b p q).trans (half_turn _ _)

theorem hidden_order (p : 2 ≤ k) (q : k ≤ 3) :
    let t := Real.pi / ((Fintype.card X - 1 : ℕ) : ℝ)
    SameOnQuestions (evolution X k t) 1 ∧ evolution X k t ≠ 1 ∧
      evolution X k t ≠ shell X k ℂ k ∧
      ∀ r : ℕ, evolution X k t ^ r = 1 ↔ Fintype.card X - 1 ∣ r := by
  let d := Fintype.card X - 1
  have a : 0 < d := by unfold d; omega
  have e (r : ℕ) : evolution X k (Real.pi / d) ^ r = 1 ↔ d ∣ r :=
    (iterates b (by omega) _ _).trans (fractional_order a r)
  refine ⟨?_,?_,no_label_swap b p _,e⟩
  · apply (small_balanced b p q).mpr
    rw [pow_mul]
    exact (fractional_order a d).mpr dvd_rfl
  intro h
  have g := (e 1).mp (by rw [pow_one]; exact h)
  have m := Nat.le_of_dvd (show 0 < 1 from Nat.zero_lt_one) g
  unfold d at m
  omega

#print axioms time_group
#print axioms time_unitary
#print axioms turn_period
#print axioms fractional_order
#print axioms full_times
#print axioms short_times
#print axioms hidden_order

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
