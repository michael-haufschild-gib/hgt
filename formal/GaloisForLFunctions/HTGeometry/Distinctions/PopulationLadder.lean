import GaloisForLFunctions.HTGeometry.Distinctions.IncidenceFactors
import Mathlib.Tactic.Ring

/-!
# One spectrum across the population levels

The two incidence Gram matrices at consecutive levels are scalar
translates of the Laplacians, with the same scalar on both sides.
Hence inclusion preserves the old frequencies. The new scalar
is exactly the frequency available on the new orthogonal part.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

def freq (n i : ℕ) := i * (n + 1 - i)

def energy (X : Type*) [Fintype X] (i : ℕ) : ℂ := freq (Fintype.card X) i

def multiplicity (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => n.choose (i + 1) - n.choose i

theorem increment {n i j : ℕ} (l : i ≤ j) (m : i + j ≤ n + 1) :
    freq n j = freq n i + (j - i) * (n + 1 - j - i) := by
  unfold freq
  let c := n + 1 - j - i
  have p : n + 1 - j = c + i := by unfold c; omega
  have q : n + 1 - i = c + j := by unfold c; omega
  rw [p,q,show j = (j - i) + i from (Nat.sub_add_cancel l).symm]
  simp only [Nat.add_sub_cancel_right]
  ring

theorem increasing {n i j : ℕ} (h : i < j) (m : 2*j ≤ n) : freq n i < freq n j := by
  rw [increment h.le (by omega)]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))

theorem choose_increasing {n i : ℕ} (m : 2*(i+1) ≤ n) : n.choose i < n.choose (i+1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := i + 1)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

theorem mult_pos {n i : ℕ} (m : 2*i ≤ n) : 0 < multiplicity n i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i => exact Nat.sub_pos_of_lt (choose_increasing m)

theorem old_shift (n k : ℕ) :
    freq n (k+1) = valency n k + (n - k) := by
  rw [freq,valency,show n+1-(k+1) = n-k by omega,Nat.add_mul,one_mul]

theorem new_shift {n k : ℕ} (m : k+1 ≤ n) :
    freq n (k+1) = valency n (k+1) + (k+1) := by
  rw [freq,valency,show n+1-(k+1) = n-(k+1)+1 by omega,Nat.mul_add,mul_one]

variable {X : Type*} [Fintype X] {k i j : ℕ}

theorem energy_star (X : Type*) [Fintype X] (i : ℕ) :
    star (energy X i) = energy X i := star_natCast _

theorem distinct (a : i < j) (m : 2*j ≤ Fintype.card X) : energy X i ≠ energy X j :=
  fun h => (increasing a m).ne (Nat.cast_injective (R := ℂ) h)

variable [DecidableEq X]

theorem old_lap : lap X k =
    energy X (k+1) • (1 : Kernel X k) - (raise X k)ᴴ * raise X k := by
  rw [lap,upper_gram,energy,old_shift,Nat.cast_add,add_smul,← sub_sub,
    add_sub_cancel_right]

theorem new_lap (m : k+1 ≤ Fintype.card X) : lap X (k+1) =
    energy X (k+1) • (1 : Kernel X (k+1)) - raise X k * (raise X k)ᴴ := by
  rw [lap,lower_gram,energy,new_shift m,Nat.cast_add,add_smul,← sub_sub,
    add_sub_cancel_right]

theorem intertwine (m : k+1 ≤ Fintype.card X) :
    lap X (k+1) * raise X k = raise X k * lap X k := by
  rw [new_lap m,old_lap,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]

theorem lap_zero (X : Type*) [Fintype X] [DecidableEq X] : lap X 0 = 0 := by
  apply Matrix.ext
  intro s t
  have h := gap_le s t
  rw [lap,valency,Nat.zero_mul,Nat.cast_zero,zero_smul,Matrix.sub_apply,step_at,
    if_neg (by omega),sub_zero]

#print axioms increment
#print axioms increasing
#print axioms mult_pos
#print axioms distinct
#print axioms old_lap
#print axioms new_lap
#print axioms intertwine
#print axioms lap_zero

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
