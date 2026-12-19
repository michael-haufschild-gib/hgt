import GaloisForLFunctions.HTGeometry.Distinctions.PopulationLadder

/-!
# Orthogonal modes by inclusion and subtraction

Transport each old mode by incidence divided by its squared
stretch. The new mode is the residual part of the identity.
Its defining cancellation is annihilation by deletion.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def carry (i : ℕ) (P : Kernel X k) : Kernel X (k+1) :=
  (energy X (k+1) - energy X i)⁻¹ • (raise X k * P * (raise X k)ᴴ)

def modes (X : Type*) [Fintype X] [DecidableEq X] : (k : ℕ) → ℕ → Kernel X k
  | 0 => fun _ => 1
  | k+1 => fun i =>
    if i ≤ k then carry i (modes X k i)
    else 1 - ∑ j ∈ range (k+1), carry j (modes X k j)

theorem modes_old (h : i ≤ k) :
    modes X (k+1) i = carry i (modes X k i) := by
  simp only [modes,if_pos h]

theorem modes_new :
    modes X (k+1) (k+1) = 1 - ∑ j ∈ range (k+1), carry j (modes X k j) := by
  simp only [modes,if_neg (show ¬k+1 ≤ k by omega)]

theorem resolution (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    ∑ i ∈ range (k+1), modes X k i = 1 := by
  cases k with
  | zero => rw [sum_range_one,modes]
  | succ k =>
    rw [sum_range_succ,modes_new]
    have e : ∑ i ∈ range (k+1), modes X (k+1) i =
        ∑ i ∈ range (k+1), carry i (modes X k i) :=
      sum_congr rfl fun i h => modes_old (Nat.le_of_lt_succ (mem_range.mp h))
    rw [e,add_sub_cancel]

theorem carry_star {P : Kernel X k} (h : Pᴴ = P) (i : ℕ) : (carry i P)ᴴ = carry i P := by
  rw [carry,Matrix.conjTranspose_smul,star_inv₀,star_sub,energy_star,energy_star,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h,
    Matrix.mul_assoc]

theorem modes_star (X : Type*) [Fintype X] [DecidableEq X] (k i : ℕ) :
    (modes X k i)ᴴ = modes X k i := by
  induction k generalizing i with
  | zero => rw [modes,Matrix.conjTranspose_one]
  | succ k ih =>
    by_cases l : i ≤ k
    · rw [modes_old l]; exact carry_star (ih i) _
    simp only [modes,if_neg l,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_sum]
    exact congrArg (fun z : Kernel X (k+1) => 1 - z)
      (sum_congr rfl fun j _ => carry_star (ih j) _)

def AtEnergy (P : Kernel X k) (i : ℕ) := lap X k * P = energy X i • P

theorem carry_energy {P : Kernel X k} (e : AtEnergy P i) (m : k+1 ≤ Fintype.card X) :
    AtEnergy (carry i P) i := by
  unfold AtEnergy at *
  rw [carry,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,intertwine m,
    Matrix.mul_assoc _ (lap X k) P,e,Matrix.mul_smul,Matrix.smul_mul,smul_comm]

theorem stretch {P : Kernel X k} (e : AtEnergy P i) :
    (raise X k)ᴴ * raise X k * P = (energy X (k+1) - energy X i) • P := by
  have t : (raise X k)ᴴ * raise X k = energy X (k+1) • (1 : Kernel X k) - lap X k := by
    rw [old_lap,sub_sub_cancel]
  rw [t,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_smul,show lap X k * P = _ from e]

theorem lower_carry {P : Kernel X k} (e : AtEnergy P i) (l : i ≤ k)
    (m : 2*(k+1) ≤ Fintype.card X) :
    (raise X k)ᴴ * carry i P = P * (raise X k)ᴴ := by
  have p := sub_ne_zero.mpr (distinct (Nat.lt_succ_of_le l) m).symm
  rw [carry,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,stretch e,
    Matrix.smul_mul,smul_smul,inv_mul_cancel₀ p,one_smul]

theorem trace_carry {P : Kernel X k} (e : AtEnergy P i) (l : i ≤ k)
    (m : 2*(k+1) ≤ Fintype.card X) : (carry i P).trace = P.trace := by
  have p := sub_ne_zero.mpr (distinct (Nat.lt_succ_of_le l) m).symm
  rw [carry,Matrix.trace_smul,Matrix.trace_mul_cycle,stretch e,
    Matrix.trace_smul,smul_smul,inv_mul_cancel₀ p,one_smul]

theorem cancellation (m : 2*(k+1) ≤ Fintype.card X)
    (h : ∀ i ≤ k, AtEnergy (modes X k i) i) :
    (raise X k)ᴴ * modes X (k+1) (k+1) = 0 := by
  rw [modes_new,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum]
  have w : ∑ i ∈ range (k+1), (raise X k)ᴴ * carry i (modes X k i) =
      ∑ i ∈ range (k+1), modes X k i * (raise X k)ᴴ :=
    sum_congr rfl fun i b => lower_carry (h _ (Nat.le_of_lt_succ (mem_range.mp b)))
      (Nat.le_of_lt_succ (mem_range.mp b)) m
  rw [w,← Matrix.sum_mul,resolution,Matrix.one_mul,sub_self]

theorem modes_energy (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    AtEnergy (modes X k i) i := by
  induction k generalizing i with
  | zero =>
    have e : i = 0 := by omega
    rw [e,AtEnergy,modes,Matrix.mul_one,lap_zero,energy,freq,zero_mul,Nat.cast_zero,zero_smul]
  | succ k ih =>
    have r : ∀ i ≤ k, AtEnergy (modes X k i) i := fun i a => ih (by omega) a
    rcases Nat.eq_or_lt_of_le l with rfl|u
    · rw [AtEnergy,new_lap (by omega),Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
        Matrix.mul_assoc,cancellation m r,Matrix.mul_zero,sub_zero]
    rw [modes_old (Nat.le_of_lt_succ u)]
    exact carry_energy (r _ (Nat.le_of_lt_succ u)) (by omega)

theorem modes_cancel (m : 2*(k+1) ≤ Fintype.card X) :
    (raise X k)ᴴ * modes X (k+1) (k+1) = 0 :=
  cancellation m fun _ h => modes_energy (by omega) h

#print axioms resolution
#print axioms modes_star
#print axioms carry_energy
#print axioms trace_carry
#print axioms modes_energy
#print axioms modes_cancel

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
