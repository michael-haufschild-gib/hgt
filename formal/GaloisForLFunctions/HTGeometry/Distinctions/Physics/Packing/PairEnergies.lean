import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Phases

/-!
# Diagonal interactions on occupied pairs

The diagonal energy is the sum of edge weights over occupied pairs.
The empty configuration fixes the global phase, and a period common
to the individual terms is also a period of the entire evolution.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset Real

variable {n : ℕ} {I : Type*} [Fintype I]

def active (x : Fin n → Bool) := univ.filter fun j => x j = true

@[simp] theorem mem_active {x : Fin n → Bool} {j : Fin n} :
    j ∈ active x ↔ x j = true := by simp [active]

/-- Energy from simultaneous occupation of the specified sites. -/
def pairEnergy (A : I → Finset (Fin n)) (c : I → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, if A i ⊆ active x then c i else 0

theorem pair_zero {A : I → Finset (Fin n)} (two : ∀ i, (A i).card = 2) (c : I → ℝ) :
    pairEnergy A c (fun _ => false) = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  intro h
  have e := card_le_card h
  simp [two,active] at e

theorem pair_bound (A : I → Finset (Fin n)) {c : I → ℝ} (pos : ∀ i, 0 ≤ c i)
    (x : Fin n → Bool) : |pairEnergy A c x| ≤ ∑ i, c i := by
  unfold pairEnergy
  have lower : 0 ≤ ∑ i, if A i ⊆ active x then c i else 0 :=
    sum_nonneg fun i _ => by split <;> first | exact pos i | exact le_refl _
  rw [abs_of_nonneg lower]
  exact sum_le_sum fun i _ => by split <;> first | exact le_refl _ | exact pos i

private theorem phase_period {e T : ℝ} (q : ℕ) (h : T*e = q*(2*π)) (t : ℝ) :
    phase e (t+T) = phase e t := by
  have r := phase_chord e t T
  rw [h,cos_nat_mul_two_pi] at r
  have u : ‖phase e t - phase e (t+T)‖ = 0 := by
    nlinarith only [r]
  exact (sub_eq_zero.mp (norm_eq_zero.mp u)).symm

/-- The common period is proved entrywise, without choosing a
spectral basis in degenerate eigenspaces. -/
theorem pair_period (A : I → Finset (Fin n)) {c : I → ℝ} {T : ℝ}
    (h : ∀ i, ∃ q : ℕ, T*c i = q*(2*π)) (x : Fin n → Bool) (t : ℝ) :
    phase (pairEnergy A c x) (t+T) = phase (pairEnergy A c x) t := by
  choose q e using h
  apply phase_period (∑ i, if A i ⊆ active x then q i else 0)
  rw [pairEnergy,mul_sum,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases b : A i ⊆ active x
  · rw [if_pos b,if_pos b,e]
  rw [if_neg b,if_neg b,mul_zero,Nat.cast_zero,zero_mul]

#print axioms pair_zero
#print axioms pair_bound
#print axioms pair_period

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
