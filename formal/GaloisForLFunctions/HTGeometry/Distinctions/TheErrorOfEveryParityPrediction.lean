import GaloisForLFunctions.HTGeometry.Distinctions.OptimalAndXorSummaries

/-!
# Compression by overlapping masks

The signed histogram on membership patterns gives an exact integer Walsh formula for the Hamming error of every parity prediction. Its absolute mass gives the optimum among all functions of those patterns.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

/-- Binary signs. An error contributes minus one to the score. -/
def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

theorem sign_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  rcases two_values u with rfl|rfl <;> rcases two_values v with rfl|rfl <;> simp [sign,e]

theorem sign_score (u v : ZMod 2) :
    sign u * sign v = 1 - 2 * (if u ≠ v then (1 : ℤ) else 0) := by
  rcases two_values u with rfl|rfl <;> rcases two_values v with rfl|rfl <;> norm_num [sign]

variable [Fintype X]

def errors (f g : X → ZMod 2) := univ.filter fun x => f x ≠ g x
def distance (f g : X → ZMod 2) := (errors f g).card

theorem agreement (f g : X → ZMod 2) :
    ∑ x, sign (f x) * sign (g x) =
      (Fintype.card X : ℤ) - 2 * distance f g := by
  simp_rw [sign_score]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  rfl

/-- Signed counts of the samples with each membership pattern. -/
def histogram (c : X → I) (f : X → ZMod 2) (u : I) :=
  ∑ x with c x = u, sign (f x)

variable [Fintype I]

theorem grouped (c : X → I) (f : X → ZMod 2) (read : I → ZMod 2) :
    ∑ u, histogram c f u * sign (read u) =
      (Fintype.card X : ℤ) - 2 * distance f (read ∘ c) := by
  rw [← agreement,← Finset.sum_fiberwise univ c]
  apply Finset.sum_congr rfl
  intro u _
  rw [histogram,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x t
  rw [Function.comp_apply,(Finset.mem_filter.mp t).2]

/-- The best unrestricted readout within each class takes its majority. -/
def majority (c : X → I) (f : X → ZMod 2) (u : I) : ZMod 2 :=
  if histogram c f u < 0 then 1 else 0

theorem majority_score (c : X → I) (f : X → ZMod 2) :
    ∑ u, |histogram c f u| =
      (Fintype.card X : ℤ) - 2 * distance f (majority c f ∘ c) := by
  rw [← grouped]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : histogram c f u < 0
  · simp [abs_of_neg h,majority,h,sign]
  simp [abs_of_nonneg (le_of_not_gt h),majority,h,sign]

theorem majority_minimum (c : X → I) (f : X → ZMod 2) (read : I → ZMod 2) :
    distance f (majority c f ∘ c) ≤ distance f (read ∘ c) := by
  have k : ∑ u, histogram c f u * sign (read u) ≤ ∑ u, |histogram c f u| := by
    apply Finset.sum_le_sum
    intro u _
    unfold sign
    split
    · rw [mul_one]
      exact le_abs_self _
    rw [mul_neg_one]
    exact neg_le_abs _
  rw [grouped,majority_score] at k
  omega

def parity (a u : I → ZMod 2) := ∑ i, a i * u i

def prediction (D : X → I → ZMod 2) (a : I → ZMod 2) := parity a ∘ D

/-- Unnormalised integer Walsh transform. -/
def walsh (h : (I → ZMod 2) → ℤ) (a : I → ZMod 2) :=
  ∑ u, h u * sign (parity a u)

/-- All Hamming errors from one signed histogram, including every
cancellation between overlapping masks. -/
theorem walsh_distance (D : X → I → ZMod 2) (f : X → ZMod 2) (a : I → ZMod 2) :
    walsh (histogram D f) a = (Fintype.card X : ℤ) - 2 * distance f (prediction D a) :=
  grouped D f (parity a)

theorem best_mask (D : X → I → ZMod 2) (f : X → ZMod 2) (a b : I → ZMod 2) :
    walsh (histogram D f) a ≥ walsh (histogram D f) b ↔
      distance f (prediction D a) ≤ distance f (prediction D b) := by
  rw [walsh_distance,walsh_distance]
  omega

#print axioms sign_add
#print axioms sign_score
#print axioms agreement
#print axioms grouped
#print axioms majority_score
#print axioms majority_minimum
#print axioms walsh_distance
#print axioms best_mask

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
