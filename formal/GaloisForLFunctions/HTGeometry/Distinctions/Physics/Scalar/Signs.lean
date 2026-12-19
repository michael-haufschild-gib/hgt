import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Signed profiles of balanced relations

A sign profile counts every coordinate reflection, with both signs at
each zero coordinate. Its entries depend only on absolute values.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

variable {X : Type*}

def signed (σ : X → Bool) (z : X → ℤ) : X → ℤ :=
  fun i => if σ i then -z i else z i

theorem signed_trivial (z : X → ℤ) : signed (fun _ => false) z = z := rfl

theorem signed_signed (σ : X → Bool) (z : X → ℤ) : signed σ (signed σ z) = z := by
  funext i
  cases h : σ i <;> simp [signed,h]

theorem signed_comm (σ τ : X → Bool) (z : X → ℤ) :
    signed σ (signed τ z) = signed τ (signed σ z) := by
  funext i
  cases h : σ i <;> cases k : τ i <;> simp [signed,h,k]

variable [Fintype X]

/-- An integral population change preserving both size and one real linear observable. -/
def Accept (A : (X → ℤ) →+ ℝ) (z : X → ℤ) : Prop := (∑ i, z i) = 0 ∧ A z = 0

def indicator (A : (X → ℤ) →+ ℝ) (z : X → ℤ) : ℝ := if Accept A z then 1 else 0

def variation (z : X → ℤ) : ℕ := ∑ i, (z i).natAbs

theorem Accept.variation_eq {A : (X → ℤ) →+ ℝ} {z : X → ℤ} (h : Accept A z) :
    variation z = 2 * ∑ i, (z i).toNat := by
  have e (i : X) : ((z i).natAbs : ℤ) = 2 * ((z i).toNat : ℤ) - z i := by omega
  apply Nat.cast_injective (R := ℤ)
  simp only [variation,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,e,sum_sub_distrib,
    ← mul_sum,h.1,sub_zero]

theorem variation_signed (σ : X → Bool) (z : X → ℤ) : variation (signed σ z) = variation z := by
  apply sum_congr rfl
  intro i _
  cases h : σ i <;> simp [signed,h]

variable [DecidableEq X]

/-- Number of sign choices realizing a balanced relation, as a real coefficient. -/
def signCount (A : (X → ℤ) →+ ℝ) (z : X → ℤ) : ℝ :=
  ∑ σ : X → Bool, indicator A (signed σ z)

theorem signCount_signed (A : (X → ℤ) →+ ℝ) (τ : X → Bool) (z : X → ℤ) :
    signCount A (signed τ z) = signCount A z := by
  let f (σ : X → Bool) := fun i => Bool.xor (σ i) (τ i)
  have inv (σ : X → Bool) (_ : σ ∈ univ) : f (f σ) = σ := by
    funext i
    simp [f]
  refine sum_nbij' f f (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) inv inv ?_
  intro σ _
  apply congrArg (indicator A)
  funext i
  cases h : σ i <;> cases k : τ i <;> simp [signed,f,h,k]

theorem signCount_abs (A : (X → ℤ) →+ ℝ) {z w : X → ℤ}
    (h : ∀ i, (z i).natAbs = (w i).natAbs) : signCount A z = signCount A w := by
  let σ := fun i => decide (z i ≠ w i)
  have e : z = signed σ w := by
    funext i
    by_cases a : z i = w i
    · simp [signed,σ,a]
    simpa only [signed,σ,decide_eq_true a,if_true] using
      (Int.natAbs_eq_natAbs_iff.mp (h i)).resolve_left a
  rw [e,signCount_signed]

theorem signCount_zero (A : (X → ℤ) →+ ℝ) {z : X → ℤ}
    (h : ¬∃ m, variation z = 2 * m) : signCount A z = 0 := by
  apply sum_eq_zero
  intro σ _
  exact if_neg fun q => h ⟨_,(variation_signed σ z).symm.trans q.variation_eq⟩

theorem signCount_pos (A : (X → ℤ) →+ ℝ) (z : X → ℤ) :
    0 < signCount A z ↔ ∃ σ, Accept A (signed σ z) := by
  constructor
  · intro hp
    by_contra h
    refine hp.ne' (sum_eq_zero fun σ _ => if_neg fun a => h ⟨σ,a⟩)
  rintro ⟨σ,h⟩
  refine sum_pos' (fun τ _ => ?_) ⟨σ,mem_univ _,?_⟩
  · unfold indicator
    split
    · exact zero_le_one
    exact le_rfl
  rw [indicator,if_pos h]
  exact zero_lt_one

#print axioms signCount_abs
#print axioms signCount_zero
#print axioms signCount_pos

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
