import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite incidence totals

Count a relation from either side, allowing pointwise inequalities
to be added before or after the change of coordinates.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {X Y : Type*} [Finite X] [Finite Y]

def sumOn (A : Set X) (f : X → ℕ) := ∑ x ∈ (Set.toFinite A).toFinset, f x

theorem sumOn_const (A : Set X) (d : ℕ) : sumOn A (fun _ => d) = A.ncard * d := by
  rw [sumOn,Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card]
  rfl

theorem sumOn_add (A : Set X) (f g : X → ℕ) :
    sumOn A (fun x => f x + g x) = sumOn A f + sumOn A g := Finset.sum_add_distrib

theorem sumOn_mul (A : Set X) (d : ℕ) (f : X → ℕ) :
    sumOn A (fun x => d * f x) = d * sumOn A f := (Finset.mul_sum _ _ _).symm

theorem sumOn_le {A : Set X} {f g : X → ℕ} (h : ∀ x ∈ A, f x ≤ g x) :
    sumOn A f ≤ sumOn A g :=
  Finset.sum_le_sum fun x t => h x ((Set.Finite.mem_toFinset _).mp t)

theorem sumOn_indicator (A : Set X) (p : X → Prop) :
    sumOn A (fun x => if p x then 1 else 0) = {x ∈ A | p x}.ncard := by
  rw [sumOn,← Finset.card_filter,Set.ncard_eq_toFinset_card]
  congr 1
  exact Finset.ext fun _ => by simp only [Finset.mem_filter,Set.Finite.mem_toFinset,
    Set.mem_setOf]

theorem sumOn_swap (A : Set X) (B : Set Y) (p : X → Y → Prop) :
    sumOn A (fun x => {y ∈ B | p x y}.ncard) =
      sumOn B (fun y => {x ∈ A | p x y}.ncard) := by
  have b (x : X) := (sumOn_indicator B (p x)).symm
  have a (y : Y) := (sumOn_indicator A (fun x => p x y)).symm
  simp only [b,a]
  exact Finset.sum_comm

#print axioms sumOn_const
#print axioms sumOn_add
#print axioms sumOn_mul
#print axioms sumOn_le
#print axioms sumOn_indicator
#print axioms sumOn_swap

end GaloisForLFunctions.HTGeometry.Distinctions.Families
