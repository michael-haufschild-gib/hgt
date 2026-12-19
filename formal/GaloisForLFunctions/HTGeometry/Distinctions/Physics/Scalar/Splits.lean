import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Signs
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coefficients indexed by total multiplicity

Independent exchanges of the two multiplicities at selected labels
preserve their sum and their joint factorial denominator. Balanced
relations select exactly the contributing splits.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

abbrev Pair (X : Type*) := (X → ℕ) × (X → ℕ)

variable {X : Type*}

def delta (u : Pair X) : X → ℤ := fun i => (u.1 i : ℤ) - (u.2 i : ℤ)

private def exchange (σ : X → Bool) (u : Pair X) : Pair X :=
  (fun i => if σ i then u.2 i else u.1 i, fun i => if σ i then u.1 i else u.2 i)

private theorem exchange_twice (σ : X → Bool) (u : Pair X) :
    exchange σ (exchange σ u) = u := by
  apply Prod.ext <;> funext i <;> cases h : σ i <;> simp [exchange,h]

private theorem delta_exchange (σ : X → Bool) (u : Pair X) :
    delta (exchange σ u) = signed σ (delta u) := by
  funext i
  cases h : σ i <;> simp [exchange,delta,signed,h]

variable [Fintype X]

def denominator (u : Pair X) : ℝ :=
  ∏ i, ((u.1 i).factorial : ℝ) * ((u.2 i).factorial : ℝ)

def factor (m : ℕ) (u : Pair X) : ℝ := (m.factorial : ℝ) ^ 2 / denominator u

private theorem denominator_pos (u : Pair X) : 0 < denominator u :=
  prod_pos fun _ _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem factor_pos (m : ℕ) (u : Pair X) : 0 < factor m u :=
  div_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _) (denominator_pos _)

private theorem factorial_formula (p : X → ℕ) :
    (∏ i, ((p i).factorial : ℝ)) * Nat.multinomial univ p =
      ((∑ i, p i).factorial : ℝ) := by
  rw [← Nat.multinomial_spec,Nat.cast_mul,Nat.cast_prod]

theorem factor_multinomial {m : ℕ} {u : Pair X}
    (p : ∑ i, u.1 i = m) (q : ∑ i, u.2 i = m) :
    factor m u = (Nat.multinomial univ u.1 : ℝ) * (Nat.multinomial univ u.2 : ℝ) := by
  have a := factorial_formula u.1
  have b := factorial_formula u.2
  rw [p] at a
  rw [q] at b
  rw [factor,div_eq_iff (denominator_pos u).ne',denominator,prod_mul_distrib,pow_two]
  conv_lhs =>
    lhs
    rw [← a]
  conv_lhs =>
    rhs
    rw [← b]
  ac_rfl

private theorem factor_exchange (m : ℕ) (σ : X → Bool) (u : Pair X) :
    factor m (exchange σ u) = factor m u := by
  have e : denominator (exchange σ u) = denominator u := by
    apply prod_congr rfl
    intro i _
    cases h : σ i <;> simp [exchange,h,mul_comm]
  rw [factor,factor,e]

variable [DecidableEq X]

/-- All ordered decompositions of a prescribed histogram. -/
def splits (a : X → ℕ) : Finset (Pair X) :=
  let box := Fintype.piFinset fun i => Iic (a i)
  (box ×ˢ box).filter fun u => u.1 + u.2 = a

theorem mem_splits {a : X → ℕ} {u : Pair X} : u ∈ splits a ↔ u.1 + u.2 = a := by
  simp only [splits,mem_filter,mem_product,Fintype.mem_piFinset,mem_Iic]
  refine ⟨And.right,fun h => ⟨⟨?_,?_⟩,h⟩⟩
  · intro i
    rw [← h,Pi.add_apply]
    exact Nat.le_add_right _ _
  intro i
  rw [← h,Pi.add_apply]
  exact Nat.le_add_left _ _

theorem delta_le {a : X → ℕ} {u : Pair X} (h : u ∈ splits a) (i : X) :
    (delta u i).natAbs ≤ a i := by
  rw [← mem_splits.mp h,Pi.add_apply,delta]
  omega

theorem variation_le {a : X → ℕ} {u : Pair X} (h : u ∈ splits a) :
    variation (delta u) ≤ ∑ i, a i :=
  sum_le_sum fun i _ => delta_le h i

private theorem exchange_mem (σ : X → Bool) (a : X → ℕ) (u : Pair X)
    (h : u ∈ splits a) : exchange σ u ∈ splits a := by
  rw [mem_splits,← mem_splits.mp h]
  funext i
  cases t : σ i <;> simp [exchange,t,add_comm]

/-- Unaveraged coefficient, effective when the total degree is twice the order. -/
def sheet (A : (X → ℤ) →+ ℝ) (m : ℕ) (a : X → ℕ) : ℝ :=
  ∑ u ∈ splits a, factor m u * indicator A (delta u)

private theorem exchange_sum (A : (X → ℤ) →+ ℝ) (m : ℕ) (a : X → ℕ)
    (σ : X → Bool) :
    (∑ u ∈ splits a, factor m u * indicator A (signed σ (delta u))) = sheet A m a := by
  refine sum_nbij' (exchange σ) (exchange σ) (exchange_mem σ a) (exchange_mem σ a)
    (fun u _ => exchange_twice _ _) (fun u _ => exchange_twice _ _) ?_
  intro u _
  rw [factor_exchange,delta_exchange]

/-- Averaging replaces each relation test by its complete sign profile. -/
theorem averaged (A : (X → ℤ) →+ ℝ) (m : ℕ) (a : X → ℕ) :
    (∑ u ∈ splits a, factor m u * signCount A (delta u)) =
      Fintype.card (X → Bool) * sheet A m a := by
  simp only [signCount,mul_sum]
  rw [sum_comm]
  simp only [exchange_sum,sum_const,card_univ,nsmul_eq_mul]

#print axioms factor_multinomial
#print axioms variation_le
#print axioms averaged

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
