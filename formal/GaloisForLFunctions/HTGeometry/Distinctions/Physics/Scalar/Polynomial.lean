import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Splits
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Set.Finite.Lattice

/-!
# Moment polynomials in labelled populations

For fixed replica order, an exponent specifies the total histogram. Equal
population sizes follow automatically from total degree and balance.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset MvPolynomial

variable {X : Type*} [Fintype X] [DecidableEq X]

def pairs (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) : Finset (Pair X) :=
  (univ.piAntidiag m) ×ˢ (univ.piAntidiag m)

theorem mem_pairs {m : ℕ} {u : Pair X} :
    u ∈ pairs X m ↔ (∑ i, u.1 i) = m ∧ (∑ i, u.2 i) = m := by
  simp [pairs,mem_piAntidiag]

theorem total {m : ℕ} {u : Pair X} (h : u ∈ pairs X m) :
    (∑ i, (u.1 + u.2) i) = 2 * m := by
  simp only [Pi.add_apply,sum_add_distrib,(mem_pairs.mp h).1,(mem_pairs.mp h).2,two_mul]

/-- Missing equal-size splits have zero indicator at the prescribed total degree. -/
private theorem balanced_split {a : X → ℕ} {u : Pair X} {m : ℕ} (h : u ∈ splits a)
    (d : ∑ i, a i = 2 * m) {A : (X → ℤ) →+ ℝ} (r : Accept A (delta u)) :
    u ∈ pairs X m := by
  rw [← mem_splits.mp h] at d
  simp only [Pi.add_apply,sum_add_distrib] at d
  have b := r.1
  simp only [delta,sum_sub_distrib,← Nat.cast_sum] at b
  rw [mem_pairs]
  omega

def polynomial (A : (X → ℤ) →+ ℝ) (m : ℕ) : MvPolynomial X ℝ :=
  ∑ u ∈ pairs X m, monomial (Finsupp.equivFunOnFinite.symm (u.1 + u.2))
    (factor m u * indicator A (delta u))

theorem coefficient (A : (X → ℤ) →+ ℝ) (m : ℕ) (a : X → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm a) (polynomial A m) =
      if ∑ i, a i = 2 * m then sheet A m a else 0 := by
  simp only [polynomial,coeff_sum,coeff_monomial,Finsupp.equivFunOnFinite.symm.injective.eq_iff]
  rw [← sum_filter]
  split
  next d =>
    refine sum_subset (fun u h => mem_splits.mpr (mem_filter.mp h).2) ?_
    intro u h n
    have f : ¬Accept A (delta u) := fun r =>
      n (mem_filter.mpr ⟨balanced_split h d r,mem_splits.mp h⟩)
    rw [indicator,if_neg f,mul_zero]
  next d =>
    apply sum_eq_zero
    intro u h
    obtain ⟨t,rfl⟩ := mem_filter.mp h
    exact (d (total t)).elim

theorem evaluate (A : (X → ℤ) →+ ℝ) (m : ℕ) (w : X → ℝ) :
    eval w (polynomial A m) =
      ∑ u ∈ pairs X m, factor m u * indicator A (delta u) * ∏ i, w i ^ (u.1 + u.2) i := by
  rw [polynomial,map_sum]
  apply sum_congr rfl
  intro u _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  apply congrArg (factor m u * indicator A (delta u) * ·)
  apply prod_congr rfl
  intro i _
  exact congrArg (fun e : ℕ => w i ^ e)
    (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (u.1 + u.2)) i)

theorem eval_scale (A : (X → ℤ) →+ ℝ) (m : ℕ) (w : X → ℝ) (t : ℝ) :
    eval (fun i => t * w i) (polynomial A m) = t ^ (2 * m) * eval w (polynomial A m) := by
  rw [evaluate,evaluate,mul_sum]
  apply sum_congr rfl
  intro u hu
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,total hu]
  ac_rfl

omit [Fintype X] [DecidableEq X] in
/-- The positive integer grid determines the polynomial. -/
theorem grid_ext {p q : MvPolynomial X ℝ}
    (h : ∀ w : X → ℕ, (∀ i, 0 < w i) → eval (fun i => (w i : ℝ)) p =
      eval (fun i => (w i : ℝ)) q) : p = q := by
  let f (n : ℕ) := ((n + 1 : ℕ) : ℝ)
  have inj : Function.Injective f := fun _ _ e => Nat.add_right_cancel (Nat.cast_injective e)
  apply MvPolynomial.funext_set (fun _ => Set.range f)
    (fun _ => Set.infinite_range_of_injective inj)
  intro w hw
  have a (i : X) := hw i (Set.mem_univ _)
  choose t ht using a
  have eq : w = fun i => ((t i + 1 : ℕ) : ℝ) := funext fun i => (ht i).symm
  rw [eq]
  exact h (fun i => t i + 1) (fun _ => Nat.succ_pos _)

#print axioms coefficient
#print axioms evaluate
#print axioms eval_scale
#print axioms grid_ext

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
