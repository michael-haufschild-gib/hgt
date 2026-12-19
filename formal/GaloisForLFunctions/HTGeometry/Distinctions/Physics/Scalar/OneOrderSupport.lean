import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.OrderOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Nonzero relations visible at just one scalar order

Identical histograms contribute universally. Once a coefficient has
any other contribution, the competing spectrum must supply a nonzero
relation too. Padding at one label leaves all other counts bounded.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
  {A B : (X → ℤ) →+ ℝ}

/-- Strict excess over the diagonal is observed without knowing
any lower order coefficients. -/
private theorem other_split (e : polynomial A m = polynomial B m)
    {u : Pair X} (d : ∑ i, (u.1+u.2) i = 2*m) (a : Accept A (delta u))
    (nz : delta u ≠ 0) :
    ∃ v ∈ splits (u.1+u.2), Accept B (delta v) ∧ delta v ≠ 0 := by
  let f := u.1 + u.2
  have t := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm f)) e
  rw [coefficient,coefficient,if_pos d,if_pos d] at t
  by_contra no
  have z (v) (b : v ∈ splits f) (p : Accept B (delta v)) : delta v = 0 :=
    by_contra fun h => no ⟨v,b,p,h⟩
  have uin : u ∈ splits f := mem_splits.mpr rfl
  have lt : sheet B m f < sheet A m f := by
    refine sum_lt_sum (fun v b => ?_) ⟨u,uin,?_⟩
    · by_cases p : Accept B (delta v)
      · rw [z v b p]
        simp [indicator,Accept]
      rw [indicator,if_neg p,mul_zero]
      unfold indicator
      split
      · exact mul_nonneg (factor_pos _ _).le zero_le_one
      exact le_of_eq (mul_zero _).symm
    have r : ¬Accept B (delta u) := fun h => nz (z _ uin h)
    rw [indicator,indicator,if_neg r,if_pos a,mul_zero,mul_one]
    exact factor_pos _ _
  exact lt.ne t.symm

/-- A nonzero balanced relation on one side forces a relation on the
other with no larger count at every label except the padding label. -/
theorem padded (e : polynomial A m = polynomial B m) {z : X → ℤ}
    (a : Accept A z) (nz : z ≠ 0) (l : variation z ≤ 2*m) (j : X) :
    ∃ w, Accept B w ∧ w ≠ 0 ∧ variation w ≤ 2*m ∧
      ∀ i, i ≠ j → (w i).natAbs ≤ (z i).natAbs := by
  let r := m - ∑ i, (z i).toNat
  let p (i : X) := if i = j then r else 0
  let u : Pair X := (fun i => (z i).toNat + p i,fun i => (-z i).toNat + p i)
  have du : delta u = z := by
    funext i
    simp only [delta,u]
    omega
  have val (i) : (u.1+u.2) i = (z i).natAbs + (if i = j then 2*r else 0) := by
    simp only [Pi.add_apply,u,p]
    split <;> omega
  have t : ∑ i, (u.1+u.2) i = 2*m := by
    simp only [val,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    change variation z + 2*r = 2*m
    have := a.variation_eq
    unfold r
    omega
  obtain ⟨v,h,g,b⟩ := other_split e t (du.symm ▸ a) (du.symm ▸ nz)
  refine ⟨delta v,g,b,(variation_le h).trans_eq t,fun i k => ?_⟩
  exact (delta_le h i).trans_eq (by rw [val,if_neg k,add_zero])

/-- The additive form of a real labelled energy table. -/
def levels (E : X → ℝ) : (X → ℤ) →+ ℝ where
  toFun z := ∑ i, (z i : ℝ)*E i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

omit [DecidableEq X] in
theorem level_sum (E : X → ℝ) (z : X → ℤ) :
    levels E z = ∑ i, (z i : ℝ)*E i := rfl

private theorem two_points {E : X → ℝ} {x y : X} (n : x ≠ y)
    {z : X → ℤ} (r : Accept (levels E) z) (a : z ≠ 0)
    (s : ∀ i, i ≠ x → i ≠ y → z i = 0) : E x = E y := by
  have g := r.1
  have f := r.2
  have j (i : X) (k : i ∉ ({x,y} : Finset X)) : z i = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at k
    exact s _ k.1 k.2
  rw [← sum_subset (subset_univ {x,y}) (fun i _ k => j i k),sum_pair n] at g
  rw [level_sum,← sum_subset (subset_univ {x,y}) (fun i _ k => by rw [j i k]; simp),
    sum_pair n] at f
  have nz : z x ≠ 0 := by
    intro h
    apply a
    funext i
    by_cases p : i = x
    · rw [p,Pi.zero_apply,h]
    by_cases q : i = y
    · rw [q,Pi.zero_apply]; omega
    exact s _ p q
  rw [show z y = -z x by omega,Int.cast_neg,neg_mul,← sub_eq_add_neg,← mul_sub] at f
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (Int.cast_ne_zero.mpr nz))

/-- Equality of just the m-th moment polynomial, for m positive,
recovers all equal-energy pairs. -/
theorem pairs_at {E F : X → ℝ} (e : polynomial (levels E) m = polynomial (levels F) m)
    (p : 0 < m) (x y : X) (h : E x = E y) : F x = F y := by
  by_cases d : x = y
  · rw [d]
  have a : Accept (levels E) (transfer x y) := by
    refine ⟨transfer_balanced _ _,?_⟩
    simp [level_sum,transfer,sub_mul,sum_sub_distrib,ite_mul,h]
  have nz : transfer x y ≠ 0 := by
    intro u
    have t := congrFun u x
    simp [transfer,d] at t
  obtain ⟨w,g,n,_,k⟩ := padded e a nz ((transfer_bound x y).trans (by omega)) x
  exact two_points d g n fun i u v =>
    Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa [transfer,u,v] using k i u))

#print axioms padded
#print axioms pairs_at

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
