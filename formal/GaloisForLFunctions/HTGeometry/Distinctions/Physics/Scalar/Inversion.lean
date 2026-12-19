import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Polynomial
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.CommonSign

/-!
# Triangular inversion of scalar data

Every overlap between the two histograms lowers the variation of their
difference. Removing these terms leaves a positive multiple of exactly
one sign count. This recovers every count up to the measured order.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset MvPolynomial

variable {X : Type*} [Fintype X] [DecidableEq X] {A B : (X → ℤ) →+ ℝ}

private theorem highest (z : X → ℤ) {u : Pair X} (h : u ∈ splits (fun i => (z i).natAbs))
    (d : variation (delta u) = variation z) (i : X) : (delta u i).natAbs = (z i).natAbs :=
  (sum_eq_sum_iff_of_le (s := univ) (fun j _ => delta_le h j)).mp d i (mem_univ _)

private theorem positive_part (z : X → ℤ) (m : ℕ) :
    0 < ∑ u ∈ splits (fun i => (z i).natAbs),
      if variation (delta u) = variation z then factor m u else 0 := by
  let a := fun i => (z i).natAbs
  have e : variation (delta (a,0)) = variation z := by
    apply sum_congr rfl
    intro i _
    change ((↑(z i).natAbs : ℤ) - (↑(0 : ℕ) : ℤ)).natAbs = _
    omega
  refine sum_pos' (fun u _ => ?_) ⟨(a,0),mem_splits.mpr (add_zero a),?_⟩
  · split
    · exact (factor_pos _ _).le
    exact le_rfl
  rw [if_pos e]
  exact factor_pos _ _

/-- Once smaller counts agree, a single coefficient determines the next count. -/
private theorem recover (z : X → ℤ) {m : ℕ} (d : variation z = 2 * m)
    (h : polynomial A m = polynomial B m)
    (prev : ∀ w, variation w < variation z → signCount A w = signCount B w) :
    signCount A z = signCount B z := by
  let a := fun i => (z i).natAbs
  let g (u : Pair X) := if variation (delta u) = variation z then factor m u else 0
  have c := congrArg (coeff (Finsupp.equivFunOnFinite.symm a)) h
  have da : ∑ i, a i = 2 * m := d
  rw [coefficient,coefficient,if_pos da,if_pos da] at c
  have e : (∑ u ∈ splits a, g u) * (signCount A z - signCount B z) = 0 := by
    calc
      _ = ∑ u ∈ splits a, (factor m u * signCount A (delta u) -
          factor m u * signCount B (delta u)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro u hu
        rw [← mul_sub]
        by_cases b : variation (delta u) = variation z
        · rw [signCount_abs A (highest z hu b),signCount_abs B (highest z hu b)]
          exact congrArg (· * (signCount A z - signCount B z)) (if_pos b)
        have lt : variation (delta u) < variation z := lt_of_le_of_ne (variation_le hu) b
        simp only [g,if_neg b,prev _ lt,sub_self,mul_zero,zero_mul]
      _ = 0 := by rw [sum_sub_distrib,averaged,averaged,c,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (positive_part z m).ne')

private theorem counts_of_polynomials {N : ℕ}
    (h : ∀ m ≤ N, polynomial A m = polynomial B m) :
    ∀ z, variation z ≤ 2 * N → signCount A z = signCount B z := by
  suffices aux : ∀ n, ∀ z, variation z = n → n ≤ 2 * N → signCount A z = signCount B z from
    fun z => aux (variation z) z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z d b
    by_cases even : ∃ m, variation z = 2 * m
    · obtain ⟨m,e⟩ := even
      exact recover z e (h m (by omega)) fun w lt =>
        ih (variation w) (by omega) w rfl (by omega)
    rw [signCount_zero A even,signCount_zero B even]

/-- Through order N, all polynomial information is exactly the sign
counts up through total variation 2N. -/
theorem finite_inverse (N : ℕ) :
    (∀ m ≤ N, polynomial A m = polynomial B m) ↔
      ∀ z, variation z ≤ 2 * N → signCount A z = signCount B z := by
  refine ⟨counts_of_polynomials,fun h m hm => ?_⟩
  apply MvPolynomial.ext
  intro n
  obtain ⟨a,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective n
  rw [coefficient,coefficient]
  split
  next e =>
    have nz : (Fintype.card (X → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply mul_left_cancel₀ nz
    rw [← averaged,← averaged]
    apply sum_congr rfl
    intro u hu
    have d := variation_le hu
    rw [h _ (by omega)]
  rfl

/-- All orders determine and are determined by one coordinate reflection
of the entire balanced relation lattice. -/
theorem infinite_inverse :
    (∀ m, polynomial A m = polynomial B m) ↔
      ∃ σ, ∀ z, Accept A z ↔ Accept B (signed σ z) := by
  rw [← all_counts_iff]
  constructor
  · intro h z
    exact (finite_inverse (variation z)).mp (fun m _ => h m) z (by omega)
  intro h m
  exact (finite_inverse m).mpr (fun z _ => h z) m le_rfl

#print axioms finite_inverse
#print axioms infinite_inverse

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
