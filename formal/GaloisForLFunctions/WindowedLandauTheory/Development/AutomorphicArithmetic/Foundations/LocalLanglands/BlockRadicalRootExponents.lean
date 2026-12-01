import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The exponent of the product over ordered roots is a block sum.
The coefficient of each diagonal entry is the number of positions
to its right minus the number to its left. -/

namespace GlobalTheory.GLp

variable {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)

local notation "γ" => parabolicLabel d e

private theorem sum_blockCoordinates (f : Fin n → ℤ) :
    (∑ i, f i) = ∑ j, ∑ k : Fin (d j), f (e ⟨j, k⟩) := by
  calc
    _ = ∑ x : Σ j : Fin m, Fin (d j), f (e x) :=
      (Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sigma (fun x => f (e x))

private theorem sum_const_over_blocks (P : Fin m → Prop) [DecidablePred P] (z : ℤ) :
    (∑ i : Fin n, if P (e.symm i).1 then z else 0) =
      (∑ j ∈ Finset.univ.filter P, (d j : ℤ)) * z := by
  rw [sum_blockCoordinates e, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  by_cases hj : P j
  · simp [hj, Finset.sum_const]
  · simp [hj]

/-- On any set of ordered block pairs, each diagonal exponent is
weighted by the difference between outgoing and incoming block sizes. -/
theorem sum_blockRelation_root_exponents (B : Fin m → Fin m → Prop) [DecidableRel B]
    (a : Fin n → ℤ) :
    (∑ p : {p : Fin n × Fin n // B (e.symm p.1).1 (e.symm p.2).1},
      (a p.val.1 - a p.val.2)) =
      ∑ j : Fin m,
        ((∑ k ∈ Finset.univ.filter (B j), (d k : ℤ)) -
          (∑ k ∈ Finset.univ.filter (fun k => B k j), (d k : ℤ))) *
          ∑ k : Fin (d j), a (e ⟨j, k⟩) := by
  let b (i : Fin n) := (e.symm i).1
  let P (p : Fin n × Fin n) : Prop := B (b p.1) (b p.2)
  let A₁ (i j : Fin n) := if B (b i) (b j) then a i else 0
  let A₂ (i j : Fin n) := if B (b i) (b j) then a j else 0
  have h (i j : Fin n) : (if P (i, j) then a i - a j else 0) = A₁ i j - A₂ i j := by
    by_cases hij : B (b i) (b j) <;> simp [P, A₁, A₂, hij]
  have h₁ (i : Fin n) :
      (∑ j, A₁ i j) = (∑ j ∈ Finset.univ.filter (B (b i)), (d j : ℤ)) * a i :=
    sum_const_over_blocks e (B (b i)) (a i)
  have h₂ (i : Fin n) :
      (∑ j, A₂ j i) = (∑ j ∈ Finset.univ.filter (fun j => B j (b i)), (d j : ℤ)) * a i :=
    sum_const_over_blocks e (fun j => B j (b i)) (a i)
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (if P (i, j) then a i - a j else 0) := by
      rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp [P, b]) (fun p => a p.1 - a p.2),
        Finset.sum_filter, Fintype.sum_prod_type]
    _ = (∑ i, ∑ j, A₁ i j) - (∑ i, ∑ j, A₂ j i) := by
      simp only [h, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := A₂)]
    _ = ∑ i,
        ((∑ j ∈ Finset.univ.filter (B (b i)), (d j : ℤ)) -
          (∑ j ∈ Finset.univ.filter (fun j => B j (b i)), (d j : ℤ))) * a i := by
      simp only [h₁, h₂, ← Finset.sum_sub_distrib, ← sub_mul]
    _ = _ := by
      rw [sum_blockCoordinates e]
      simp only [b, Equiv.symm_apply_apply, Finset.mul_sum]

theorem sum_blockRadical_root_exponents (a : Fin n → ℤ) :
    (∑ p : {p : Fin n × Fin n // γ p.1 < γ p.2}, (a p.val.1 - a p.val.2)) =
      ∑ j : Fin m,
        ((∑ k ∈ Finset.univ.filter (j < ·), (d k : ℤ)) -
          (∑ k ∈ Finset.univ.filter (· < j), (d k : ℤ))) *
          ∑ k : Fin (d j), a (e ⟨j, k⟩) :=
    sum_blockRelation_root_exponents e (· < ·) a

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.sum_blockRadical_root_exponents
