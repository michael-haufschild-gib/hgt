import GaloisForLFunctions.HTGeometry.Distinctions.VisibleModes

/-!
# Frequencies and path counts after forgetting the answer names

Eigenvectors on unnamed observations are exactly the marked
eigenvectors in visible degrees. At balance the two possible
lifts of an endpoint contribute shortest histories independently.
A tie doubles the count.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

theorem seen_eigenvalues (m : 2*k ≤ Fintype.card X) (z : ℂ) :
    (∃ v : State X k → ℂ, v ≠ 0 ∧ Seen v ∧ lap X k *ᵥ v = z • v) ↔
      ∃ i ≤ k, (2*k ≠ Fintype.card X ∨ Even i) ∧ energy X i = z := by
  constructor
  · rintro ⟨v,n,g,e⟩
    by_contra h
    have zero (i : ℕ) (l : i ≤ k) : modes X k i *ᵥ v = 0 := by
      by_cases w : 2*k ≠ Fintype.card X ∨ Even i
      · have a := congrArg (fun u => modes X k i *ᵥ u) e
        rw [Matrix.mulVec_mulVec,modes_right m l,Matrix.smul_mulVec,Matrix.mulVec_smul] at a
        funext s
        exact by_contra fun u => h ⟨i,l,w,mul_right_cancel₀
          (show (modes X k i *ᵥ v) s ≠ 0 from u) (congrFun a s)⟩
      have b : 2*k = Fintype.card X := by_contra fun q => w (.inl q)
      have p : ¬Even i := fun d => w (.inr d)
      have t := (seen_iff v).mp g
      rw [← t,Matrix.mulVec_mulVec,
        (invariant_iff.mp (invariant_modes X k i)).comm
          (invariant_iff.mp (show Invariant (view X k) from invariant_mix)),view,
        mix_eval m l,keptWeight,if_pos b,evenWeight,if_neg p,zero_smul,Matrix.zero_mulVec]
    apply n
    calc
      _ = (∑ i ∈ range (k+1), modes X k i) *ᵥ v := by rw [resolution,Matrix.one_mulVec]
      _ = 0 := by
        rw [Matrix.sum_mulVec]
        exact sum_eq_zero fun i l => zero _ (Nat.le_of_lt_succ (mem_range.mp l))
  rintro ⟨i,l,w,rfl⟩
  have a : ∃ v, modes X k i *ᵥ v ≠ 0 := by
    by_contra g
    apply modes_ne m l
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.zero_mulVec]
    exact by_contra fun d => g ⟨v,d⟩
  obtain ⟨v,n⟩ := a
  refine ⟨_,n,?_,by rw [Matrix.mulVec_mulVec,modes_left m l,Matrix.smul_mulVec]⟩
  rw [seen_iff,Matrix.mulVec_mulVec,view,mix_eval m l]
  have u : keptWeight (Fintype.card X) k i = 1 := by
    by_cases b : 2*k = Fintype.card X
    · rw [keptWeight,if_pos b,evenWeight,if_pos (w.resolve_left (not_not.mpr b))]
    exact if_neg b
  rw [u,one_smul]

def histories (s t : State X k) (r : ℕ) :=
  ∑ u : State X k, if forget u = forget t then (step X k ℕ ^ r) s u else 0

theorem named_count (n : 2*k ≠ Fintype.card X) (s t : State X k) (r : ℕ) :
    histories s t r = (step X k ℕ ^ r) s t := by
  have e (u : State X k) : forget u = forget t ↔ u = t := (unbalanced n).eq_iff
  simp only [histories,e]
  exact Fintype.sum_ite_eq' _ _

theorem both_count (b : 2*k = Fintype.card X) (p : 0 < k) (s t : State X k) (r : ℕ) :
    histories s t r = (step X k ℕ ^ r) s t + (step X k ℕ ^ r) s (opposite b t) := by
  have n : t ≠ opposite b t := fun e => by
    have z := (farthest b t t).mpr e
    have l := (gap_zero t t).mpr rfl
    omega
  let w := fun u => (step X k ℕ ^ r) s u
  have h (u : State X k) : (if forget u = forget t then w u else 0) =
      (if u = t then w u else 0) + (if u = opposite b t then w u else 0) := by
    by_cases z : u = t
    · subst u; rw [if_pos rfl,if_pos rfl,if_neg n,add_zero]
    simp only [same_balanced b,z,false_or,if_false,zero_add]
  change ∑ u, (if forget u = forget t then w u else 0) = w t + w (opposite b t)
  simp only [h,sum_add_distrib,Fintype.sum_ite_eq']

theorem earlier (b : 2*k = Fintype.card X) (p : 0 < k)
    (s t : State X k) (r : ℕ) (d : r < min (gap s t) (k - gap s t)) :
    histories s t r = 0 := by
  have w : gap s (opposite b t) = k - gap s t := by rw [gap_comm,opposite_gap,gap_comm]
  rw [both_count b p,no_shorter s t (by omega),no_shorter s _ (by omega),add_zero]

theorem folded_count (b : 2*k = Fintype.card X) (p : 0 < k)
    (s t : State X k) (r : ℕ) (d : r = min (gap s t) (k - gap s t)) :
    histories s t r = (if 2 * r = k then 2 else 1) * r.factorial ^ 2 := by
  have w : gap s (opposite b t) = k - gap s t := by rw [gap_comm,opposite_gap,gap_comm]
  have u := gap_le s t
  rw [both_count b p]
  rcases lt_trichotomy (gap s t) (k - gap s t) with a|a|a
  · rw [shortest s t (show gap s t = r by omega),no_shorter s _ (by omega),
      Nat.cast_id,if_neg (by omega),one_mul,add_zero]
  · rw [shortest s t (show gap s t = r by omega),shortest s _ (show gap s (opposite b t) = r
      by omega),Nat.cast_id,if_pos (by omega),two_mul]
  rw [no_shorter s t (by omega),shortest s _ (show gap s (opposite b t) = r by omega),
    Nat.cast_id,if_neg (by omega),one_mul,zero_add]

#print axioms seen_eigenvalues
#print axioms named_count
#print axioms both_count
#print axioms earlier
#print axioms folded_count

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
