import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Summing seam energies from one weak member of every subset -/

open Finset Real
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
variable {I : Type*} [DecidableEq I]

private theorem reciprocal_sqrt_step (n : ℕ) :
    1 / sqrt ((n:ℝ)+1) ≤ 2*(sqrt ((n:ℝ)+1)-sqrt (n:ℝ)) := by
  let a := sqrt ((n:ℝ)+1)
  let b := sqrt (n:ℝ)
  have ha : 0<a := sqrt_pos.mpr (by positivity)
  have hba : b≤a := sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have hprod : (a-b)*(a+b)=1 := by
    dsimp only [a,b]
    nlinarith only [sq_sqrt (Nat.cast_nonneg n),sq_sqrt (show (0:ℝ)≤n+1 by positivity)]
  change 1/a≤2*(a-b)
  apply (div_le_iff₀ ha).mpr
  calc
    1 = (a-b)*(a+b) := hprod.symm
    _ ≤ (a-b)*(a+a) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hba) (sub_nonneg.mpr hba)
    _ = _ := by ring

/-- If every r-element subfamily has an energy at most B/√r,
the whole family has energy at most 2B√q. -/
theorem sum_of_subset_prices (S : Finset I) (v : I→ℝ) {B : ℝ} (hB : 0≤B)
    (h : ∀ T⊆S, T.Nonempty → ∃ i∈T, v i≤B / sqrt (T.card:ℝ)) :
    ∑ i∈S, v i≤2*B*sqrt (S.card:ℝ) := by
  revert h
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S; simp
    obtain ⟨i,hi,hv⟩ := h S (Subset.rfl) hne
    let T := S.erase i
    have hsub : T⊂S := erase_ssubset hi
    have hprev := ih T hsub (fun W hW => h W (hW.trans hsub.le))
    have hn : T.card+1=S.card := card_erase_add_one hi
    have hsum : ∑ j∈S, v j=(∑ j∈T, v j)+v i := (sum_erase_add _ _ hi).symm
    rw [hsum,←hn,Nat.cast_add,Nat.cast_one]
    rw [←hn,Nat.cast_add,Nat.cast_one] at hv
    have hstep := mul_le_mul_of_nonneg_left (reciprocal_sqrt_step T.card) hB
    calc
      _ ≤ 2*B*sqrt (T.card:ℝ)+B/sqrt ((T.card:ℝ)+1) := add_le_add hprev hv
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        linarith only [hstep]

#print axioms sum_of_subset_prices
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
