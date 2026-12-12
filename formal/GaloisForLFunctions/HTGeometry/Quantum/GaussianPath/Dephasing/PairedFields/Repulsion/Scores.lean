import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.EnergySpread
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # A supporting functional of spectral spread

Keep the signs at the reference spectrum when testing any new list.
A transition then pays the rank distance between its endpoints. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def side (x y : ℝ) : ℝ := if y<x then 1 else if x<y then -1 else 0

def position (E : I → ℝ) (i : I) := ∑ j, side (E i) (E j)

def score (E v : I → ℝ) : ℝ := ∑ i, position E i*v i

def penalty (E : I → ℝ) (i j : I) := (position E i-position E j)/(E i-E j)

private theorem side_neg (x y : ℝ) : side x y = -side y x := by
  rcases lt_trichotomy x y with h|h|h
  · simp [side,h,h.not_gt]
  · simp [h,side]
  · simp [side,h,h.not_gt]

private theorem ordered (x y z : ℝ) (h : y < x) :
    0 ≤ side x z-side y z := by
  unfold side
  split_ifs <;> linarith

omit [DecidableEq I] in
theorem position_step {E : I → ℝ} {i j : I} (h : E j < E i) :
    2 ≤ position E i-position E j := by
  classical
  have hn : i ≠ j := fun he => h.ne' (congrArg E he)
  rw [position,position,←sum_sub_distrib]
  have he : ({i,j} : Finset I) ⊆ univ := subset_univ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun k _ _ => ordered _ _ _ h))
  simp [side,hn,h,h.not_gt]
  norm_num

omit [DecidableEq I] in
theorem penalty_min (E : I → ℝ) (i j : I) : 2/|E i-E j| ≤ penalty E i j := by
  unfold penalty
  rcases lt_trichotomy (E j) (E i) with h|h|h
  · have hp := sub_pos.mpr h
    rw [abs_of_pos hp]
    exact div_le_div_of_nonneg_right (position_step h) hp.le
  · simp only [h,sub_self,abs_zero,div_zero,le_refl]
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h),←neg_sub (position E j),
      ←neg_sub (E j) (E i),neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (position_step h) (sub_nonneg.mpr h.le)

omit [DecidableEq I] in
theorem penalty_nonneg (E : I → ℝ) (i j : I) : 0 ≤ penalty E i j :=
  le_trans (by positivity) (penalty_min E i j)

omit [DecidableEq I] in
private theorem paired (E v : I → ℝ) :
    2*score E v = ∑ i, ∑ j, side (E i) (E j)*(v i-v j) := by
  have he : (∑ i, ∑ j, side (E i) (E j)*v j) = -score E v := by
    rw [sum_comm,score,←sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [position,sum_mul,←sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [side_neg (E i),neg_mul]
  simp only [mul_sub,sum_sub_distrib,he]
  simp only [score,position,sum_mul,sub_neg_eq_add,two_mul]

omit [DecidableEq I] in
theorem supports (E v : I → ℝ) : 2*score E v ≤ spread v := by
  rw [paired,spread]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold side
  split_ifs
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _
  · rw [zero_mul]; exact abs_nonneg _

omit [DecidableEq I] in
theorem contact (E : I → ℝ) : 2*score E E = spread E := by
  rw [paired,spread]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (E j) (E i) with h|h|h
  · simp [side,h,abs_of_pos (sub_pos.mpr h)]
  · simp [h]
  · simp [side,h,h.not_gt,abs_of_neg (sub_neg.mpr h)]

/-- Second-order Rayleigh correction, with tied levels omitted. -/
def shift (E : I → ℝ) (Y : Mat I) (i : I) :=
  ∑ j, ‖Y i j‖^2 / (E i-E j)

/-- Inverse gaps weighted by both transition strength and rank distance. -/
def stress (E : I → ℝ) (Y : Mat I) :=
  ∑ i, ∑ j, penalty E i j * ‖Y i j‖^2

omit [DecidableEq I] in
theorem stress_eq (E : I → ℝ) {Y : Mat I} (hY : Y.IsHermitian) :
    2*score E (shift E Y) = stress E Y := by
  let w (i j) := position E i*(‖Y i j‖^2/(E i-E j))
  have hs : score E (shift E Y) = ∑ i, ∑ j, w i j := by simp only [score,shift,mul_sum,w]
  rw [two_mul,hs,sum_comm (f:=w)]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib,stress]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : star (Y j i)=Y i j := congrArg (fun M : Mat I => M i j) hY.eq
  have hh : ‖Y j i‖ = ‖Y i j‖ := (norm_star _).symm.trans (congrArg norm h)
  unfold w penalty
  rw [hh,←neg_sub (E i) (E j),div_neg]
  ring

#print axioms stress_eq
#print axioms penalty_min

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
