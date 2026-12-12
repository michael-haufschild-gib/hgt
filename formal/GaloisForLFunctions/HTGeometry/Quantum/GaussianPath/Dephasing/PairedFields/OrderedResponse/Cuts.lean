import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.EnergySpread
import Mathlib.Tactic.Linarith

/-! # The cost of moving a sorted spectrum through a change of frame

At any rank, the errors of the preceding partial sum and the
following tail have opposite signs. Their absolute values add
to the loss of signed spread when summed over the ranks. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.OrderedResponse
noncomputable section
variable {I : Type*} [Fintype I] {p : I → I → ℝ}

/-- An initial segment cannot decrease under a doubly stochastic
mixing of increasing data. Subtract the value at the cut. -/
private theorem cut (hn : ∀ j i, 0 ≤ p j i) (hr : ∀ j, ∑ i, p j i = 1)
    (hc : ∀ i, ∑ j, p j i = 1) (v : I → ℝ) (S : I → Prop) [DecidablePred S]
    (a : ℝ) (hl : ∀ i, S i → v i ≤ a) (hu : ∀ i, ¬ S i → a ≤ v i) :
    0 ≤ ∑ i, if S i then rowMean p v i - v i else 0 := by
  let w i := if S i then v i-a else 0
  have hb (i : I) :
      rowMean p w i - w i ≤ (if S i then rowMean p v i-v i else 0) := by
    by_cases hi : S i
    · rw [if_pos hi,show w i=v i-a from if_pos hi]
      have h : rowMean p w i ≤ rowMean p v i-a := by
        rw [show rowMean p v i-a = ∑ j, p i j*(v j-a) by
          simp only [mul_sub,sum_sub_distrib,←sum_mul,hr,one_mul,rowMean]]
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hn i j)
        by_cases hj : S j
        · simp only [w,if_pos hj,le_refl]
        · simpa only [w,if_neg hj] using sub_nonneg.mpr (hu j hj)
      linarith only [h]
    · rw [if_neg hi,show w i=0 from if_neg hi,sub_zero]
      refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hn i j) ?_
      by_cases hj : S j
      · simpa only [w,if_pos hj] using sub_nonpos.mpr (hl j hj)
      simp only [w,if_neg hj,le_refl]
  have he : ∑ i, (rowMean p w i-w i) = 0 := by
    simp only [rowMean,sum_sub_distrib]
    rw [sum_comm]
    simp only [←sum_mul,hc,one_mul,sub_self]
  exact he.ge.trans (sum_le_sum fun i _ => hb i)

variable [LinearOrder I]

/-- Signed sum of gaps in the prescribed order. -/
def ordered (f : I → ℝ) := ∑ i, ∑ j, if i < j then f j-f i else 0

theorem double_ordered {v : I → ℝ} (hv : Monotone v) : 2*ordered v = spread v := by
  rw [two_mul,ordered]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib,spread]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · rw [if_pos h,if_neg (not_lt_of_ge h.le),add_zero,abs_of_nonpos (sub_nonpos.mpr (hv h.le)),neg_sub]
  · subst j
    simp
  · rw [if_neg (not_lt_of_ge h.le),if_pos h,zero_add,abs_of_nonneg (sub_nonneg.mpr (hv h.le))]

private theorem one (hn : ∀ j i, 0 ≤ p j i) (hr : ∀ j, ∑ i, p j i = 1)
    (hc : ∀ i, ∑ j, p j i = 1) {v : I → ℝ} (hv : Monotone v)
    (f : I → ℝ) (hf : f = rowMean p v) (i : I) :
    |f i-v i| ≤ (∑ j, if j < i then f j-v j else 0) + (∑ j, if i < j then v j-f j else 0) := by
  have hL : 0 ≤ ∑ j, if j < i then f j-v j else 0 := by
    rw [hf]
    exact cut hn hr hc _ (fun j => j < i) (v i) (fun _ hj => hv (le_of_lt hj))
      (fun _ hj => hv (le_of_not_gt hj))
  have hR : 0 ≤ ∑ j, if i < j then v j-f j else 0 := by
    have hh := cut hn hr hc (fun j => -v j) (fun j => i < j) (-v i)
      (fun _ hj => neg_le_neg (hv (le_of_lt hj))) (fun _ hj => neg_le_neg (hv (le_of_not_gt hj)))
    rw [hf]
    simpa only [rowMean,mul_neg,sum_neg_distrib,neg_sub_neg] using hh
  have ht : ∑ j, (f j-v j)=0 := by
    rw [hf]
    simp only [rowMean,sum_sub_distrib]
    rw [sum_comm]
    simp only [←sum_mul,hc,one_mul,sub_self]
  have he : (∑ j, if j < i then f j-v j else 0) - (∑ j, if i < j then v j-f j else 0) =
      0-(f i-v i) := by
    have hz : (∑ j, if j=i then f i-v i else 0)=f i-v i := by simp
    conv_rhs => lhs; rw [←ht]
    conv_rhs => rhs; rw [←hz]
    rw [←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with h|h|h
    · simp only [if_pos h,if_neg (not_lt_of_ge h.le),if_neg h.ne]
    · subst j
      simp
    · rw [if_pos h,if_neg (not_lt_of_ge h.le),if_neg h.ne',zero_sub,neg_sub,sub_zero]
  exact abs_le.mpr ⟨by linarith only [he,hR],by linarith only [he,hL]⟩

theorem loss (hn : ∀ j i, 0 ≤ p j i) (hr : ∀ j, ∑ i, p j i = 1)
    (hc : ∀ i, ∑ j, p j i = 1) {v : I → ℝ} (hv : Monotone v)
    (f : I → ℝ) (hf : f = rowMean p v) :
    (∑ i, |f i-v i|) + ordered f ≤ ordered v := by
  apply (add_le_add_left (sum_le_sum fun i _ => one hn hr hc hv f hf i) _).trans_eq
  rw [sum_add_distrib,sum_comm,←sum_add_distrib,ordered,ordered,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h]
    ring
  · simp [h]

#print axioms loss

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.OrderedResponse
