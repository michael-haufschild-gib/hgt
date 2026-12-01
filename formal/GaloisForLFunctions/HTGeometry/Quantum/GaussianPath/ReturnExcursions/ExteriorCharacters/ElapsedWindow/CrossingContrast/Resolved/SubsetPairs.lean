import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Resolved.Terms

/-! # Signed contrast on separated energy subsets -/

open Finset Complex
open scoped ComplexConjugate symmDiff
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def resolvedContrast (F : Finset (Finset I)) (c : ↥F × I → ℂ) (E : ↥F × I → ℝ)
    (w η : ℝ) (r : ℕ) :=
  ∑ S : ↥F, ∑ T : ↥F, if r<(S.val ∆ T.val).card then
    ∑ i, ∑ j, resolvedTerm η (c (S,i)*conj (c (T,j))) (w*(E (T,j)-E (S,i))) else 0

/-- Summing over the extra energy indices costs at most one per
subset pair. The small-support loss therefore has no dimension factor
from those additional indices. -/
theorem resolved_floor (F : Finset (Finset I)) (c : ↥F × I → ℂ) (E : ↥F × I → ℝ)
    (hc : ∀ S, (∑ i, ‖c (S,i)‖)≤1) (w : ℝ) {η : ℝ} (hη : 0≤η) (hη' : η≤1) (r : ℕ) :
    forwardContrast c E w ≤ resolvedContrast F c E w η r+
      (F.card:ℝ)^2*η+2*F.card*(2^r*(3/2)^Fintype.card I) := by
  let z (S T : ↥F) (i j : I) := c (S,i)*conj (c (T,j))
  let x (S T : ↥F) (i j : I) := w*(E (T,j)-E (S,i))
  let A (S T : ↥F) := ∑ i, ∑ j, forwardTerm (z S T i j) (x S T i j)
  let R (S T : ↥F) := if r<(S.val ∆ T.val).card then
      ∑ i, ∑ j, resolvedTerm η (z S T i j) (x S T i j) else 0
  let Z : ℝ := 2^r*(3/2)^Fintype.card I
  have hm (S T : ↥F) : (∑ i, ∑ j, ‖z S T i j‖) ≤ 1 := by
    simp only [z,norm_mul,Complex.norm_conj,←mul_sum,←sum_mul]
    exact mul_le_one₀ (hc S) (sum_nonneg fun _ _ => norm_nonneg _) (hc T)
  have hb (S T : ↥F) : A S T ≤ R S T+η+(if (S.val ∆ T.val).card≤r then 2 else 0) := by
    by_cases h : (S.val ∆ T.val).card≤r
    · simp only [R,not_lt.mpr h,if_false,h,if_true,zero_add]
      calc
        A S T ≤ ∑ i, ∑ j, 2*‖z S T i j‖ :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => term_le_diameter _ _
        _ ≤ 2 := by simp_rw [←mul_sum]; simpa only [mul_one] using
                        mul_le_mul_of_nonneg_left (hm S T) (by norm_num : (0:ℝ)≤2)
        _ ≤ _ := le_add_of_nonneg_left hη
    · simp only [R,lt_of_not_ge h,if_true,h,if_false,add_zero]
      calc
        A S T ≤ ∑ i, ∑ j, (resolvedTerm η (z S T i j) (x S T i j)+η*‖z S T i j‖) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => term_le_resolved _ _ hη hη'
        _ ≤ _ := by
          simp_rw [sum_add_distrib,←mul_sum]
          exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hm S T) hη).trans_eq (mul_one _))
  have hnear (S : ↥F) : (∑ T : ↥F, if (S.val ∆ T.val).card≤r then (2:ℝ) else 0)≤2*Z := calc
    _ = ∑ T ∈ F, if (S.val ∆ T).card≤r then (2:ℝ) else 0 :=
      sum_coe_sort F (fun T => if (S.val ∆ T).card≤r then (2:ℝ) else 0)
    _ = 2*((F.filter fun T => (S.val ∆ T).card≤r).card:ℝ) := by
      rw [←sum_filter]; simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (small_support_count F S.val r) (by norm_num)
  have hrow (S : ↥F) : (∑ T, A S T)≤(∑ T, R S T)+(F.card:ℝ)*η+2*Z := by
    have hh := sum_le_sum (s:=univ) (fun T _ => hb S T)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hh
    exact hh.trans (add_le_add le_rfl (hnear S))
  have he : forwardContrast c E w=∑ S, ∑ T, A S T := by
    simp only [forwardContrast,Fintype.sum_prod_type,A,z,x]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  have hh := sum_le_sum (s:=univ) (fun S _ => hrow S)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hh
  change _≤(∑ S, ∑ T, R S T)+(F.card:ℝ)^2*η+2*F.card*Z
  linarith only [hh]

#print axioms resolved_floor
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
