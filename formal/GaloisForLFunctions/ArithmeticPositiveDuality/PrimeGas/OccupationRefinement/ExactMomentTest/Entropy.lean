import GaloisForLFunctions.LogarithmicChowla.FiniteEntropy

/-! # Entropy bounds the change of a normalized branch probability -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest

open Finset Real Set GaloisForLFunctions.LogarithmicChowla

variable {I : Type*} [Fintype I] [Nonempty I]

private def partition (e : I → ℝ) (c : ℝ) := ∑ j, exp (c*e j)

private theorem partition_pos (e : I → ℝ) (c : ℝ) : 0 < partition e c :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- The normalized powers of the positive branch weights whose logarithms are e. -/
def share (e : I → ℝ) (c : ℝ) (j : I) := exp (c*e j) / partition e c

private theorem share_pos (e : I → ℝ) (c : ℝ) (j : I) : 0 < share e c j :=
  div_pos (exp_pos _) (partition_pos _ _)

private theorem total_share (e : I → ℝ) (c : ℝ) : ∑ j, share e c j = 1 := by
  simp only [share,←sum_div]
  exact div_self (partition_pos e c).ne'

private def mean (e : I → ℝ) (c : ℝ) := ∑ j, share e c j * e j

private def response (e : I → ℝ) (c : ℝ) (i : I) := share e c i * (e i - mean e c)

private theorem share_deriv (e : I → ℝ) (c : ℝ) (i : I) :
    HasDerivAt (fun x => share e x i) (response e c i) c := by
  have term (j : I) : HasDerivAt (fun x : ℝ => exp (x*e j)) (exp (c*e j)*e j) c := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id c).mul_const (e j)).exp
  have hZ : HasDerivAt (partition e) (∑ j, exp (c*e j)*e j) c :=
    HasDerivAt.fun_sum (fun j _ => term j)
  have average : mean e c = (∑ j, exp (c*e j)*e j)/partition e c := by
    unfold mean share
    rw [Finset.sum_div]
    exact sum_congr rfl fun _ _ => by ring
  apply ((term i).div hZ (partition_pos _ _).ne').congr_deriv
  rw [response,average,share]
  field_simp [(partition_pos e c).ne']

private theorem log_share (e : I → ℝ) (c : ℝ) (i : I) :
    log (share e c i) = c*e i - log (partition e c) := by
  rw [share,log_div (exp_pos _).ne' (partition_pos _ _).ne',log_exp]

private theorem entropy_formula (e : I → ℝ) (c : ℝ) :
    ent (share e c) = log (partition e c) - c*mean e c := by
  have split (j : I) : share e c j * log (share e c j) =
      c*(share e c j*e j) - share e c j*log (partition e c) := by rw [log_share]; ring
  rw [ent_eq]
  simp_rw [split]
  rw [sum_sub_distrib,←mul_sum,←sum_mul,total_share,one_mul,neg_sub,mean]

/-- The centered derivative is a difference of two contributions between zero and entropy. -/
theorem entropy_deriv_bound (e : I → ℝ) (c : ℝ) (i : I) :
    |c * deriv (fun x => share e x i) c| ≤ ent (share e c) := by
  let q := share e c
  let H := ent q
  have pos (j : I) : 0 ≤ q j := (share_pos e c j).le
  have unit (j : I) : q j ≤ 1 :=
    (single_le_sum (f := q) (fun j _ => pos j) (mem_univ j)).trans_eq (total_share _ _)
  have nonneg (j : I) := Real.negMulLog_nonneg (pos j) (unit j)
  have small : Real.negMulLog (q i) ≤ H :=
    single_le_sum (f := fun j => Real.negMulLog (q j)) (fun j _ => nonneg j) (mem_univ i)
  have hH : 0 ≤ H := ent_nonneg pos (total_share e c)
  have mid : q i * H ≤ H := mul_le_of_le_one_left hH (unit i)
  have lower := mul_nonneg (pos i) hH
  have eqn : c * deriv (fun x => share e x i) c = q i * H - Real.negMulLog (q i) := by
    rw [(share_deriv e c i).deriv]
    change c * (share e c i * (e i-mean e c)) =
      share e c i * ent (share e c) - Real.negMulLog (share e c i)
    rw [Real.negMulLog,entropy_formula,log_share]
    ring
  rw [eqn,abs_le]
  exact ⟨by linarith only [small,lower],by linarith only [mid,nonneg i]⟩

/-- On the entire half-line c ≥ 1/2 every branch is Lipschitz with constant 2 log D. -/
theorem share_difference (e : I → ℝ) (i : I) (c : ℝ) (hc : 1/2 ≤ c) :
    |share e c i - share e 1 i| ≤ (2*log (Fintype.card I)) * |c-1| := by
  have bound (x : ℝ) (hx : 1/2 ≤ x) :
      ‖deriv (fun y => share e y i) x‖ ≤ 2*log (Fintype.card I) := by
    have h := (entropy_deriv_bound e x i).trans
      (ent_le_log_card (fun j => (share_pos e x j).le) (total_share e x))
    rw [abs_mul,abs_of_nonneg (show 0 ≤ x by linarith only [hx])] at h
    rw [Real.norm_eq_abs]
    have half := mul_le_mul_of_nonneg_right hx (abs_nonneg (deriv (fun y => share e y i) x))
    linarith only [h,half]
  exact (convex_Ici (1/2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (share_deriv e x i).differentiableAt.hasDerivAt.hasDerivWithinAt)
    bound (show 1 ∈ Ici (1/2 : ℝ) by norm_num) hc

#print axioms entropy_deriv_bound
#print axioms share_difference

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest
