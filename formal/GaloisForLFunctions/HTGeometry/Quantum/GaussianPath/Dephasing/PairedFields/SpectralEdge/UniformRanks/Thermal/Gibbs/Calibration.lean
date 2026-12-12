import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A quantitative Gibbs calibration

Use equally spaced temperatures in reverse order. The extra
constant column plays the role of a zero field. Each permutation
pays its squared displacement in the exponent. -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {q : ℕ} {B : ℝ}

def temperature (B : ℝ) (i : Fin q) := B*((q:ℝ)-i.val)
def strength (j : Fin q) := (q:ℝ)^3*j.val
def cost (B : ℝ) (i j : Fin q) := 2*temperature B i * strength j
def baseline (q : ℕ) (B : ℝ) := ∑ j : Fin q, cost B j j

theorem temperature_bounds (hB : 1≤B) (hb : B≤q) (i : Fin q) :
    B ≤ temperature B i ∧ temperature B i ≤ (q:ℝ)^2 := by
  have hi : (i.val:ℝ)+1≤q := by exact_mod_cast i.isLt
  have ht : 1≤(q:ℝ)-i.val := by linarith only [hi]
  unfold temperature
  exact ⟨le_mul_of_one_le_right (zero_le_one.trans hB) ht,
    (mul_le_mul hb (sub_le_self _ (Nat.cast_nonneg _)) (zero_le_one.trans ht)
      (Nat.cast_nonneg _)).trans_eq (sq _).symm⟩

theorem strength_bounds (j : Fin q) : 0 ≤ strength j ∧ strength j ≤ (q:ℝ)^4 :=
  ⟨by unfold strength;positivity,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le)
      (by positivity : 0≤(q:ℝ)^3)).trans_eq (pow_succ _ 3).symm⟩

theorem baseline_bound (hB : 1≤B) (hb : B≤q) : baseline q B ≤ 2*(q:ℝ)^7 := by
  have h (j : Fin q) : cost B j j ≤ 2*(q:ℝ)^2*(q:ℝ)^4 := by
    have hi := temperature_bounds hB hb j
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi.2 two_pos.le) (strength_bounds j).2
      (strength_bounds j).1 (by positivity)
  refine (sum_le_sum (s:=univ) fun j _ => h j).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

private theorem displacement (σ : Equiv.Perm (Fin q)) (B : ℝ) :
    ∑ j, cost B (σ j) j = baseline q B +
      B*q^3 * ∑ j, (((σ j).val:ℝ)-j.val)^2 := by
  have h (j : Fin q) : cost B (σ j) j =
      cost B j j+B*q^3*(((σ j).val:ℝ)-j.val)^2 +
      B*q^3*((j.val:ℝ)^2-((σ j).val:ℝ)^2) := by
    unfold cost temperature strength
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
    Equiv.sum_comp σ (fun i => (i.val:ℝ)^2),sub_self,mul_zero,add_zero]
  rfl

theorem cost_gap (hB : 1≤B) {σ : Equiv.Perm (Fin q)} (h : σ≠1) :
    baseline q B+(q:ℝ)^3 ≤ ∑ j, cost B (σ j) j := by
  have hn : ∃ j, σ j ≠ j := by
    by_contra! h'
    exact h (Equiv.ext h')
  obtain ⟨j,hj⟩ := hn
  have hl : 1 ≤ (((σ j).val:ℝ)-j.val)^2 := by
    have hh : (σ j).val ≠ j.val := mt Fin.ext hj
    rcases lt_or_gt_of_ne hh with ht|ht
    · have hu : ((σ j).val:ℝ)+1≤j.val := by exact_mod_cast ht
      nlinarith only [hu,sq_nonneg (((σ j).val:ℝ)-j.val+1)]
    · have hu : (j.val:ℝ)+1≤(σ j).val := by exact_mod_cast ht
      nlinarith only [hu,sq_nonneg (((σ j).val:ℝ)-j.val-1)]
  rw [displacement]
  have hd := hl.trans (single_le_sum (f:=fun i => (((σ i).val:ℝ)-i.val)^2)
    (fun i _ => sq_nonneg _) (mem_univ j))
  exact add_le_add le_rfl ((le_mul_of_one_le_left (by positivity : 0≤(q:ℝ)^3) hB).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hB) (by positivity)) hd))

theorem count_gap (hq : 4≤q) :
    2 * (q.factorial:ℝ) * 2^q ≤ Real.exp ((q:ℝ)^3) := by
  have he : 1+q*q+q ≤ q^3 := by
    have h := Nat.mul_le_mul_left (q*q) hq
    have hh := Nat.mul_le_mul_left q hq
    rw [pow_succ,sq]
    omega
  have hb : (q.factorial:ℝ) ≤ (2:ℝ)^(q*q) := by
    rw [pow_mul]
    exact_mod_cast ((Nat.factorial_le_pow q).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le q))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb two_pos.le)
    (by positivity : 0 ≤ (2:ℝ)^q)).trans ?_
  rw [←pow_succ',←pow_add]
  have hi : q*q+1+q ≤ q^3 := by omega
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi).trans
    ((pow_le_pow_left₀ two_pos.le (show 2≤Real.exp 1 by simpa using Real.add_one_le_exp 1) _).trans_eq
      (by rw [←Real.exp_nat_mul,Nat.cast_pow,mul_one]))

def Calibrated (B : ℝ) (M : Matrix (Fin q) (Fin q) ℝ) :=
  ∀ i j, Real.exp (-cost B i j) ≤ M i j ∧ M i j ≤ 2*Real.exp (-cost B i j)

private theorem head_product {M : Matrix (Fin q) (Fin q) ℝ} (h : Calibrated B M) :
    Real.exp (-baseline q B) ≤ ∏ j, M j j := by
  rw [baseline,←sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun j _ => (Real.exp_pos _).le) (fun j _ => (h j j).1)

private theorem tail_product (hB : 1≤B) {M : Matrix (Fin q) (Fin q) ℝ} (h : Calibrated B M)
    {σ : Equiv.Perm (Fin q)} (hσ : σ≠1) :
    |((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ j, M (σ j) j| ≤
      2^q*Real.exp (-(baseline q B+(q:ℝ)^3)) := by
  have hn (j : Fin q) : 0 ≤ M (σ j) j :=
    (Real.exp_pos _).le.trans (h _ _).1
  have hs : |((Equiv.Perm.sign σ : ℤ):ℝ)|=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h' <;> simp [h']
  rw [abs_mul,hs,one_mul,abs_of_nonneg (prod_nonneg (fun j _ => hn j))]
  apply (prod_le_prod (s:=univ) (fun j _ => hn j) (fun j _ => (h _ _).2)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Real.exp_sum,sum_neg_distrib]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (cost_gap hB hσ))) (by positivity)

/-- The product of the diagonal entries exceeds the competing
Leibniz mass by at least half its exponential lower bound. -/
theorem calibrated_det {M : Matrix (Fin q) (Fin q) ℝ}
    (hq : 4≤q) (hB : 1≤B) (h : Calibrated B M) :
    Real.exp (-baseline q B)/2 ≤ M.det := by
  let s := (univ : Finset (Equiv.Perm (Fin q))).erase 1
  let w (σ : Equiv.Perm (Fin q)) :=
    ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ j, M (σ j) j
  have hs : (s.card:ℝ) ≤ q.factorial := by
    exact_mod_cast (show s.card≤q.factorial by
      simpa only [Fintype.card_perm,Fintype.card_fin] using card_le_univ s)
  have ht : |∑ σ ∈ s, w σ| ≤ Real.exp (-baseline q B)/2 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s:=s) fun σ hσ =>
      tail_product hB h (ne_of_mem_erase hσ)).trans
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    rw [neg_add,Real.exp_add,Real.exp_neg ((q:ℝ)^3)]
    have he := count_gap hq
    have hp := Real.exp_pos (-baseline q B)
    field_simp
    linarith only [he]
  have he : M.det=(∏ j, M j j)+∑ σ ∈ s, w σ := by
    rw [Matrix.det_apply']
    change ∑ σ, w σ=_
    rw [←add_sum_erase _ _ (mem_univ 1)]
    have h₁ : w 1=∏ j, M j j := by simp [w]
    rw [h₁]
  rw [he]
  linarith only [(abs_le.mp ht).1,head_product h]

theorem calibrated_lower {M : Matrix (Fin q) (Fin q) ℝ}
    (hq : 4≤q) (hB : 1≤B) (hb : B≤q) (h : Calibrated B M) :
    Real.exp (-(2*(q:ℝ)^7))/2 ≤ M.det :=
  (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (baseline_bound hB hb)))
    two_pos.le).trans (calibrated_det hq hB h)

#print axioms calibrated_lower

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
