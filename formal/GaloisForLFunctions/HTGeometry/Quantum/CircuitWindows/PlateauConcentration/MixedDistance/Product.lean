import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Line
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Ring.Pow

/-! # A product bound for coordinate repairs

If every cross-pair of two word sets differs by more than one step
on at least r coordinates, their density product is at most
(1+1/q)^{-r}. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
variable {q d : ℕ} [NeZero q]

abbrev Word (q d : ℕ) := Fin d → Fin q

def average (f : Word q d → ℝ) := (∑ x, f x)/(q:ℝ)^d

omit [NeZero q] in
theorem average_nonneg {f : Word q d → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ average f := div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

def prepend (i : Fin q) (x : Word q d) : Word q (d+1) :=
  Fin.cons (α:=fun _ => Fin q) i x

omit [NeZero q] in
private theorem slices (f : Word q (d+1) → ℝ) :
    average f = mean (fun i => average (fun x => f (prepend i x))) := by
  let e := Fin.consEquiv (n:=d) (fun _ => Fin q)
  rw [average,←e.sum_comp f,Fintype.sum_prod_type]
  simp only [mean,average,←sum_div,div_div,pow_succ]
  rfl

theorem select_word {f g : Word q d → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∃ x y, (∏ k, charge (x k) (y k))*(average f*average g) ≤ f x*g y := by
  induction d with
  | zero =>
    refine ⟨default,default,?_⟩
    simp only [average,Fintype.sum_unique,pow_zero,div_one,Fintype.prod_empty,one_mul]
    exact le_of_eq (congrArg₂ (· * ·) (congrArg f (Subsingleton.elim _ _))
      (congrArg g (Subsingleton.elim _ _)))
  | succ d ih =>
    let F i x := f (prepend (d:=d) i x)
    let G j y := g (prepend (d:=d) j y)
    obtain ⟨i,j,hij⟩ := select (f:=fun i => average (F i)) (g:=fun j => average (G j))
      (fun _ => average_nonneg fun _ => hf _) (fun _ => average_nonneg fun _ => hg _)
    obtain ⟨x,y,hxy⟩ := ih (f:=F i) (g:=G j) (fun _ => hf _) (fun _ => hg _)
    refine ⟨prepend i x,prepend j y,?_⟩
    rw [slices f,slices g,Fin.prod_univ_succ]
    simp only [prepend,Fin.cons_zero,Fin.cons_succ]
    rw [mul_comm (charge i j),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hij
      (prod_nonneg fun k _ => (charge_pos (x k) (y k)).le)).trans hxy

def distant (x y : Word q d) := univ.filter fun k => 1 < steps (x k) (y k)

def fraction (A : Finset (Word q d)) := (A.card:ℝ)/(q:ℝ)^d

omit [NeZero q] in
private theorem indicator_mean (A : Finset (Word q d)) :
    average (fun x => if x ∈ A then 1 else 0) = fraction A := by
  simp [average,fraction]

theorem select_cells (A B : Finset (Word q d)) {r : ℕ}
    (h : 1 < gain q^r*(fraction A*fraction B)) :
    ∃ x ∈ A, ∃ y ∈ B, (distant x y).card < r := by
  obtain ⟨x,y,ht⟩ := select_word (f:=fun x => if x ∈ A then 1 else 0)
    (g:=fun y => if y ∈ B then 1 else 0)
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
  rw [indicator_mean,indicator_mean] at ht
  have hp : 0 < fraction A*fraction B :=
    lt_of_mul_lt_mul_left (by rw [mul_zero]; exact one_pos.trans h)
      (pow_nonneg (zero_le_one.trans (gain_one q)) _)
  have hh := (mul_pos (prod_pos (s:=univ) (fun k _ => charge_pos (x k) (y k))) hp).trans_le ht
  have ha : x ∈ A := by by_contra he; simp [he] at hh
  have hb : y ∈ B := by by_contra he; simp [he] at hh
  refine ⟨x,ha,y,hb,?_⟩
  rw [if_pos ha,if_pos hb,mul_one] at ht
  have he : (∏ k, charge (x k) (y k)) = gain q^(distant x y).card := by
    simp only [charge,distant,←prod_filter,prod_const]
  rw [he] at ht
  by_contra! hh'
  exact h.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (gain_one q) hh') hp.le).trans ht)

theorem block_gain (r : ℕ) : (2:ℝ)^r ≤ gain q^(q*r) := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h₁ := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(q:ℝ) by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) q
  rw [mul_div_cancel₀ _ hq,show (1:ℝ)+1=2 by norm_num] at h₁
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h₁ r

#print axioms select_cells
#print axioms block_gain

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
