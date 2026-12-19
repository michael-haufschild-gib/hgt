import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation at four horizontal positions with a transverse displacement

The first three horizontal rows of an exponential Gram matrix can be
eliminated using the polynomial (z-1)(z-u)(z-u²). What remains is a
single scalar Schur complement coupled to all the transverse coordinates.
-/
namespace HilbertMetric.BentConfiguration

open Matrix
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Sites (ι : Type*) := Fin 4 ⊕ ι

/-- The horizontal, mixed and transverse blocks after writing u = exp(t²).
The bend changes just one horizontal diagonal entry and the mixed entries
on that row and column. -/
def block (u y : ℝ) (v : ι → ℝ) : Matrix (Sites ι) (Sites ι) ℝ :=
  Matrix.of fun i j => match i,j with
    | .inl r,.inl s => u^(r.val*s.val) + if r = 3 ∧ s = 3 then u^9*y else 0
    | .inl r,.inr j => 1 + if r = 3 then v j else 0
    | .inr i,.inl s => 1 + if s = 3 then v i else 0
    | .inr i,.inr j => 1 + if i = j then u-1 else 0

/-- The data vanish on the first three horizontal sites. -/
def data (h : ℝ) (b : ι → ℝ) : Sites ι → ℝ
  | .inl r => if r = 3 then h else 0
  | .inr i => b i

/-- The coefficients of (z-1)(z-u)(z-u²) annihilate the first three rows. -/
private def stencil (ι : Type*) (u : ℝ) : Sites ι → ℝ
  | .inl i => ![-u^3,u^3+u^2+u,-(u^2+u+1),1] i
  | .inr _ => 0

/-- Horizontal Schur complement, before accounting for transverse data. -/
def horizontal (u y : ℝ) : ℝ :=
  (u-1)^3*u^3*(u+1)*(u^2+u+1)+u^9*y

/-- Final Schur complement multiplied by the transverse pivot. -/
def denom (u y : ℝ) (v : ι → ℝ) : ℝ :=
  (u-1)*horizontal u y - ∑ i, v i ^ 2

private theorem horizontal_rows (u y : ℝ) (v : ι → ℝ) (r : Fin 4) :
    (block u y v *ᵥ stencil ι u) (.inl r) =
      if r = 3 then horizontal u y else 0 := by
  fin_cases r <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
      stencil, block, horizontal] <;> ring

private theorem transverse_row (u y : ℝ) (v : ι → ℝ) (w : Sites ι → ℝ) (i : ι) :
    (block u y v *ᵥ w) (.inr i) = (block u y v *ᵥ w) (.inl 0) +
      (u-1)*w (.inr i) + v i*w (.inl 3) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_four,
    block,add_mul,Finset.sum_add_distrib,ite_mul]
  ring

private theorem block_stencil (u y : ℝ) (v : ι → ℝ) :
    block u y v *ᵥ stencil ι u = data (horizontal u y) v := by
  funext i
  cases i with
  | inl r => exact horizontal_rows u y v r
  | inr i =>
    rw [transverse_row,horizontal_rows]
    simp [data,stencil]

omit [Fintype ι] in
private theorem block_transpose (u y : ℝ) (v : ι → ℝ) :
    (block u y v)ᵀ = block u y v := by
  ext i j
  cases i <;> cases j <;> simp [block,Nat.mul_comm,and_comm,eq_comm]

omit [DecidableEq ι] in
private theorem pair_data (h : ℝ) (b : ι → ℝ) (w : Sites ι → ℝ) :
    data h b ⬝ᵥ w = h*w (.inl 3) + ∑ i, b i*w (.inr i) := by
  simp [dotProduct,Fintype.sum_sum_type,data]

/-- Cross the full system with the annihilating polynomial. -/
private theorem last_row {u y h : ℝ} {v b : ι → ℝ} {w : Sites ι → ℝ}
    (hw : block u y v *ᵥ w = data h b) :
    horizontal u y*w (.inl 3) + ∑ i, v i*w (.inr i) = h := by
  rw [← pair_data, ← block_stencil, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, block_transpose, hw, pair_data]
  simp [stencil]

private theorem transverse_eq {u y h : ℝ} {v b : ι → ℝ} {w : Sites ι → ℝ}
    (hw : block u y v *ᵥ w = data h b) (i : ι) :
    (u-1)*w (.inr i) = b i - v i*w (.inl 3) := by
  have he := transverse_row u y v w i
  rw [hw] at he
  simp [data] at he
  linear_combination -he

/-- Pairing with arbitrary transverse coefficients before division by u-1. -/
private theorem transverse_pair {u y h : ℝ} {v b : ι → ℝ} {w : Sites ι → ℝ}
    (hw : block u y v *ᵥ w = data h b) (a : ι → ℝ) :
    (u-1)*(∑ i, a i*w (.inr i)) =
      (∑ i, a i*b i) - (∑ i, a i*v i)*w (.inl 3) := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,transverse_eq hw]
  ring

theorem last_coefficient {u y h : ℝ} {v b : ι → ℝ} {w : Sites ι → ℝ}
    (hw : block u y v *ᵥ w = data h b) :
    denom u y v * w (.inl 3) = (u-1)*h - ∑ i, v i*b i := by
  unfold denom
  simp only [sq]
  linear_combination (u-1)*last_row hw - transverse_pair hw v

private theorem horizontal_zero {u y : ℝ} {v : ι → ℝ} {w : Sites ι → ℝ}
    (hu : 1 < u) (hw : block u y v *ᵥ w = 0)
    (h3 : w (.inl 3) = 0) (hz : ∀ i, w (.inr i) = 0) : w = 0 := by
  have h0 := congrFun hw (.inl 0)
  have h1 := congrFun hw (.inl 1)
  have h2 := congrFun hw (.inl 2)
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_four,block,h3,hz] at h0 h1 h2
  have hp : 0 < u := lt_trans zero_lt_one hu
  have hm : 0 < u-1 := sub_pos.mpr hu
  have e2 : w (.inl 2) = 0 := by
    apply mul_left_cancel₀ (show (u-1)^2*u*(u+1) ≠ 0 by positivity)
    linear_combination h2 - (u+1)*h1 + u*h0
  have e1 : w (.inl 1) = 0 := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination h1 - h0 - (u^2-1)*e2
  have e0 : w (.inl 0) = 0 := by simpa [e1,e2] using h0
  funext i
  cases i with
  | inl r => fin_cases r <;> assumption
  | inr i => exact hz i

theorem block_isUnit {u y : ℝ} {v : ι → ℝ} (hu : 1 < u)
    (hd : denom u y v ≠ 0) : IsUnit (block u y v) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro w z e
  have h0 : block u y v *ᵥ (w-z) = 0 := by rw [mulVec_sub,e,sub_self]
  have he : block u y v *ᵥ (w-z) = data 0 0 := by
    rw [h0]
    funext i
    cases i <;> simp [data]
  have h3 : (w-z) (.inl 3) = 0 := by
    have h := last_coefficient he
    apply mul_left_cancel₀ hd
    simpa using h
  apply sub_eq_zero.mp
  refine horizontal_zero hu h0 h3 fun i => ?_
  apply mul_left_cancel₀ (sub_pos.mpr hu).ne'
  rw [transverse_eq he,h3]
  simp

/-- Exact quadratic cost for the inverse of the original block matrix. -/
theorem block_cost {u y : ℝ} {v : ι → ℝ} (hu : 1 < u) (hd : denom u y v ≠ 0)
    (h : ℝ) (b : ι → ℝ) :
    data h b ⬝ᵥ ((block u y v)⁻¹ *ᵥ data h b) =
      ((∑ i, b i^2) + ((u-1)*h - ∑ i, v i*b i)^2 / denom u y v) / (u-1) := by
  have hw : block u y v *ᵥ ((block u y v)⁻¹ *ᵥ data h b) = data h b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (block_isUnit hu hd)),
      one_mulVec]
  rw [pair_data,eq_div_iff (sub_pos.mpr hu).ne',mul_comm, mul_add, transverse_pair hw,
    show (∑ i, b i*v i) = ∑ i, v i*b i from Finset.sum_congr rfl fun i _ => mul_comm _ _]
  have he := (eq_div_iff hd).mpr ((mul_comm _ _).trans (last_coefficient hw))
  rw [he]
  simp only [sq]
  ring

/-- The horizontal coordinate of each site. -/
def axis (t : ℝ) : Sites ι → ℝ
  | .inl i => i.val*t
  | .inr _ => 0

/-- At the fourth site the transverse displacement is t² times the bend l.
All other transverse sites lie on independent coordinate axes. -/
def offset (l : ι → ℝ) (t : ℝ) : Sites ι → ι → ℝ
  | .inl i => fun j => if i = 3 then l j*t^2 else 0
  | .inr i => fun j => if i = j then t else 0

/-- Unnormalised coherent Gram matrix. -/
def kernel (l : ι → ℝ) (t : ℝ) : Matrix (Sites ι) (Sites ι) ℝ :=
  Matrix.of fun i j =>
    Real.exp (axis t i * axis t j + ∑ k, offset l t i k * offset l t j k)

/-- Squared length of the displacement vector. -/
def sqLength (l : ι → ℝ) : ℝ := ∑ i, (l i)^2

/-- The block expression is the exponential inner-product kernel on the sites. -/
theorem kernel_eq (l : ι → ℝ) (t : ℝ) :
    kernel l t = block (Real.exp (t^2)) (Real.exp (sqLength l*t^4)-1)
      (fun i => Real.exp (l i*t^3)-1) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h : (i.val : ℝ)*t*(j.val*t) = (↑(i.val * j.val):ℝ)*t^2 := by
        rw [Nat.cast_mul]
        ring
      simp only [kernel,block,Matrix.of_apply,axis,offset,h,Real.exp_add,Real.exp_nat_mul]
      by_cases hi : i = 3
      · by_cases hj : j = 3
        · subst i; subst j
          have he : ∑ k, l k*t^2*(l k*t^2) = sqLength l*t^4 := by
            unfold sqLength
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          simp [he]
          ring
        · simp [hj]
      · simp [hi]
    | inr j =>
      by_cases hi : i = 3
      · simp [kernel,block,axis,offset,hi,mul_ite]
        ring_nf
      · simp [kernel,block,axis,offset,hi]
  | inr i =>
    cases j with
    | inl j =>
      by_cases hj : j = 3
      · simp [kernel,block,axis,offset,hj,ite_mul]
        ring_nf
      · simp [kernel,block,axis,offset,hj]
    | inr j =>
      by_cases h : i = j
      · subst j
        simp [kernel,block,axis,offset,ite_mul,sq]
      · simp [kernel,block,axis,offset,ite_mul,h]

/-- Inverse Gram energy for a prescribed response. -/
def energy (l a : ι → ℝ) (μ t : ℝ) : ℝ :=
  let b := data (μ*t^2) (fun i => t*a i)
  b ⬝ᵥ ((kernel l t)⁻¹ *ᵥ b)

end
end HilbertMetric.BentConfiguration
