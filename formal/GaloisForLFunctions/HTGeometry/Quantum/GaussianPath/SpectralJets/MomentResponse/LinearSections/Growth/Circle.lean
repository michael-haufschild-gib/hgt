import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

/-! # A finite circle test for polynomial growth

Sampling more roots of unity than the degree recovers the central
value exactly. The same grid works for every polynomial in a family. -/

open Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
noncomputable section

def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

theorem root_norm (n : ℕ) : ‖root n‖ = 1 := by
  rw [root,mul_div_right_comm,show (2 * Real.pi : ℂ) / n = ((2*Real.pi/(n:ℝ):ℝ):ℂ)
    by push_cast; rfl]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem sum_power {n k : ℕ} (hk : k ≠ 0) (h : k < n) :
    ∑ j ∈ range n, (root n ^ j)^k = 0 := by
  have hu : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp _ (by omega)
  have hswap (a b : ℕ) : (root n ^ a)^b = (root n ^ b)^a := by
    rw [←pow_mul,←pow_mul,mul_comm]
  simp_rw [fun j => hswap j k]
  rw [geom_sum_eq (hu.pow_ne_one_of_pos_of_lt hk h) n,hswap,hu.pow_eq_one,one_pow,sub_self,zero_div]

theorem circle_sum (p : ℂ[X]) {n : ℕ} (h : p.natDegree < n) :
    ∑ j ∈ range n, p.eval (root n ^ j) = n * p.eval 0 := by
  simp_rw [eval_eq_sum_range' h]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [←mul_sum]
  by_cases h₀ : k = 0
  · rw [h₀]
    simp only [pow_zero,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact mul_comm ..
  · rw [sum_power h₀ (mem_range.mp hk),zero_pow h₀,mul_zero,mul_zero]

theorem circle_sample (p : ℂ[X]) {n : ℕ} (h : p.natDegree < n) :
    ∃ j ∈ range n, ‖p.eval 0‖ ≤ ‖p.eval (root n ^ j)‖ := by
  apply exists_le_of_sum_le (show (range n).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  apply le_trans _ (norm_sum_le _ (fun j => p.eval (root n ^ j)))
  rw [sum_const,card_range,nsmul_eq_mul,circle_sum p h,norm_mul,Complex.norm_natCast]

theorem boundary (p : ℂ[X]) (R : ℝ) (hr : 0 ≤ R) :
    ∃ z : ℂ, ‖z-1‖=R ∧ ‖p.eval 1‖ ≤ ‖p.eval z‖ := by
  let q := p.comp (1+C (R:ℂ)*X)
  obtain ⟨i,_,hi⟩ := circle_sample q (Nat.lt_succ_self _)
  refine ⟨1+(R:ℂ)*root (q.natDegree+1)^i,?_,?_⟩
  · rw [add_sub_cancel_left,norm_mul,norm_pow,root_norm,one_pow,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hr]
  · simpa only [q,eval_comp,eval_add,eval_one,eval_C,eval_mul,eval_X,mul_zero,add_zero] using hi

#print axioms circle_sample
#print axioms boundary

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
