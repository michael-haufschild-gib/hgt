import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Pass
import Mathlib.Tactic.Module

/-! # Contracting the residual in support-weighted norm

For a unitary 1+Z the Hermitian part of Z is −Z*Z/2. Eliminating
all imaginary coefficients by one sweep therefore leaves quadratic
error in the full weighted algebra. Truncation is charged only to
the output circuit. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open DiagonalSynthesis
variable {K : ℕ} {r b : ℝ}

def sweepCost (K L : ℕ) := ∑ P : Label K, price L P

private theorem skew (Z : Reg K) :
    (∑ P, linear P (pauliCoeff Z P).im) = (1/2:ℂ) • (Z-star Z) := by
  conv_rhs => rw [←sum_pauliCoeff_smul Z,star_sum,←sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [star_smul,show star (finitePauliMatrix P) = finitePauliMatrix P from
    finitePauliMatrix_isHermitian P,←sub_smul,smul_smul,Complex.star_def,
    Complex.sub_conj,linear]
  congr 1
  push_cast
  ring

private theorem residue (X : Reg K) (hx : X ∈ unitary (Reg K)) :
    let Z := X-1
    Z-(∑ P, linear P (pauliCoeff Z P).im) = (-1/2:ℂ) • (star Z * Z) := by
  intro Z
  have he : star Z * Z = -(Z+star Z) := by
    unfold Z
    rw [star_sub,star_one,Matrix.sub_mul,Matrix.mul_sub,(Unitary.mem_iff.mp hx).1,
      Matrix.mul_one,Matrix.one_mul]
    abel
  rw [skew,he,smul_neg,←neg_smul,show -(-1/2:ℂ)=1/2 by ring]
  module

theorem correct (hk : 2 ≤ K) (hr : 1 ≤ r) (L : ℕ) (X : Reg K)
    (hx : X ∈ unitary (Reg K)) (h : mass r (X-1) ≤ b) (hb : b ≤ 1/32) :
    ∃ Y W : Reg K, Y ∈ unitary (Reg K) ∧ W ∈ unitary (Reg K) ∧ Realizes (sweepCost K L) W ∧
      ‖Y-W‖ * r^L ≤ 2*b ∧ mass r (star Y*X-1) ≤ b/2 := by
  let Z := X-1
  let a (P) := (pauliCoeff Z P).im
  let A := ∑ P, linear P (a P)
  have hp := zero_lt_one.trans_le hr
  have hb₀ : 0 ≤ b := (mass_nonneg hr _).trans h
  have ha : ∑ P, fee r P (a P) ≤ b := by
    apply le_trans _ h
    exact sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
  have ha₀ : 0 ≤ ∑ P, fee r P (a P) := sum_nonneg fun P _ => by unfold fee; positivity
  obtain ⟨Y,W,hy,hw,hs,he,ht⟩ := sweep hk hr L a univ (ha.trans (hb.trans (by norm_num)))
  have hx' : mass r (Z-A) ≤ b^2 := by
    rw [show Z-A = (-1/2:ℂ) • (star Z * Z) from residue X hx,mass_smul]
    apply (mul_le_of_le_one_left (mass_nonneg hr _) (by norm_num : ‖(-1/2:ℂ)‖ ≤ 1)).trans
    apply (mass_mul hr ..).trans
    rw [mass_star hr,pow_two]
    exact mul_self_le_mul_self (mass_nonneg hr _) h
  have hy' : mass r (Y-1-A) ≤ 2*b^2 :=
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀ ha _) (by norm_num))
  have hd : mass r (X-Y) ≤ 3*b^2 := by
    rw [show X-Y=Z-A-(Y-1-A) by dsimp only [Z]; abel]
    exact ((mass_sub hr ..).trans (add_le_add hx' hy')).trans_eq (by ring)
  have hc : mass r (star Y) ≤ 2 := by
    rw [mass_star hr]
    have hm := mass_sub hr (X-1) (X-Y)
    rw [show X-1-(X-Y)=Y-1 by abel] at hm
    have ht' := mass_add hr (Y-1) 1
    rw [sub_add_cancel,mass_one] at ht'
    nlinarith only [hm,h,hd,ht',hb,hb₀,mul_le_mul_of_nonneg_right hb hb₀]
  refine ⟨Y,W,hy,hw,hs,he.trans (mul_le_mul_of_nonneg_left ha (by norm_num)),?_⟩
  rw [show star Y*X-1 = star Y*(X-Y) by rw [Matrix.mul_sub,(Unitary.mem_iff.mp hy).1]]
  apply ((mass_mul hr ..).trans (mul_le_mul hc hd (mass_nonneg hr _) (by norm_num))).trans
  nlinarith only [hb₀,mul_le_mul_of_nonneg_right hb hb₀]

theorem refine_steps (hk : 2 ≤ K) (hr : 1 ≤ r) (L N : ℕ) (X : Reg K)
    (hx : X ∈ unitary (Reg K)) (h : mass r (X-1) ≤ b) (hb : b ≤ 1/32) :
    ∃ W : Reg K, W ∈ unitary (Reg K) ∧ Realizes (N*sweepCost K L) W ∧
      ‖X-W‖ ≤ 4*b/r^L + b/2^N := by
  have hp := zero_lt_one.trans_le hr
  have hb₀ : 0 ≤ b := (mass_nonneg hr _).trans h
  induction N generalizing b X with
  | zero =>
    refine ⟨1,one_mem _,by rw [zero_mul]; exact Realizes.one K,?_⟩
    rw [pow_zero,div_one]
    exact ((operator_le hr _).trans h).trans (le_add_of_nonneg_left (by positivity))
  | succ N ih =>
    obtain ⟨Y,V,hy,hv,hs,he,ht⟩ := correct hk hr L X hx h hb
    obtain ⟨W,hw,hW,hh⟩ :=
      ih _ (mul_mem (Unitary.star_mem hy) hx) ht (by linarith only [hb]) (by positivity)
    refine ⟨V*W,mul_mem hv hw,?_,?_⟩
    · rw [Nat.succ_mul,add_comm]
      exact hs.mul hW
    · have hd := product_error (X:=Y) (Y:=star Y*X) (V:=W)
        (mul_mem (Unitary.star_mem hy) hx) hv
      rw [←Matrix.mul_assoc,(Unitary.mem_iff.mp hy).2,Matrix.one_mul] at hd
      apply (hd.trans (add_le_add ((le_div_iff₀ (pow_pos hp L)).mpr he) hh)).trans_eq
      rw [pow_succ]
      ring

#print axioms correct
#print axioms refine_steps

end
end GaloisForLFunctions.HTGeometry.PauliAction
