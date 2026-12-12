import GaloisForLFunctions.HTGeometry.FiniteQubitPauliBasisLaw
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Digits

/-! # The adjoint rotation controls a one-spin gate modulo phase

The three Pauli coefficients give real orthogonal coordinates for
unitary conjugation. Twirling bounds the displacement from a scalar
by the sum of the three displacements of the coordinate axes. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SpectralJets.MomentResponse.FiniteDates

abbrev Spin := Matrix Bool Bool ℂ
abbrev Frame := unitaryGroup Bool ℂ
abbrev Axes := Matrix (Fin 3) (Fin 3) ℝ

theorem pauli_unitary (a : Fin 3) : finiteQubitPauli a ∈ unitary Spin := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (finiteQubitPauli_isHermitian a).eq]
  exact boolPauliOption_mul_self (some a)

private theorem pairing (a b : Fin 3) :
    (finiteQubitPauli a * finiteQubitPauli b).trace = if a=b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [finiteQubitPauli,trace,Matrix.mul_apply]

def axis (U : Frame) (b : Fin 3) : Spin := U.val*finiteQubitPauli b*star U.val

def rotation (U : Frame) : Axes :=
  Matrix.of fun a b => ((finiteQubitPauli a * axis U b).trace/2).re

private theorem coefficient (U : Frame) (a b : Fin 3) :
    (rotation U a b : ℂ) = (finiteQubitPauli a * axis U b).trace/2 := by
  apply Complex.conj_eq_iff_re.mp
  have hh : (axis U b)ᴴ=axis U b := by
    rw [axis,Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,(finiteQubitPauli_isHermitian b).eq,mul_assoc]
  rw [map_div₀,map_ofNat,←Complex.star_def,←trace_conjTranspose,conjTranspose_mul,hh,
    (finiteQubitPauli_isHermitian a).eq,trace_mul_comm]

theorem expansion (U : Frame) (b : Fin 3) :
    U.val*finiteQubitPauli b*star U.val = ∑ a, (rotation U a b : ℂ) • finiteQubitPauli a := by
  let M := axis U b
  have hz : M.trace=0 := by
    change (U.val*finiteQubitPauli b*star U.val).trace=0
    rw [trace_mul_comm,←mul_assoc,(Unitary.mem_iff.mp U.2).1,one_mul]
    fin_cases b <;> simp [trace,finiteQubitPauli]
  simp only [coefficient]
  change M=∑ a, ((finiteQubitPauli a*M).trace/2) • finiteQubitPauli a
  have hd : M false false+M true true=0 := by simpa [trace,add_comm] using hz
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [finiteQubitPauli,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,smul_eq_mul] <;>
    first | linear_combination hd / 2
          | linear_combination ((M true false-M false true)/2)*Complex.I_sq
          | linear_combination ((M false true-M true false)/2)*Complex.I_sq

private theorem doubled (U : Frame) (a b : Fin 3) :
    (finiteQubitPauli a * axis U b).trace = (rotation U a b : ℂ) * 2 := by
  rw [coefficient,div_mul_cancel₀ _ (by norm_num)]

theorem orthogonal (U : Frame) : (rotation U)ᵀ * rotation U = 1 := by
  have hp (a b : Fin 3) : (axis U a * axis U b).trace = if a=b then 2 else 0 := by
    rw [axis,axis,←mul_assoc,←mul_assoc,mul_assoc (U.val*_), (Unitary.mem_iff.mp U.2).1,
      mul_one,trace_mul_comm,←mul_assoc,←mul_assoc,(Unitary.mem_iff.mp U.2).1,one_mul,pairing]
  ext a b
  have h := hp a b
  rw [show axis U a = _ from expansion U a,Matrix.sum_mul,trace_sum] at h
  simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,doubled,←mul_assoc,←Finset.sum_mul] at h
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [Matrix.mul_apply,Matrix.one_apply,Complex.ofReal_sum]
  simp only [Matrix.transpose_apply,Complex.ofReal_mul]
  rw [h]
  split <;> simp

theorem entry_bound (U : Frame) (a b : Fin 3) : |rotation U a b| ≤ 1 := by
  have h := congrArg (fun M : Axes => M b b) (orthogonal U)
  change ((rotation U)ᵀ*rotation U) b b = _ at h
  rw [Matrix.mul_apply] at h
  have hs := single_le_sum (f:=fun i => rotation U i b * rotation U i b)
    (fun i _ => mul_self_nonneg _) (mem_univ a)
  have hsq : rotation U a b * rotation U a b ≤ 1 :=
    hs.trans_eq (h.trans (Matrix.one_apply_eq _))
  nlinarith only [hsq,sq_abs (rotation U a b),abs_nonneg (rotation U a b)]

private theorem twirl (U : Spin) :
    ∑ a, (U - finiteQubitPauli a * U * finiteQubitPauli a) =
      (4:ℂ) • (U - (U.trace/2) • (1:Spin)) := by
  rw [Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finiteQubitPauli,Matrix.mul_apply,
      Matrix.trace,smul_eq_mul] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

private theorem commute_bound {U : Frame} {d : ℝ}
    (h : ∀ i j, |(rotation U - 1) i j| ≤ d) (b : Fin 3) :
    ‖U.val - finiteQubitPauli b * U.val * finiteQubitPauli b‖ ≤ 3*d := by
  let P := finiteQubitPauli b
  have hu : ‖U.val‖=1 := CStarRing.norm_of_mem_unitary U.2
  have hp : ‖P‖=1 := CStarRing.norm_of_mem_unitary (pauli_unitary b)
  have he : U.val - P*U.val*P = (axis U b - P)*(U.val*P) := by
    change _ = (U.val*P*star U.val-P)*(U.val*P)
    rw [sub_mul,←mul_assoc,mul_assoc (U.val*P) (star _),(Unitary.mem_iff.mp U.2).1,
      mul_one,mul_assoc U.val P P,show P*P=1 from boolPauliOption_mul_self (some b),mul_one,mul_assoc]
  have hd : axis U b-P = ∑ a, (((rotation U - 1) a b:ℝ):ℂ) • finiteQubitPauli a := by
    rw [show axis U b = _ from expansion U b]
    simp only [Matrix.sub_apply,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]
    congr 1
    simp [Matrix.one_apply,P,ite_smul]
  rw [he,hd]
  refine (norm_mul_le _ _).trans ?_
  have hh : ‖U.val*P‖ ≤ 1 := (norm_mul_le _ _).trans_eq (by rw [hu,hp,mul_one])
  apply (mul_le_of_le_one_right (norm_nonneg _) hh).trans
  apply (norm_sum_le _ _).trans
  have hb (a) : ‖(((rotation U - 1) a b:ℝ):ℂ) • finiteQubitPauli a‖ ≤ d := by
    rw [norm_smul,CStarRing.norm_of_mem_unitary (pauli_unitary a),
      Complex.norm_real,Real.norm_eq_abs,mul_one]
    exact h a b
  simpa using sum_le_sum (s:=univ) (fun a _ => hb a)

/-- Use the phase of the normalized trace, including at trace zero. -/
def center (U : Frame) := ray (U.val.trace/2)

theorem center_norm (U : Frame) : ‖center U‖ = 1 := ray_norm _

theorem center_bound {U : Frame} {d : ℝ} (h : ∀ i j, |(rotation U - 1) i j| ≤ d) :
    ‖U.val - center U • (1:Spin)‖ ≤ 5*d := by
  let c := U.val.trace/2
  have h₁ := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) fun a _ => commute_bound h a)
  rw [twirl,norm_smul,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  norm_num only [Complex.norm_ofNat,Nat.cast_ofNat] at h₁
  have h₂ := abs_norm_sub_norm_le U.val (c • (1:Spin))
  rw [CStarRing.norm_of_mem_unitary U.2,norm_smul,norm_one,mul_one] at h₂
  have h₃ : ‖c-center U‖ = |1-‖c‖| := by
    have he : (‖c‖:ℂ)*center U = c := ray_repr c
    conv_lhs => rw [←he]
    rw [←sub_one_mul,norm_mul,center_norm,mul_one,←Complex.ofReal_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c • (1:Spin)) _).trans
  rw [←sub_smul,norm_smul,norm_one,mul_one,h₃]
  have hd : 0 ≤ d := (abs_nonneg _).trans (h 0 0)
  change 4 * ‖U.val - c • (1:Spin)‖ ≤ 3 * (3*d) at h₁
  linarith only [h₁,h₂,hd]

#print axioms center_bound
#print axioms orthogonal

end
end GaloisForLFunctions.HTGeometry.ProductFrames
