import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UnitaryChannel
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Synthesis

/-! # Stability of the trace generator for mixtures near a unitary -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
open private mean_right mean_left mean_const mean_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UnitaryChannel
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] {K : ℕ}
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Words (K : ℕ) := Fin K → Option (Fin 3)

private theorem bracket_mean (B : X → unitary (Reg K)) (W : unitary (Reg K)) (j : Words K) :
    ‖matrixMean (fun x => pauliBracket (B x).val j)-pauliBracket W.val j‖≤
      8*‖matrixMean (fun x => (B x).val)-W.val‖ := by
  let P : unitary (Reg K) := ⟨finitePauliMatrix j,finitePauliMatrix_mem_unitary _⟩
  let E := matrixMean (fun x => (B x).val*P.val*star (B x).val)-W.val*P.val*star W.val
  have he : matrixMean (fun x => pauliBracket (B x).val j)-pauliBracket W.val j=E*P.val-P.val*E := by
    simp only [pauliBracket,mean_sub,mean_right,mean_left,E,sub_mul,mul_sub,P]
    abel
  rw [he]
  have hh := mean_channel B W P
  change ‖E‖≤_ at hh
  have hn := norm_sub_le (E*P.val) (P.val*E)
  rw [CStarRing.norm_mul_mem_unitary _ P.2,CStarRing.norm_mem_unitary_mul _ P.2] at hn
  linarith only [hn,hh]

private theorem interchange {Y : Type*} [Fintype Y] (A : X → Y → Reg K) :
    matrixMean (fun x => matrixMean (A x))=matrixMean (fun y => matrixMean (fun x => A x y)) := by
  simp only [matrixMean,←smul_sum,smul_smul]
  rw [sum_comm,mul_comm]

private theorem pauli_mean (U : Reg K) : matrixMean (pauliBracket U)=traceSkew U := by
  have hc : Fintype.card (Words K)=4^K := by simp [Words]
  simp only [matrixMean,hc,Nat.cast_pow,Nat.cast_ofNat,←Complex.coe_smul,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_ofNat,traceSkew]
  exact mean_pauli_bracket U

/-- The projective trace-skew generator has a dimension-free linear
error when the mean operation is close to a unitary. -/
theorem trace_mean (B : X → unitary (Reg K)) (W : unitary (Reg K)) :
    ‖matrixMean (fun x => traceSkew (B x).val)-traceSkew W.val‖≤
      8*‖matrixMean (fun x => (B x).val)-W.val‖ := by
  let e := 8*‖matrixMean (fun x => (B x).val)-W.val‖
  let F (j : Words K) := matrixMean (fun x => pauliBracket (B x).val j)-pauliBracket W.val j
  have hF (j) : ‖F j‖≤e := bracket_mean B W j
  have he : matrixMean (fun x => traceSkew (B x).val)-traceSkew W.val=matrixMean F := by
    simp only [F,mean_sub,←pauli_mean]
    rw [interchange]
  rw [he]
  change ‖(Fintype.card (Words K):ℝ)⁻¹ • ∑ j, F j‖≤e
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hc : 0<(Fintype.card (Words K):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc _ ≤ (Fintype.card (Words K):ℝ)⁻¹*∑ _j : Words K, e :=
         mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => hF j)) (by positivity)
       _ = _ := by simp [nsmul_eq_mul,hc.ne']

/-- The generator is unchanged by a scalar phase on an individual sample. -/
theorem traceSkew_phase {z : ℂ} (hz : ‖z‖=1) (B : Reg K) : traceSkew (z • B)=traceSkew B := by
  have h : conj z*z=1 := by rw [Complex.conj_mul',hz]; norm_num
  have h' : z*conj z=1 := by rw [mul_comm,h]
  have cancel₁ (t : ℂ) : (conj z*t)*z=t := by rw [mul_right_comm,h,one_mul]
  have cancel₂ (t : ℂ) : (z*t)*conj z=t := by rw [mul_right_comm,h',one_mul]
  simp only [traceSkew,Matrix.trace_smul,smul_eq_mul,mul_div_assoc,map_mul,star_smul,
    Complex.star_def,smul_smul,cancel₁,cancel₂]

#print axioms trace_mean
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
