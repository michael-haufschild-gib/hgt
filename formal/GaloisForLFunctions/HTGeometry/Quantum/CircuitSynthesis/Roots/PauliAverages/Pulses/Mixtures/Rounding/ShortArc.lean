import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.PrincipalAngles
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.Scalar
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.TraceCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Synthesis

/-! # A single trace harmonic for a unitary within one fifth of the identity -/

open Matrix Finset Complex NormedSpace
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Interpolation
open private sine_cubic from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.Scalar
open private reading_eq from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.PairAverages
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where

private theorem small_angles (U : unitary (Matrix I I ℂ)) (hU : ‖U.val-1‖≤1/5) :
    ∃ V : unitary (Matrix I I ℂ), ∃ θ : I → ℝ, U.val=packet V θ ∧ ∀ i, |θ i|≤11/50 := by
  obtain ⟨V,θ,hV,hθ⟩ := Chords.principal_packet U (hU.trans (by norm_num))
  refine ⟨V,θ,hV,?_⟩
  have hone : inBasis V 1=1 := by rw [inBasis,mul_one,(Unitary.mem_iff.mp V.2).2]
  have hd : ‖U.val-1‖=‖fun i => phaseValue (θ i)-1‖ := by
    rw [hV,packet,←hone,inBasis_sub,inBasis,l2_opNorm_unitary_conj_eq V.2,←Matrix.diagonal_one,
      Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  intro i
  have hchord := (norm_le_pi_norm (fun j => phaseValue (θ j)-1) i).trans (hd ▸ hU)
  have hs := (Complex.abs_im_le_norm (phaseValue (θ i)-1)).trans hchord
  simp only [Complex.sub_im,Complex.one_im,sub_zero,phaseValue,Complex.exp_ofReal_mul_I_im] at hs
  have hc := (sine_cubic (θ i)).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hθ i) 3) (by norm_num))
  have ht := abs_sub_le (θ i) (Real.sin (θ i)) 0
  rw [sub_zero,sub_zero,abs_sub_comm (θ i)] at ht
  linarith only [ht,hc,hs]

private theorem one_angle (θ : I → ℝ) (h : ∀ i, |θ i|≤11/50) (i : I) :
    |(θ i-angleMean θ)-sineReading θ 1 i|≤3/200 := by
  have hc : 0<(Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh (j) : |(θ i-θ j)-Real.sin (θ i-θ j)|≤3/200 := by
    rw [abs_sub_comm]
    have ht : |θ i-θ j|≤|θ i|+|θ j| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (θ i) (-θ j)
    have hd := ht.trans (add_le_add (h i) (h j))
    exact (sine_cubic _).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 3) (by norm_num)).trans (by norm_num))
  rw [reading_eq]
  simp only [Nat.cast_one,one_mul,angleMean]
  have he : θ i-(∑ j, θ j)/(Fintype.card I:ℝ)-(∑ j, Real.sin (θ i-θ j))/(Fintype.card I:ℝ)=
      (∑ j, ((θ i-θ j)-Real.sin (θ i-θ j)))/(Fintype.card I:ℝ) := by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  rw [he,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hh j).trans_eq (by simp [mul_comm]))

/-- Exponentiating half the trace-weighted skew part implements the unitary
up to one global phase and a cubic error below 0.015. -/
theorem short_arc_round {K : ℕ} (W : unitary (Reg K)) (hW : ‖W.val-1‖≤1/5) :
    ∃ z : ℂ, ‖z‖=1 ∧ ‖W.val-z • exp ((1/2:ℝ) • traceSkew W.val)‖≤3/200 := by
  obtain ⟨V,θ,hθ,hw⟩ := small_angles W hW
  have he := trace_exponential V θ 1 (1/2)
  simp only [pow_one,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at he
  change exp ((1/2:ℝ) • traceSkew (packet V θ))=packet V _ at he
  refine ⟨phaseValue (angleMean θ),Complex.norm_exp_ofReal_mul_I _,?_⟩
  rw [hθ,he,←packet_shift]
  apply packet_distance _ _ _ (by norm_num)
  intro i
  convert one_angle θ hw i using 2 <;> ring

#print axioms short_arc_round
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
