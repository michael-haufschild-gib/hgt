import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.SineArc
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.DilutedPulses

/-! # Rounding a localized mean by two weighted Pauli pulses -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
open private mean_add from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UnitaryChannel
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance weightedCircuitAlgebra (K : ℕ) : CStarAlgebra (Reg K) where

private theorem split_pulses {K : ℕ} {X : Type} [Fintype X] [Nonempty X]
    (B : X → Reg K) :
    let A := matrixMean fun x => pulseWeight (B x) • traceSkew (B x)
    let G := matrixMean fun x => centeredPulse (B x)
    ∃ v : ℂ, ‖v‖=1 ∧ exp G=v • (exp A*exp A) := by
  intro A G
  let c := (Fintype.card X:ℝ)⁻¹*(∑ x, phaseSlope (B x))
  let z := (c:ℂ)*Complex.I
  have hscalar : matrixMean (fun x => ((phaseSlope (B x):ℂ)*Complex.I) • (1:Reg K))=z • 1 := by
    simp only [matrixMean,←Finset.sum_smul,←Finset.sum_mul,←Complex.ofReal_sum,←Complex.coe_smul,
      smul_smul,z,c,Complex.ofReal_mul,mul_assoc]
  have h2 x : (2*pulseWeight (B x)) • traceSkew (B x)=
      pulseWeight (B x) • traceSkew (B x)+pulseWeight (B x) • traceSkew (B x) := by
    rw [two_mul,add_smul]
  have hsplit : G=z • 1+(A+A) := by
    simp only [G,centeredPulse,mean_add,hscalar,h2,A,add_comm (z • (1:Reg K))]
  have hcomm : Commute (z • (1:Reg K)) (A+A) := by
    change (z • (1:Reg K))*(A+A)=(A+A)*(z • (1:Reg K))
    rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  refine ⟨Complex.exp z,Complex.norm_exp_ofReal_mul_I c,?_⟩
  rw [hsplit,Matrix.exp_add_of_commute _ _ hcomm,exp_complex_smul_one_matrix,
    Matrix.smul_mul,one_mul,Matrix.exp_add_of_commute _ _ (Commute.refl A)]

/-- A mean of short circuits supported near the identity determines a
single circuit at one tenth accuracy when its short-arc target is within
0.051 of the mean. The gate bound is independent of the sample count. -/
theorem round_localized_mean {K s : ℕ} (hK : 2≤K) {X : Type} [Fintype X] [Nonempty X]
    (B : X → unitary (Reg K)) (hB : ∀ x, (B x).val∈phaseCircuitMatrixImageAtMost K s)
    (hloc : ∀ x, ‖(B x).val-1‖≤2/3) (W : unitary (Reg K)) (hW : ‖W.val-1‖≤1/5)
    (he : ‖matrixMean (fun x => (B x).val)-W.val‖≤51/1000) :
    let p := 4*(K+1)*50000^3*(s+2*K+1)
    HasProjectiveCircuitApproximation K (1/10) (p+p) W.val := by
  intro p
  choose z hz C hc hphase using fun x => mem_phaseCircuitMatrixImageAtMost_iff.mp (hB x)
  let w x := pulseWeight (B x).val
  let A : Reg K := matrixMean fun x => w x • traceSkew (B x).val
  let G : Reg K := matrixMean fun x => centeredPulse (B x).val
  have htr x : traceSkew (B x).val=traceSkew (C x).eval.val := by
    rw [hphase x,traceSkew_phase (hz x)]
  have hA : A∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun x _ => skewAdjoint.smul_mem (w x) (traceSkew_mem _)))
  have hG : G∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun x _ => centeredPulse_mem _))
  have hfit := diluted_pulse hK C hc w (fun x => (pulse_factors (B x).val (hloc x)).2.2)
    (by norm_num : (0:ℝ)<1/100000) 50000 (by norm_num)
  simp_rw [←htr] at hfit
  have hfit' : HasProjectiveCircuitApproximation K (1/100000+30/50000) p (exp A) := hfit
  letI : NormedAlgebra ℚ (Reg K) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hAA := LocalPatches.approx_product (exp_mem_unitary_of_mem_skewAdjoint hA) hfit' hfit'
  obtain ⟨v,hv,hvG⟩ := split_pulses (fun x => (B x).val)
  obtain ⟨u,hu,D,hD,hfitD⟩ := hAA
  have hexp := exp_skewAdjoint_sub_exp_skewAdjoint_norm_le (linearSkew W.val) G (linearSkew_mem _) hG 1
  simp only [one_smul,abs_one,one_mul,norm_sub_rev (linearSkew W.val) G] at hexp
  have hgen := weighted_generator B hloc W
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hW 2
  have hnear := norm_sub_le_norm_sub_add_norm_sub W.val (exp (linearSkew W.val)) (exp G)
  have hlog := short_arc_linear W hW
  refine ⟨v*u,by rw [norm_mul,hv,hu,one_mul],D,hD,?_⟩
  have hfinal := norm_sub_le_norm_sub_add_norm_sub W.val (exp G) ((v*u) • D.eval.val)
  change exp G=v • (exp A*exp A) at hvG
  have hlast : ‖exp G-(v*u) • D.eval.val‖≤(1/100000+30/50000)+(1/100000+30/50000) := by
    rw [hvG,←smul_smul,←smul_sub,norm_smul,hv,one_mul]
    exact hfitD
  change ‖G-linearSkew W.val‖≤_ at hgen
  linarith only [hfinal,hnear,hlog,hexp,hgen,hsq,he,hlast]

#print axioms round_localized_mean
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
