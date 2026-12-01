import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Circuit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.TraceMean
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.ShortArc
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralTorusContinuousCircuitHardnessLaw

/-! # Rounding a mean of phased circuits on the original register -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where

/-- A unitary close to identity and within e of a mean of phased s-gate
circuits has a single ancilla-free circuit with error 0.015+4e+30/m. -/
theorem round_mean {K s : ℕ} (hK : 2≤K) {X : Type*} [Fintype X] [Nonempty X]
    (B : X → unitary (Reg K)) (hB : ∀ x, (B x).val∈phaseCircuitMatrixImageAtMost K s)
    (W : unitary (Reg K)) (hW : ‖W.val-1‖≤1/5) (m : ℕ) (hm : 0 < m) :
    HasProjectiveCircuitApproximation K
      (3/200+4*‖matrixMean (fun x => (B x).val)-W.val‖+30/(m:ℝ))
      (4*(K+1)*m^3*(s+2*K+1)) W.val := by
  choose z hz C hc hphase using fun x => mem_phaseCircuitMatrixImageAtMost_iff.mp (hB x)
  let A := matrixMean (fun x => traceSkew (B x).val)
  have hA : A∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun x _ => traceSkew_mem _))
  have htr : ∀ x, traceSkew (B x).val=traceSkew (C x).eval.val := by
    intro x
    rw [hphase x,traceSkew_phase (hz x)]
  have hd := exp_skewAdjoint_sub_exp_skewAdjoint_norm_le A (traceSkew W.val) hA (traceSkew_mem _) (1/2)
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hd
  have hfit := physical_mixture hK C hc m hm (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
  simp_rw [←htr] at hfit
  obtain ⟨w,hw,D,hD,he⟩ := hfit
  change ‖exp ((1/2:ℝ) • A)-w • D.eval.val‖≤_ at he
  obtain ⟨v,hv,ha⟩ := short_arc_round W hW
  refine ⟨v*w,by rw [norm_mul,hv,hw,one_mul],D,hD,?_⟩
  rw [←smul_smul]
  have hf : ‖v • exp ((1/2:ℝ) • traceSkew W.val)-v • w • D.eval.val‖≤
      4*‖matrixMean (fun x => (B x).val)-W.val‖+30/(m:ℝ) := by
    rw [←smul_sub,norm_smul,hv,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (exp ((1/2:ℝ) • A)) _).trans
    rw [norm_sub_rev _ (exp ((1/2:ℝ) • A))]
    have hh := trace_mean B W
    change ‖A-traceSkew W.val‖≤_ at hh
    linarith only [he,hd,hh]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (v • exp ((1/2:ℝ) • traceSkew W.val)) _).trans
  linarith only [ha,hf]

#print axioms round_mean
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
