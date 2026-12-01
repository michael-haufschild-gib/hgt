import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.JointSample

/-! # A single circuit for a mean of trace-weighted generators -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures
open Sampling
open private product_circuit from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.UniformGateCap
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where

/-- The exponential of the average trace skew part of any finite
family of s-gate circuits has one physical implementation. Its cost
is independent of the cardinality of the family. -/
theorem physical_mixture {K s : ℕ} (hK : 2≤K) {X : Type*} [Fintype X] [Nonempty X]
    (C : X → TwoQubitCircuit K) (hc : ∀ x, (C x).gateCount ≤ s)
    (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    HasProjectiveCircuitApproximation K (30/(m:ℝ)) (4*(K+1)*m^3*(s+2*K+1))
      (exp (t • matrixMean (fun x => traceSkew (C x).eval.val))) := by
  let N := (K+1)*m^2
  have hN : m^2≤N := by dsimp only [N]; rw [Nat.add_mul,one_mul]; omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hNp : (0:ℝ)<N := by dsimp only [N]; positivity
  let b := Real.sqrt (t/(m*N))
  have hb : 0≤b := Real.sqrt_nonneg _
  have hb' : b≤1 := Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr
    (ht'.trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (by exact_mod_cast (show 0<N by dsimp only [N]; positivity)))))
  obtain ⟨a,ha⟩ := joint_sample (fun x => (C x).eval) m hm
  let A (i : Fin N) := pauliBracket (C (a i).1).eval.val (a i).2
  have hA (i) : A i∈skewAdjoint (Reg K) := (skewAdjoint.mem_iff).mpr (pauli_bracket_skew _ _)
  have hn (i) : ‖A i‖≤2 := pauli_bracket_norm _ _
  choose B hB hfit using fun i : Fin N => bracket_circuit hK (C (a i).1) (a i).2 hb hb'
  let Y (i : Fin N) := (B i).eval.val
  have hstep := sweep_error N m hm hN A Y hA hn (fun i => (B i).eval.2) ht ht' hfit
  let Z := matrixMean (fun x => traceSkew (C x).eval.val)
  have hZ : Z∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun x _ => traceSkew_mem _))
  have hmean : matrixMean A∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun i _ => hA i))
  have hs : ‖matrixMean A-Z‖≤16/(m:ℝ) := ha
  have hdist := exp_skewAdjoint_sub_exp_skewAdjoint_norm_le (matrixMean A) Z hmean hZ t
  rw [abs_of_nonneg ht] at hdist
  have hpower : ‖(List.ofFn Y).prod^m-exp (t • Z)‖≤30/(m:ℝ) := by
    have hstep' : ‖(List.ofFn Y).prod^m-exp (t • matrixMean A)‖≤14/(m:ℝ) := by
      simpa only [matrixMean,Fintype.card_fin] using hstep
    apply (norm_sub_le_norm_sub_add_norm_sub _ (exp (t • matrixMean A)) _).trans
    have hbnd := mul_le_mul ht' hs (norm_nonneg _) zero_le_one
    exact (add_le_add hstep' (hdist.trans hbnd)).trans_eq (by ring)
  have hgate (y) (hy : y∈List.ofFn Y) :
      ∃ z : ℂ, ‖z‖=1 ∧ ∃ D : TwoQubitCircuit K, D.gateCount≤4*(s+2*K+1) ∧ y=z • D.eval.val := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨1,norm_one,B i,(hB i).trans (by gcongr; exact hc _),(one_smul _ _).symm⟩
  obtain ⟨z,hz,D,hD,he⟩ := product_circuit (List.ofFn Y) hgate
  refine ⟨z^m,by rw [norm_pow,hz,one_pow],D.pow m,?_,?_⟩
  · rw [TwoQubitCircuit.pow_gateCount]
    rw [List.length_ofFn] at hD
    exact (Nat.mul_le_mul_left m hD).trans_eq (by dsimp only [N]; ring)
  · rw [TwoQubitCircuit.pow_eval_coe,norm_sub_rev,←smul_pow,←he]
    exact hpower

#print axioms physical_mixture
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures
