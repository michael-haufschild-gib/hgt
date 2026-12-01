import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Synthesis

/-! # Joint sampling of a circuit and a Pauli commutator -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures
open Sampling
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Words (K : ℕ) := Fin K → Option (Fin 3)
variable {K : ℕ} {X : Type*} [Fintype X] [Nonempty X]

private theorem product_mean {Y : Type*} [Fintype Y] (A : X → Y → Reg K) :
    matrixMean (fun p : X × Y => A p.1 p.2)=matrixMean (fun x => matrixMean (A x)) := by
  simp only [matrixMean,Fintype.sum_prod_type,←smul_sum,smul_smul,Fintype.card_prod,Nat.cast_mul,
    mul_inv]

private theorem imag_mean {Z : Type*} [Fintype Z] (A : Z → Reg K) :
    matrixMean (fun j => Complex.I • A j)=Complex.I • matrixMean A := by
  simp only [matrixMean,←smul_sum,smul_comm (Fintype.card Z:ℝ)⁻¹ Complex.I]

/-- Sample the circuit and Pauli indices together. The list length
depends on the register size and accuracy, independently of the
number of unitaries in the original mean. -/
theorem joint_sample (U : X → unitary (Reg K)) (m : ℕ) (hm : 0 < m) :
    let A (v : X × Words K) := pauliBracket (U v.1).val v.2
    ∃ a : Fin ((K+1)*m^2) → X × Words K,
      ‖matrixMean (A ∘ a)-matrixMean (fun x => traceSkew (U x).val)‖ ≤ 16/(m:ℝ) := by
  intro A
  let B (p : X × Words K) := Complex.I • A p
  have hB (p) : (B p).IsHermitian := by
    change star (Complex.I • pauliBracket (U p.1).val p.2)=_
    rw [star_smul,pauli_bracket_skew,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
  have hn (p) : ‖B p‖≤2 := by
    simpa only [B,A,norm_smul,Complex.norm_I,one_mul] using pauli_bracket_norm (U p.1) p.2
  have hd : Fintype.card (Fin K → Bool)≤2^(2*(K+1)) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a,ha⟩ := empirical_mean B hB (by norm_num) hn m (K+1) hm (by omega) hd
  have hc : Fintype.card (Words K)=4^K := by simp [Words]
  have hrow (x : X) : matrixMean (pauliBracket (U x).val)=traceSkew (U x).val := by
    simp only [matrixMean,hc,Nat.cast_pow,Nat.cast_ofNat,←Complex.coe_smul,
      Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat,traceSkew]
    exact mean_pauli_bracket _
  have hmean : matrixMean A=matrixMean (fun x => traceSkew (U x).val) := by
    rw [show matrixMean A=_ from product_mean (fun x j => pauliBracket (U x).val j)]
    simp_rw [hrow]
  change ‖matrixMean (fun i => Complex.I • (A ∘ a) i)-matrixMean (fun p => Complex.I • A p)‖≤_ at ha
  rw [imag_mean,imag_mean,←smul_sub,norm_smul,Complex.norm_I,one_mul,hmean] at ha
  exact ⟨a,ha.trans_eq (by ring)⟩

#print axioms joint_sample
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures
