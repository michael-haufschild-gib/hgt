import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Hard
import GaloisForLFunctions.HTGeometry.NearHilbertContinuousCircuitEntropyLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A common low tail for all frames and the scale of the exceptional maximum -/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
open SharpOccupation.UnitaryBalls
open private net_size from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Size
noncomputable section

variable {K d : ℕ}

private theorem small_mesh :
    (1/10:ℝ) + 1/400 + 2*Real.pi/(4096:ℕ) ≤ zeroGateArcTolerance (1/16) := by
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (1/16)/2)
    (by linarith only [hp])
  rw [show 2/Real.pi * (Real.pi * (1/16)/2) = 1/16 by field_simp] at h
  rw [zeroGateArcTolerance,Nat.cast_ofNat]
  linarith only [h,Real.pi_lt_four]

private theorem low_count (hK : 128 ≤ K) :
    entropy K (nearHilbertContinuousCircuitBudget K) ≤ (2:ℝ)^(2*2^K) := by
  let s := nearHilbertContinuousCircuitBudget K
  have hs : 64*(K+1)*s ≤ 2^K := Nat.mul_div_le _ _
  have hs' : s ≤ 2^(2*K) :=
    (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk : 16*K ≤ 2^K := by
    have h : K ≤ 2^(4+K/16) := by
      have h := Nat.lt_two_pow_self (n:=K/16)
      rw [pow_add]
      change K ≤ 16*2^(K/16)
      omega
    apply (Nat.mul_le_mul_left 16 h).trans
    change 2^4*2^(4+K/16) ≤ _
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  apply (net_size hK hs').trans
  exact pow_le_pow_right₀ (by norm_num) (by linarith only [hs,hk,hK,Nat.zero_le s])

/-- At the tenth, no basis can make the near-Hilbert budget
affordable on more than one part in four to the dimension. -/
theorem universal_tail (hK : 128 ≤ K) (e : Lab K ≃ Fin (d+1)) (V : unitaryGroup (Lab K) ℂ) :
    volume.real (projectiveContinuousCircuitCaptureTarget e V
      (nearHilbertContinuousCircuitBudget K) (1/10)) ≤ 1/(2:ℝ)^(2*2^K) := by
  let s := nearHilbertContinuousCircuitBudget K
  have h := circuit_volume_bound e V s 4096 (by norm_num)
    (by norm_num : (0:ℝ) < 1/400) (by constructor <;> norm_num : (1/16:ℝ) ∈ Ico 0 1) small_mesh
  rw [Nat.cast_ofNat] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (low_count hK)
    (by positivity : 0 ≤ (1/16:ℝ)^(2^K))).trans_eq
  rw [show (16:ℝ)=2^4 by norm_num,div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,
    div_eq_div_iff (by positivity) (by positivity),one_mul,←pow_add]
  exact congrArg (fun n : ℕ => (2:ℝ)^n) (by ring)

/-- A maximum above the packing price is quadratic in the register
dimension up to a cubic polynomial in the number of qubits. -/
theorem quadratic_scale (hK : 128 ≤ K) {m : ℕ} (hm : price K < m) :
    (2^K)^2 < 2^46*K^3*m := by
  have hk : 0 < K := by omega
  have hc : copies K ^ 2 < m*(4096*K) := (Nat.div_lt_iff_lt_mul (by positivity)).mp hm
  calc
    (2^K)^2 = 4*width K^2*copies K^2 := by rw [←flat_dimension hK]; ring
    _ < 4*width K^2*(m*(4096*K)) :=
      Nat.mul_lt_mul_of_pos_left hc (by unfold width; positivity)
    _ ≤ 4*(65536*K)^2*(m*(4096*K)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_upper hk) 2))
    _ = _ := by ring

#print axioms universal_tail
#print axioms quadratic_scale
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
