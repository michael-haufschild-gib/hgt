import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FieldCapture
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PositiveDensityBudget

/-! # A basis-uniform bound on the probability of a short physical circuit -/
open Filter MeasureTheory Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open SharpOccupation
noncomputable section

/-- At one eighth in projective operator norm twice the near-Hilbert scale
captures at most four to the minus Hilbert dimension in any basis. -/
theorem eventually_frame_capacity :
    ∀ᶠ K : ℕ in atTop, frameCapacity K (2^K/(32*(K+1))) (1/8) ≤
      ENNReal.ofReal ((1/4:ℝ)^(2^K:ℕ)) := by
  have hlog : Real.log (1/16)+32*Real.log 2/32<Real.log (1/4) := by
    rw [show (1/16:ℝ)=((2:ℝ)^4)⁻¹ by norm_num,show (1/4:ℝ)=((2:ℝ)^2)⁻¹ by norm_num,
      Real.log_inv,Real.log_inv,Real.log_pow,Real.log_pow]
    linarith only [Real.log_pos (by norm_num : (1:ℝ)<2)]
  let m := 512
  have hm : 0 < m := by decide
  have hprice : (1/8:ℝ)+1/32+2*Real.pi/m ≤ zeroGateArcTolerance (1/16) := by
    have hh := three_mul_le_arcTolerance (by norm_num : (0:ℝ)≤1/16) (by norm_num)
    dsimp only [m,Nat.cast_ofNat]
    linarith only [hh,Real.pi_lt_four]
  filter_upwards [positive_budget_exponent 32 (by decide) (1/32) (1/16) (1/4) (by norm_num) (by norm_num)
    (by norm_num) hlog,eventually_ge_atTop m] with K hexp hK
  let D := 2^K
  let s := 2^K/(32*(K+1))
  let E := ((s:ℝ)+1)*(((K+1:ℝ)^2)*(1+4*(s:ℝ)/(1/32))^32)^s
  have hD : 0<D := Nat.two_pow_pos K
  have hmy : (m:ℝ)*(1/16:ℝ)^D ≤ zeroGateArcDensity D (1/16) := by
    have hmD : (m:ℝ)≤D := by exact_mod_cast hK.trans (Nat.lt_two_pow_self (n:=K)).le
    exact mul_le_mul hmD (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/16) (by norm_num)
      (Nat.sub_le D 1)) (by positivity) (Nat.cast_nonneg _)
  apply iSup_le
  intro e
  apply iSup_le
  intro V
  rw [←ENNReal.ofReal_toReal (measure_ne_top volume _)]
  apply ENNReal.ofReal_le_ofReal
  have h := UnitaryBalls.circuit_volume_bound e V s m hm (by norm_num : (0:ℝ)<1/32)
    (show (1/16:ℝ)∈Ico 0 1 from ⟨by norm_num,by norm_num⟩) hprice
  change _≤(m:ℝ)*E*(1/16:ℝ)^D at h
  change E*zeroGateArcDensity D (1/16)<(1/4:ℝ)^D at hexp
  refine h.trans ((le_of_eq (by ring : (m:ℝ)*E*(1/16:ℝ)^D=E*((m:ℝ)*(1/16:ℝ)^D))).trans ?_)
  exact (mul_le_mul_of_nonneg_left hmy (by dsimp only [E]; positivity)).trans hexp.le

#print axioms eventually_frame_capacity
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
