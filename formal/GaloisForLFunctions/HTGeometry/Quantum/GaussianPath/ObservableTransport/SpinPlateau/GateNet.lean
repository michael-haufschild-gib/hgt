import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.CircuitNet
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Entropy

/-! # Circuit entropy inside half the spectral sign dimension -/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ

/-- The factor of (n+1) saved in the per-gate resolution pays for the
choice of gate wires, leaving 32n bits per gate and n bits for the length. -/
theorem spin_net {n s : ℕ} (hn : 64≤n) (hs : s≤nearHilbertContinuousCircuitBudget n)
    (η : ℝ) (hη : 1/15≤η) :
    ∃ N : Finset (unitary (Reg n)),
      (∀ C : TwoQubitCircuit n, C.gateCount ≤ s → ∃ W∈N, ‖C.eval.val-W.val‖≤η) ∧
      (N.card:ℝ)≤(2:ℝ)^(n+32*n*s) := by
  let P := nearHilbertContinuousCircuitBudget n
  let D := 2^n
  have hbudget : 64*(n+1)*P≤D := Nat.mul_div_le _ _
  have hlarge : n+1≤P := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<64*(n+1))).mpr
    have h := ReturnExcursions.dimension_dominates_speed hn
    change (n+1)*(64*(n+1))≤2^n
    convert h using 1; ring
  have hbase : (n+1)*(1+60*s)≤D := calc
    _ ≤ (n+1)*(64*P) := Nat.mul_le_mul_left _ (by omega)
    _ = 64*(n+1)*P := by ring
    _ ≤ _ := hbudget
  have hb : ((n:ℝ)+1)*(1+60*(s:ℝ))≤(2:ℝ)^n := by exact_mod_cast hbase
  have he : 0<η := lt_of_lt_of_le (by norm_num) hη
  have hscale : 4*(s:ℝ)/η≤60*s := (div_le_iff₀ he).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) s)])
  have hc : ((n:ℝ)+1)^2*(1+4*(s:ℝ)/η)^32≤((2:ℝ)^n)^32 := by
    have hx : 1≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    calc
      _ ≤ ((n:ℝ)+1)^32*(1+60*(s:ℝ))^32 := mul_le_mul (pow_le_pow_right₀ hx (by decide : 2≤32))
        (pow_le_pow_left₀ (by positivity) (show 1+4*(s:ℝ)/η≤1+60*s by linarith only [hscale]) 32) (by positivity) (by positivity)
      _ = (((n:ℝ)+1)*(1+60*(s:ℝ)))^32 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _
  have hlen : s+1≤D := by
    have h2 := Nat.mul_le_mul_right P (show 2≤64*(n+1) by omega)
    omega
  obtain ⟨N,hN,hcard⟩ := SharpOccupation.exists_budget_net n s η he
  refine ⟨N,hN,hcard.trans ?_⟩
  calc
    _ ≤ (2:ℝ)^n*(((2:ℝ)^n)^32)^s := mul_le_mul (by exact_mod_cast hlen)
      (pow_le_pow_left₀ (by positivity) hc _) (by positivity) (by positivity)
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; congr 1; ring

/-- Even at the entire near-Hilbert budget the larger half of the
projective sign cube leaves at least 31 bits per available gate. -/
theorem spin_net_saving {n : ℕ} (hn : 64≤n) :
    let P := nearHilbertContinuousCircuitBudget n
    n+32*n*P+31*P≤2^n/2 := by
  intro P
  have hb : 64*(n+1)*P≤2^n := Nat.mul_div_le _ _
  have hP : n+1≤P := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<64*(n+1))).mpr
    convert ReturnExcursions.dimension_dominates_speed hn using 1; ring
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  nlinarith only [hb,hP]

#print axioms spin_net
#print axioms spin_net_saving
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
