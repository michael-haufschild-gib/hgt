import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Correction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Controls

/-! # Compiling arbitrary sequences of spin controls

Split by action, irrespective of the number and duration of pulses.
At a small enough action the weighted residual is inside the
convergence region of the rotation sweeps. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open DiagonalSynthesis
variable {K : ℕ} {r a : ℝ} {X : Reg K}

private theorem single (hk : 2 ≤ K) (hr : 1 ≤ r) (L N : ℕ)
    (hn : r^L ≤ 2^N) (h : Drive r X a) (ha : a ≤ 1/128) :
    ∃ W : Reg K, W ∈ unitary (Reg K) ∧ Realizes (N*sweepCost K L) W ∧
      ‖X-W‖ ≤ 1/r^L := by
  have hp := zero_lt_one.trans_le hr
  have hb := h.short hr (ha.trans (by norm_num))
  obtain ⟨W,hw,hs,he⟩ := refine_steps hk hr L N X h.unitary_mem hb (by linarith only [ha])
  refine ⟨W,hw,hs,he.trans ?_⟩
  have hx := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (h.nonneg hr))
    (pow_pos hp L) hn
  apply (add_le_add le_rfl hx).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [ha]) (by positivity)

/-- Linear in the number of action segments. Error and gate count
depend on support cutoff L and sweep count N. -/
theorem compile (hk : 2 ≤ K) (hr : 1 ≤ r) (L N : ℕ)
    (hn : r^L ≤ 2^N) (m : ℕ) (h : Drive r X a) (ha : 128*a ≤ (m:ℝ)+1) :
    ∃ W : Reg K, W ∈ unitary (Reg K) ∧ Realizes ((m+1)*(N*sweepCost K L)) W ∧
      ‖X-W‖ ≤ ((m:ℝ)+1)/r^L := by
  have hp := zero_lt_one.trans_le hr
  induction m generalizing X a with
  | zero =>
    rw [Nat.zero_add,one_mul,Nat.cast_zero,zero_add]
    rw [Nat.cast_zero] at ha
    exact single hk hr L N hn h (by linarith only [ha])
  | succ m ih =>
    rw [Nat.cast_succ] at ha
    let c := min a (1/128)
    have hc : 0 ≤ c := le_min (h.nonneg hr) (by norm_num)
    have hrest : 128*(a-c) ≤ (m:ℝ)+1 := by
      rcases le_total a (1/128) with h₀|h₀
      · rw [show c = a from min_eq_left h₀,sub_self,mul_zero]
        positivity
      · rw [show c = 1/128 from min_eq_right h₀]
        linarith only [ha]
    obtain ⟨U,V,hu,hv,he⟩ := h.split hc (min_le_left ..)
    obtain ⟨Y,hy,hY,h₁⟩ := single hk hr L N hn hu (min_le_right ..)
    obtain ⟨W,hw,hW,h₂⟩ := ih hv hrest
    refine ⟨Y*W,mul_mem hy hw,?_,?_⟩
    · rw [Nat.succ_mul (m+1),add_comm]
      exact hY.mul hW
    · rw [he,Nat.cast_succ]
      apply ((product_error hv.unitary_mem hy).trans (add_le_add h₁ h₂)).trans_eq
      ring

/-- Approximation by finite controls and their limits. A single
scalar phase is free. -/
def Reaches (r A : ℝ) (X : Reg K) (ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (Y : Reg K) (a : ℝ) (z : ℂ), Drive r Y a ∧ a ≤ A ∧
    ‖z‖=1 ∧ ‖X-z • Y‖ ≤ ε+η

theorem Reaches.compile (hk : 2 ≤ K) (hr : 1 ≤ r) (L N : ℕ) (hn : r^L ≤ 2^N)
    {A ε δ : ℝ} (h : Reaches r A X ε) (m : ℕ) (ha : 128*A ≤ (m:ℝ)+1)
    (hd : ((m:ℝ)+1)/r^L < δ) :
    HasProjectiveCircuitApproximation K (ε+δ) ((m+1)*(N*sweepCost K L)) X := by
  obtain ⟨Y,a,z,hy,ha',hz,he⟩ := h _ (sub_pos.mpr hd)
  obtain ⟨W,_,⟨w,hw,C,hc,hW⟩,herr⟩ := PauliAction.compile hk hr L N hn m hy
    ((mul_le_mul_of_nonneg_left ha' (by norm_num)).trans ha)
  refine ⟨z*w,by rw [norm_mul,hz,hw,mul_one],C,hc,?_⟩
  rw [←smul_smul,←hW]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z • Y) _).trans
  rw [←smul_sub,norm_smul,hz,one_mul]
  linarith only [he,herr]

#print axioms compile
#print axioms Reaches.compile

end
end GaloisForLFunctions.HTGeometry.PauliAction
