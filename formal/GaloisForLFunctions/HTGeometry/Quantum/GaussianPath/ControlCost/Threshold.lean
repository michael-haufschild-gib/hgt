import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Simulation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.GaussianRate

/-! # An action threshold at the Hilbert dimension exponent

The simulation fits a budget of vanishing relative entropy. The
cost threshold loses a sublinear number of bits compared to 2^K. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open SharpOccupation
variable {K : ℕ}

def threshold (K : ℕ) : ℝ := (2:ℝ)^K/2^(50*scale K)

def quota (K : ℕ) : ℕ := 2^K/(128*(K+1)^2)

theorem threshold_pos (K : ℕ) : 0 < threshold K := by unfold threshold; positivity

theorem threshold_rate (q : ℕ) :
    ∀ᶠ K : ℕ in atTop, (2:ℝ)^(q*K) ≤ threshold K^(q+1) := by
  filter_upwards [scale_sublinear (50*(q+1))] with K h
  rw [threshold,div_pow,le_div_iff₀ (by positivity),←pow_mul,←pow_mul,←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_right_comm 50,mul_add K,mul_one,mul_comm K q]
  exact Nat.add_le_add_left h _

theorem quota_bound (K : ℕ) : quota K * (128*(K+1)^2) ≤ 2^K :=
  Nat.div_mul_le_self _ _

theorem half_budget (K : ℕ) : quota K ≤ 2^K/(64*(K+1))/2 := by
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_left (by nlinarith only [Nat.zero_le K,sq_nonneg K]) (by positivity)

theorem quota_subcritical : subcriticalBudget quota := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  unfold subcriticalBudget
  apply squeeze_zero' (g := fun n : ℕ => 1/((n:ℝ)+1)+1/((n:ℝ)+1))
    (Eventually.of_forall fun K => by positivity) _ (by simpa using h.add h)
  filter_upwards [scale_sublinear 50] with K hK
  have h₁ : (quota K:ℝ)*((K:ℝ)+1)^2 ≤ 2^K := by
    have hb : quota K*(K+1)^2 ≤ 2^K :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 128)))
        (quota_bound K)
    exact_mod_cast hb
  have h₂ : ((K:ℝ)+1)^2 ≤ 2^K := by
    have hb : (K+1)^2 ≤ 2^K := by
      apply (Nat.pow_le_pow_left (bit_price K) 2).trans
      rw [←pow_mul]
      have := bits_le K
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hb
  rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁,h₂]

private theorem charge_bound (hs : 50*scale K ≤ K) :
    (threshold K+1)*overhead K*(128*((K:ℝ)+1)^2) ≤ 2^K := by
  have hp : 1 ≤ threshold K := (one_le_div (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) hs)
  have hc : (K:ℝ)+1 ≤ 2^scale K := by
    exact_mod_cast (bit_price K).trans (Nat.pow_le_pow_right (by norm_num) (bits_le K))
  have hb : 2 * overhead K * (128*((K:ℝ)+1)^2) ≤ 2^(50*scale K) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2)
        (by norm_num : (0:ℝ) ≤ 128)) (by unfold overhead; positivity : 0 ≤ 2*overhead K))
    rw [overhead,←pow_mul,show (128:ℝ)=2^7 by norm_num,←pow_add,←pow_succ',←pow_add]
    have := scale_pos K
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₀ := threshold_pos K
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hp] : threshold K+1 ≤ threshold K*2)
    (by unfold overhead; positivity)) (by positivity)).trans
  rw [mul_assoc (threshold K) 2,mul_assoc (threshold K)]
  exact (mul_le_mul_of_nonneg_left hb h₀.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem threshold_simulation (hk : 2 ≤ K) (hs : 50*scale K ≤ K) {A ε δ : ℝ}
    {X : Reg K} (ha : 0 ≤ A) (hb : A ≤ threshold K) (hd : ε+1/2^(2*K) ≤ δ)
    (h : Affordable X A ε) : HasProjectiveCircuitApproximation K δ (quota K) X := by
  have hc : A ≤ 2^(3*K) := hb.trans ((div_le_self (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨s,hcost,z,hz,C,hC,he⟩ := simulate hk (by omega) ha hc h
  refine ⟨z,hz,C,hC.trans ?_,he.trans hd⟩
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have h₁ := hcost.trans (mul_le_mul_of_nonneg_right (add_le_add_left hb _)
    (zero_le_one.trans (overhead_ge K)))
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (charge_bound hs)
  exact_mod_cast h₂

#print axioms threshold_rate
#print axioms quota_subcritical
#print axioms threshold_simulation

end
end GaloisForLFunctions.HTGeometry.PauliAction
