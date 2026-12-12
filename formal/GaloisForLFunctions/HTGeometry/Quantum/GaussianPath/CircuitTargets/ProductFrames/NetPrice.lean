import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Entropy
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation

/-! # Two ordinary circuit nets and one deletion mask

The two independent budgets buy ordinary operator nets. The cost of
all deletion masks is bounded by one bit per selected energy. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SharpOccupation SpectralJets.MomentResponse.FiniteDates
variable {K s d : ℕ}

/-- A one percent net at the spectral section budget. -/
theorem small_net_aux {N : ℕ} (hn : 401 ≤ N) (hK : K ≤ N) (hd : d ≤ N) (hs : s ≤ allowance N d) :
    ∃ F : Finset (unitaryGroup (Fin K → Bool) ℂ),
      (∀ C : TwoQubitCircuit K, C.gateCount ≤ s → ∃ W ∈ F,
        ‖(C.eval : Register K) - (W : Register K)‖ ≤ 1/100) ∧
      (F.card:ℝ) ≤ (2:ℝ)^(d/32) := by
  obtain ⟨F,hF,hcard⟩ := exists_budget_net K s (1/100) (by norm_num)
  refine ⟨F,hF,hcard.trans ?_⟩
  let L := Nat.log 2 N+1
  have hcost : 4096*L*s ≤ d :=
    (Nat.mul_le_mul_left _ hs).trans (Nat.mul_div_le _ _)
  have hl : 1 ≤ L := Nat.succ_pos _
  have hs' := Nat.le_mul_of_pos_left s hl
  rw [mul_assoc] at hcost
  have ht : (s:ℝ) ≤ N := by exact_mod_cast (by omega : s ≤ N)
  have hk : 401 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn' : (N:ℝ)+1 ≤ 2^L := by exact_mod_cast
    (show N+1 ≤ 2^L from Nat.lt_pow_succ_log_self (by norm_num : 1<2) N)
  have hk' : (K:ℝ)+1 ≤ 2^L := (add_le_add_left (Nat.cast_le.mpr hK) _).trans hn'
  have ha : (s:ℝ)+1 ≤ 2^s := by exact_mod_cast (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
  have hb : 1+4*(s:ℝ)/(1/100) ≤ ((2:ℝ)^L)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hn' 2)
    nlinarith only [ht,hk,mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α:=ℝ) N)]
  calc
    _ ≤ (2:ℝ)^s * ((2^L)^2 * ((2^L)^2)^32)^s := by gcongr
    _ ≤ (2:ℝ)^(d/32) := by
      rw [←pow_mul ((2:ℝ)^L) 2 32,←pow_add,←pow_mul ((2:ℝ)^L),←pow_mul,←pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      rw [show L*((2+2*32)*s)=66*(L*s) by ring]
      omega

theorem small_net (hK : 401 ≤ K) (hd : d ≤ K) (hs : s ≤ allowance K d) :
    ∃ F : Finset (unitaryGroup (Fin K → Bool) ℂ),
      (∀ C : TwoQubitCircuit K, C.gateCount ≤ s → ∃ W ∈ F,
        ‖(C.eval : Register K) - (W : Register K)‖ ≤ 1/100) ∧
      (F.card:ℝ) ≤ (2:ℝ)^(d/32) := small_net_aux hK le_rfl hd hs

theorem combined_price {C : ℕ} (h : 128*(C+1) ≤ d) :
    (C:ℝ) * ((2:ℝ)^(d/32)*2^(d/32)) * (2^d * (3/(3:ℝ)^(d-d/8-d/16))) ≤
      1/(2:ℝ)^(d/8) := by
  let n := d-d/8-d/16
  have hd : (2:ℝ)^(3*(n/2)) ≤ (3:ℝ)^n := by
    rw [pow_mul]
    have h₀ : (2:ℝ)^3 ≤ 3^2 := by norm_num
    exact (pow_le_pow_left₀ (by positivity) h₀ (n/2)).trans
      (by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hc : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ hd
  have h₀ : (3:ℝ) ≤ 2^2 := by norm_num
  apply le_trans (show (C:ℝ) * ((2:ℝ)^(d/32)*2^(d/32)) * (2^d * 3) * 2^(d/8) ≤
    (2:ℝ)^C * (2^(d/32)*2^(d/32)) * (2^d * 2^2) * 2^(d/8) by gcongr)
  simp only [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold n; omega)

#print axioms small_net
#print axioms combined_price

end
end GaloisForLFunctions.HTGeometry.ProductFrames
