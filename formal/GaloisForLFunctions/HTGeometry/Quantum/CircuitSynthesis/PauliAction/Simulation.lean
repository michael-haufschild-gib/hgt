import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Compile
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Counting

/-! # Gate simulation of bounded-action paths

The cost of a two-site Pauli rotation is its absolute angle.
Each additional occupied site multiplies the rate by the support
penalty. One universal choice gives subexponential gate overhead
and exponentially small operator error. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
variable {K : ℕ} {A ε : ℝ} {X : Reg K}

/-- Closed control endpoints at projective operator error ε and
normalized action at most A. -/
def Affordable (X : Reg K) (A ε : ℝ) := Reaches (penalty K) (A*penalty K^2) X ε

theorem penalty_ge (K : ℕ) : 1 ≤ penalty K := one_le_pow₀ (by norm_num)

theorem overhead_ge (K : ℕ) : 1 ≤ overhead K := one_le_pow₀ (by norm_num)

private theorem segment_count (hA : 0 ≤ A) (K : ℕ) :
    ((⌊128*(A*penalty K^2)⌋₊:ℕ):ℝ)+1 ≤ (A+1)*2^(23*scale K) := by
  have hp := penalty_ge K
  have ht := Nat.floor_le (by positivity : 0 ≤ 128*(A*penalty K^2))
  have h₁ : 1 ≤ 128 * penalty K^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)
  have hc : 128 * penalty K^2 ≤ 2^(23*scale K) := by
    have hs := scale_pos K
    rw [penalty,←pow_mul,show (128:ℝ)=2^7 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (add_nonneg hA zero_le_one))
  linarith only [ht,h₁]

private theorem precision (hk : 2 ≤ K) (hs : 23*scale K ≤ K)
    (hA : 0 ≤ A) (hb : A ≤ 2^(3*K)) :
    (((⌊128*(A*penalty K^2)⌋₊:ℕ):ℝ)+1)/penalty K^cutoff K < 1/2^(2*K) := by
  rw [tail_scale,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have ha : A+1 ≤ 2^(3*K+1) := by
    rw [pow_succ]
    linarith only [hb,one_le_pow₀ (n:=3*K) (by norm_num : 1 ≤ (2:ℝ))]
  have hc := (segment_count hA K).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [←pow_add,←pow_add]
  have hh := rounds_large K
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The number of original pulses is immaterial. -/
theorem simulate (hk : 2 ≤ K) (hs : 23*scale K ≤ K) (hA : 0 ≤ A)
    (hb : A ≤ 2^(3*K)) (h : Affordable X A ε) :
    ∃ s : ℕ, (s:ℝ) ≤ (A+1)*overhead K ∧
      HasProjectiveCircuitApproximation K (ε+1/2^(2*K)) s X := by
  let m := ⌊128*(A*penalty K^2)⌋₊
  have hm : 128*(A*penalty K^2) ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
  refine ⟨_,?_,Reaches.compile hk (penalty_ge K) _ _ (tail_scale K).le h m hm
    (precision hk hs hA hb)⟩
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hp : ((rounds K * sweepCost K (cutoff K):ℕ):ℝ) ≤ 2^(12*scale K) := by
    exact_mod_cast price_bound (by omega : 1 ≤ K)
  apply (mul_le_mul (segment_count hA K) hp (by positivity) (by positivity)).trans
  rw [mul_assoc,←pow_add,overhead]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

#print axioms simulate

end
end GaloisForLFunctions.HTGeometry.PauliAction
