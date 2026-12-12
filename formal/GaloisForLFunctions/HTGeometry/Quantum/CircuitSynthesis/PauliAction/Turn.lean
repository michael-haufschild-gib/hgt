import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Exponential
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.PhaseCircuit

/-! # One Pauli rotation and its truncated circuit

Charge the absolute angle times the support penalty. Above the
cutoff the chosen circuit is empty, and its operator error is paid
from this charge with the penalty divided out. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open DiagonalSynthesis
variable {K : ℕ} {r : ℝ}

def linear (P : Label K) (x : ℝ) : Reg K := ((x:ℂ)*Complex.I) • finitePauliMatrix P

def turn (P : Label K) (x : ℝ) : Reg K := unitaryEvolution (finitePauliMatrix P) (-x)

def fee (r : ℝ) (P : Label K) (x : ℝ) : ℝ := |x| * r^pauliWeight P

def price (L : ℕ) (P : Label K) := if pauliWeight P ≤ L then 2*L+1 else 0

theorem linear_mass (r : ℝ) (P : Label K) (x : ℝ) :
    mass r (linear P x) = fee r P x := by
  rw [linear,mass_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mass_word,fee]

theorem turn_unitary (P : Label K) (x : ℝ) : turn P x ∈ unitary (Reg K) :=
  unitaryEvolution_mem_unitary (show IsSelfAdjoint (finitePauliMatrix P) from
    finitePauliMatrix_isHermitian P) _

theorem turn_exp (P : Label K) (x : ℝ) : turn P x = NormedSpace.exp (linear P x) := by
  rw [turn,unitaryEvolution,linear,neg_smul,neg_smul,smul_neg,neg_neg,←smul_assoc,Complex.real_smul]

theorem turn_size (hr : 1 ≤ r) (P : Label K) (x : ℝ) (hx : fee r P x ≤ 1/2) :
    mass r (turn P x - 1) ≤ 2*fee r P x := by
  rw [turn_exp,←linear_mass]
  exact exp_step hr _ ((linear_mass ..).le.trans hx)

theorem turn_error (hr : 1 ≤ r) (P : Label K) (x : ℝ) (hx : fee r P x ≤ 1/2) :
    mass r (turn P x - 1 - linear P x) ≤ 2*fee r P x ^ 2 := by
  rw [turn_exp,←linear_mass]
  exact second_order hr _ ((linear_mass ..).le.trans hx)

theorem trim_turn (hk : 2 ≤ K) (hr : 1 ≤ r) (P : Label K) (x : ℝ) (hx : fee r P x ≤ 1/2)
    (L : ℕ) : ∃ W : Reg K, W ∈ unitary (Reg K) ∧ Realizes (price L P) W ∧
      ‖turn P x-W‖ * r^L ≤ 2*fee r P x := by
  have hp := zero_lt_one.trans_le hr
  by_cases h : pauliWeight P ≤ L
  · obtain ⟨z,hz,C,hC,he⟩ := exists_projective_pauli_rotation_circuit hk P (-x)
    refine ⟨turn P x,turn_unitary ..,⟨z,hz,C,by rw [price,if_pos h]; omega,he⟩,?_⟩
    rw [sub_self,norm_zero,zero_mul,fee]
    positivity
  · refine ⟨1,one_mem _,by rw [price,if_neg h]; exact Realizes.one K,?_⟩
    have he := turn_size (r:=1) le_rfl P x (by
      simp only [fee,one_pow,mul_one]
      exact (le_mul_of_one_le_right (abs_nonneg x) (one_le_pow₀ hr)).trans hx)
    simp only [fee,one_pow,mul_one] at he
    apply (mul_le_mul_of_nonneg_right ((operator_le le_rfl _).trans he) (by positivity : 0 ≤ r^L)).trans
    rw [fee,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_of_not_ge h)) (by positivity)

#print axioms trim_turn
#print axioms turn_error

end
end GaloisForLFunctions.HTGeometry.PauliAction
