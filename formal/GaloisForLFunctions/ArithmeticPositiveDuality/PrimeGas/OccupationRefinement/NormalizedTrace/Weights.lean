import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ThermalPhaseAttainment

/-! # Real Gibbs weights on the prime occupation basis -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

def boltzmann (r : ℝ) (n : ℕ+) := Real.exp (-r*energy n)

theorem boltzmann_pos (r : ℝ) (n : ℕ+) : 0 < boltzmann r n := Real.exp_pos _

theorem boltzmann_add (r u : ℝ) (n : ℕ+) :
    boltzmann (r+u) n = boltzmann r n * boltzmann u n := by
  simp only [boltzmann,neg_add,add_mul,Real.exp_add]

theorem boltzmann_power (r a : ℝ) (n : ℕ+) :
    (boltzmann r n)^a = boltzmann (r*a) n := by
  rw [boltzmann,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,boltzmann]
  congr 1
  ring

theorem boltzmann_antitone (n : ℕ+) : Antitone (fun r => boltzmann r n) := by
  have one : (1:ℝ) ≤ n.val := by exact_mod_cast n.property
  exact fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.log_nonneg one))

theorem boltzmann_at_one (n : ℕ+) : boltzmann 1 n = 1/(n.val:ℝ) := by
  rw [boltzmann,neg_one_mul,energy,Real.exp_neg,Real.exp_log (by exact_mod_cast n.pos),one_div]

/-- Real Gibbs weights are summable exactly above inverse temperature one. -/
theorem summable_boltzmann_iff (r : ℝ) : (Summable fun n : ℕ+ => boltzmann r n) ↔ 1<r := by
  have sq (n : ℕ+) : ‖heat ((r/2:ℝ):ℂ) n‖^2 = boltzmann r n := by
    rw [norm_heat,sq,←Real.exp_add,boltzmann,Complex.ofReal_re]
    congr 1
    ring
  have heatTest := summable_heat_sq_iff ((r/2:ℝ):ℂ)
  simp only [sq,Complex.ofReal_re] at heatTest
  exact heatTest.trans (by constructor <;> intro h <;> linarith only [h])

theorem tsum_boltzmann {r : ℝ} (hr : 1<r) : ((∑' n : ℕ+, boltzmann r n : ℝ):ℂ) = riemannZeta (r:ℂ) :=
  thermalWeight_partition ⟨r,hr⟩

#print axioms summable_boltzmann_iff
#print axioms tsum_boltzmann

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
