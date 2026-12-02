import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Effects
import GaloisForLFunctions.HTGeometry.LpDiagonalMultiplier

/-! # Both thermal effects are squared amplitudes of the measured no-emission branch -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open ModeCapacities ParticleAssembly ContinuousLinearMap
open NormalizedTime (calibrated)
open NormalizedTrace (boltzmann boltzmann_pos boltzmann_add)
open GaloisForLFunctions.HTGeometry.LpDiagonal (LpTwo)
open scoped ComplexConjugate

/-- Each ordered input keeps its label. Joining feeds its product occupation to the
one-gas apparatus; separate observation multiplies the two vacuum amplitudes. -/
def coefficient (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) : ℂ :=
  (boltzmann (β.val/2) (d.1*d.2) : ℝ) * (match how with
    | .joined => calibrated s t 1 (d.1*d.2)
    | .separate => calibrated s t 1 d.1 * calibrated s t 1 d.2)

theorem coefficient_sq (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) :
    ‖coefficient β s t how d‖^2 = entry β.val s t how d := by
  have half (n : ℕ+) : (boltzmann (β.val/2) n)^2=boltzmann β.val n := by rw [sq,←boltzmann_add,add_halves]
  obtain ⟨m,n⟩ := d
  obtain ⟨joint,apart⟩ := weighted_pair β.val s t m n
  cases how with
  | joined =>
    rw [joint]
    simp only [coefficient,survival,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (boltzmann_pos _ _).le,half]
  | separate =>
    rw [apart]
    simp only [coefficient,survival,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (boltzmann_pos _ _).le,half]

private theorem bounded (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) :
    ‖coefficient β s t how d‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mp
      ((coefficient_sq β s t how d).le.trans (entry_le_one β.property s t how d))

def vacuum (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) :
    LpTwo (ℕ+ × ℕ+) →L[ℂ] LpTwo (ℕ+ × ℕ+) :=
  lpDiagonalCLM (coefficient β s t how) zero_le_one (bounded β s t how)

theorem vacuum_effect (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) :
    (vacuum β s t how).adjoint ∘L vacuum β s t how = effect β s t how := by
  let K := coefficient β s t how
  have conjugateBound (d) : ‖conj (K d)‖≤1 := by simpa only [Complex.norm_conj] using bounded β s t how d
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [comp_apply,adjoint_inner_right]
  refine (lpDiagonalCLM_inner K zero_le_one (bounded β s t how) zero_le_one conjugateBound g (vacuum β s t how f)).trans ?_
  apply congrArg (inner ℂ g)
  apply lp.ext
  funext d
  change conj (K d)*(K d*f d) = (entry β.val s t how d:ℂ)*f d
  rw [←mul_assoc,mul_comm (conj (K d)) (K d),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact congrArg (fun z : ℝ => (z:ℂ)*f d) (coefficient_sq β s t how d)

#print axioms coefficient_sq
#print axioms vacuum_effect

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
