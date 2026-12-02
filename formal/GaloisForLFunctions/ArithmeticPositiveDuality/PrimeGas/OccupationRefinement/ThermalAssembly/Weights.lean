import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Energy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights

/-! # Gibbs weights for two independently prepared gas samples -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open ModeCapacities ParticleAssembly NormalizedTrace

/-- The labels of the two samples remain available when preparing either measurement. -/
inductive Protocol where
  | joined
  | separate

def oneSample (β : ℝ) (s : ℂ) (t : Duration) (n : ℕ+) := boltzmann β n * survival s t n

def entry (β : ℝ) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) : ℝ :=
  match how with
  | .joined => oneSample β s t (d.1*d.2)
  | .separate => oneSample β s t d.1 * oneSample β s t d.2

theorem boltzmann_mul (β : ℝ) (m n : ℕ+) : boltzmann β (m*n) = boltzmann β m * boltzmann β n := by
  simp only [boltzmann,energy_mul,mul_add,Real.exp_add]

theorem boltzmann_unit (β : ℝ) : boltzmann β 1=1 := by
  change Real.exp (-β*Real.log ((1:ℕ+).val:ℝ))=1
  rw [show (1:ℕ+).val=1 from rfl,Nat.cast_one,Real.log_one,mul_zero,Real.exp_zero]

theorem entry_vacuum (β : ℝ) (s : ℂ) (t : Duration) (how : Protocol) (n : ℕ+) :
    entry β s t how (n,1)=oneSample β s t n := by
  cases how with
  | joined => simp only [entry,mul_one]
  | separate =>
    change _ * (boltzmann β 1*survival s t 1)=_
    rw [boltzmann_unit,survival_unit,mul_one,mul_one]

theorem entry_pos (β : ℝ) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) : 0<entry β s t how d := by
  have pos (n) : 0<oneSample β s t n := mul_pos (boltzmann_pos _ n) (survival_pos s t n)
  cases how with
  | joined => exact pos _
  | separate => exact mul_pos (pos _) (pos _)

theorem entry_le_gibbs (β : ℝ) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) :
    entry β s t how d ≤ boltzmann β d.1 * boltzmann β d.2 := by
  have le (n) : oneSample β s t n ≤ boltzmann β n :=
    mul_le_of_le_one_right (boltzmann_pos _ n).le (survival_le_one s t n)
  cases how with
  | joined => exact (le _).trans_eq (boltzmann_mul _ _ _)
  | separate => exact mul_le_mul (le _) (le _) (mul_pos (boltzmann_pos _ _) (survival_pos s t _)).le (boltzmann_pos _ _).le

theorem entry_le_one {β : ℝ} (hβ : 0≤β) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) :
    entry β s t how d ≤ 1 := by
  have bound (n) : boltzmann β n ≤ 1 := by
    have h : boltzmann β n ≤ boltzmann 0 n := boltzmann_antitone n hβ
    simpa only [boltzmann,neg_zero,zero_mul,Real.exp_zero] using h
  exact (entry_le_gibbs β s t how d).trans (mul_le_one₀ (bound _) (boltzmann_pos _ _).le (bound _))

theorem weighted_pair (β : ℝ) (s : ℂ) (t : Duration) (m n : ℕ+) :
    entry β s t .joined (m,n)=boltzmann β (m*n)*survival s t (m*n) ∧
    entry β s t .separate (m,n)=boltzmann β (m*n)*(survival s t m*survival s t n) := by
  refine ⟨rfl,?_⟩
  rw [entry,oneSample,oneSample,boltzmann_mul]
  ring

theorem one_on_line (β : ℝ) (s : ℂ) (h : s.re=1/2) (t : Duration) (n : ℕ+) :
    oneSample β s t n = boltzmann (β+t.val) n := by
  exact (congrArg (fun z : ℝ => boltzmann β n*z) (survival_on_line s h t n)).trans
    (boltzmann_add β t.val n).symm

theorem entry_on_line (β : ℝ) (s : ℂ) (h : s.re=1/2) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) :
    entry β s t how d = boltzmann (β+t.val) d.1 * boltzmann (β+t.val) d.2 := by
  cases how with
  | joined => exact (one_on_line β s h t _).trans (boltzmann_mul _ _ _)
  | separate => exact congrArg₂ (·*·) (one_on_line β s h t _) (one_on_line β s h t _)

#print axioms entry_on_line
#print axioms entry_le_one

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
