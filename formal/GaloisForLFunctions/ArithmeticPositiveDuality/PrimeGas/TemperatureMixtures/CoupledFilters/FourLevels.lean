import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # An exchange-symmetric family of four-level probability tables -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FourLevels

abbrev Index := Fin 4
abbrev Table := Index → Index → ℝ

/-- Coefficients of (x−1)(y−1)(x−y)². -/
def direction (i j : Index) : ℝ :=
  match i.val,j.val with
  | 0,2 | 2,0 | 1,2 | 2,1 | 1,3 | 3,1 => 1
  | 1,1 | 2,2 => -2
  | 0,3 | 3,0 => -1
  | _,_ => 0

def entry (t : ℝ) (i j : Index) := (1+t*direction i j)/16

theorem symmetric (t : ℝ) (i j : Index) : entry t i j = entry t j i := by
  have h : direction i j = direction j i := by fin_cases i <;> fin_cases j <;> rfl
  simp only [entry,h]

theorem nonnegative_iff (t : ℝ) :
    (∀ i j, 0 ≤ entry t i j) ↔ t ∈ Set.Icc (-1:ℝ) (1/2) := by
  constructor
  · intro h
    have a := h 0 2
    have b := h 1 1
    change 0 ≤ (1+t*1)/16 at a
    change 0 ≤ (1+t*(-2))/16 at b
    constructor <;> linarith only [a,b]
  · rintro ⟨lo,hi⟩ i j
    have cell : direction i j = -2 ∨ direction i j = -1 ∨ direction i j = 0 ∨ direction i j = 1 := by
      fin_cases i <;> fin_cases j <;> norm_num [direction]
    rcases cell with h | h | h | h <;> rw [entry,h] <;> linarith only [lo,hi]

theorem row_sum (t : ℝ) (i : Index) : ∑ j, entry t i j = 1/4 := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [entry,direction] <;> ring

theorem total (t : ℝ) : ∑ w : Index × Index, entry t w.1 w.2 = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Index, ∑ j : Index, entry t i j)=1
  simp_rw [row_sum]
  norm_num [Fin.sum_univ_four]

/-- Bivariate polynomial of the joint law, evaluated before restricting the two filters
to the same power. -/
def response (W : Table) (x y : ℝ) := ∑ i, ∑ j, W i j * x^i.val * y^j.val

def uniformMean (x : ℝ) := (1+x+x^2+x^3)/4

theorem response_eq (t x y : ℝ) :
    response (entry t) x y = uniformMean x*uniformMean y + t/16*((x-1)*(y-1)*(x-y)^2) := by
  norm_num [response,Fin.sum_univ_four,entry,direction,uniformMean]
  ring

/-- Equal powers and either marginal agree with independent uniform draws. -/
theorem diagonal (t x : ℝ) : response (entry t) x x = (uniformMean x)^2 := by
  rw [response_eq,sub_self]
  ring

theorem marginals (t x : ℝ) :
    response (entry t) x 1=uniformMean x ∧ response (entry t) 1 x=uniformMean x := by
  have unit : uniformMean 1=1 := by norm_num [uniformMean]
  simp [response_eq,unit]

/-- One additional reading with different powers on the two factors recovers the entire
perturbation parameter. -/
theorem asymmetric_injective {x y : ℝ} (hx : x≠1) (hy : y≠1) (hxy : x≠y) :
    Function.Injective (fun t => response (entry t) x y) := by
  intro a b h
  simp only [response_eq,add_right_inj] at h
  have nz := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy))
    (pow_ne_zero 2 (sub_ne_zero.mpr hxy))
  exact (div_left_inj' (by norm_num : (16:ℝ)≠0)).mp (mul_right_cancel₀ nz h)

#print axioms response_eq
#print axioms asymmetric_injective
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FourLevels
