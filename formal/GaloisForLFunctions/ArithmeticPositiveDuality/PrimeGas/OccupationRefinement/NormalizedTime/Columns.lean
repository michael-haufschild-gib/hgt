import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Mass

/-! # Isometric normalization of each integer input column at every exponent -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime

open ModeCapacities CoassociativeSplitting LossChannel Finset

def gained (g : ℕ+ → ℂ) (K : Kernel) : Kernel := fun a b => g (a*b) * K a b

theorem gained_mass (g : ℕ+ → ℂ) (K : Kernel) (n : ℕ+) :
    mass (gained g K) n = ‖g n‖^2 * mass K n := by
  rw [mass,mass, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  let x := divisorsAntidiagonalFactors n i
  have prod : x.1*x.2=n := PNat.coe_injective (divisorsAntidiagonalFactors_eq i)
  change ‖g (x.1*x.2) * K x.1 x.2‖^2 = _
  rw [prod,norm_mul,mul_pow]

theorem gained_isometry_iff (g : ℕ+ → ℂ) (K : Kernel) :
    isometric (gained g K) ↔ ∀ n, ‖g n‖^2 * mass K n = 1 := by
  rw [CoassociativeSplitting.isometric_iff]
  constructor
  · intro h n
    exact (gained_mass g K n).symm.trans ((finite_shell _ n).unique (h n))
  · intro h n
    have m : mass (gained g K) n=1 := (gained_mass g K n).trans (h n)
    exact m ▸ (show HasSum _ (mass (gained g K) n) from finite_shell _ n)

def gain (K : Kernel) (n : ℕ+) : ℂ := ((Real.sqrt (mass K n))⁻¹ : ℝ)

theorem mass_pos (s : ℂ) (u v : ℕ → ℝ) (n : ℕ+) : 0 < mass (kernel s u v) n := by
  let i : n.val.divisorsAntidiagonal :=
    ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩
  let x := divisorsAntidiagonalFactors n i
  have atom : 0<‖kernel s u v x.1 x.2‖^2 := pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) 2
  exact atom.trans_le (single_le_sum (f:=fun j : n.val.divisorsAntidiagonal =>
    ‖kernel s u v (divisorsAntidiagonalFactors n j).1 (divisorsAntidiagonalFactors n j).2‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

/-- Positive normalization gives a genuine two-output isometry for every
exponent, including those with unbounded unnormalized columns. -/
theorem all_isometric (s : ℂ) (u v : ℕ → ℝ) :
    isometric (gained (gain (kernel s u v)) (kernel s u v)) := by
  apply (gained_isometry_iff _ _).mpr
  intro n
  rw [gain,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow,Real.sq_sqrt (mass_pos s u v n).le,inv_mul_cancel₀ (mass_pos s u v n).ne']

theorem gained_probability {K : Kernel} {g : ℕ+ → ℂ} (iso : isometric (gained g K)) (a b : ℕ+) :
    ‖gained g K a b‖^2 = ‖K a b‖^2 / mass K (a*b) := by
  have normed := (gained_isometry_iff _ _).mp iso (a*b)
  have nz : mass K (a*b) ≠ 0 := by intro h; rw [h,mul_zero] at normed; exact zero_ne_one normed
  apply (eq_div_iff nz).mpr
  rw [gained,norm_mul,mul_pow,mul_right_comm,normed,one_mul]

theorem gain_on_line (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (line : s.re=1/2) :
    gained (gain (kernel s u v)) (kernel s u v)=kernel s u v := by
  funext a b
  rw [gained,gain,mass_on_line s hu hv line,Real.sqrt_one,inv_one,Complex.ofReal_one,one_mul]

#print axioms gained_isometry_iff
#print axioms all_isometric
#print axioms gained_probability
#print axioms gain_on_line

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime
