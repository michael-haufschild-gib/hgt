import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality.Ray
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Columns
import GaloisForLFunctions.HTGeometry.LpDiagonalMultiplier

/-! # Bounded routing as an isometry composed with a positive input multiplier -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality

open CoassociativeSplitting ModeCapacities LossChannel Finset
open NormalizedTime (gained gain mass_pos)

def represents (K : Kernel) (T : Gas →L[ℂ] PairGas) := ∀ f x, T f x=wave K f x

def scale (K : Kernel) (n : ℕ+) : ℂ := (Real.sqrt (mass K n):ℝ)

private theorem scale_norm (K : Kernel) (n : ℕ+) : ‖scale K n‖=Real.sqrt (mass K n) := by
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem cancels (s : ℂ) (u v : ℕ → ℝ) (n : ℕ+) :
    gain (kernel s u v) n * scale (kernel s u v) n=1 := by
  rw [gain,scale,←Complex.ofReal_mul,inv_mul_cancel₀ (Real.sqrt_pos.mpr (mass_pos s u v n)).ne',Complex.ofReal_one]

private def normalizedMap (s : ℂ) (u v : ℕ → ℝ) : Gas →ₗᵢ[ℂ] PairGas :=
  Classical.choose (NormalizedTime.all_isometric s u v)

private theorem normalized_apply (s : ℂ) (u v : ℕ → ℝ) (f : Gas) (x : ℕ+ × ℕ+) :
    normalizedMap s u v f x = (gain (kernel s u v) (x.1*x.2)*kernel s u v x.1 x.2)*f (x.1*x.2) :=
  Classical.choose_spec (NormalizedTime.all_isometric s u v) f x

/-- The norm on each basis vector is fixed even before boundedness of the full kernel is known. -/
theorem basis_norm (s : ℂ) (u v : ℕ → ℝ) {T : Gas →L[ℂ] PairGas} (h : represents (kernel s u v) T)
    (n : ℕ+) : ‖T (lp.single 2 n (1:ℂ))‖=Real.sqrt (mass (kernel s u v) n) := by
  let K := kernel s u v
  have eqn : T (lp.single 2 n (1:ℂ))=normalizedMap s u v (lp.single 2 n (scale K n)) := by
    apply lp.ext
    funext x
    rw [h,normalized_apply,wave]
    by_cases same : x.1*x.2=n
    · simp only [same,lp.single_apply,Pi.single_eq_same,mul_one]
      rw [mul_right_comm,cancels,one_mul]
    · simp only [lp.single_apply,Pi.single_eq_of_ne same,mul_zero]
  rw [eqn,LinearIsometry.norm_map,lp.norm_single (by norm_num),scale_norm]

private theorem vacuum_mass (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    mass (kernel s u v) 1=1 := by
  have unit := branch_sum hu hv 1
  change (∑ d ∈ (1:ℕ).divisorsAntidiagonal, branch u v d.1 d.2)=1 at unit
  rw [Nat.divisorsAntidiagonal_one,sum_singleton] at unit
  let F (d : ℕ × ℕ) := (branch u v d.1 d.2)^(2*s.re)
  rw [column_moment s hu hv]
  change (∑ i : (1:ℕ).divisorsAntidiagonal, F i.val)=1
  rw [univ_eq_attach,sum_attach _ F,Nat.divisorsAntidiagonal_one,sum_singleton]
  change (branch u v 1 1)^(2*s.re)=1
  rw [unit,Real.one_rpow]

private theorem mass_le_one (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (re : 1/2 ≤ s.re) (n : ℕ+) : mass (kernel s u v) n ≤ 1 := by
  by_cases nonvac : 1 < n.val
  · rcases re.lt_or_eq with gt|eqn
    · exact ((mass_side s hu hv nonvac).1.mpr gt).le
    · exact (mass_on_line s hu hv eqn.symm n).le
  · have same : n=1 := PNat.coe_injective (le_antisymm (le_of_not_gt nonvac) n.property)
    rw [same,vacuum_mass s hu hv]

/-- On the closed right half-plane the vacuum attains the operator norm.
Only the input diagonal changes the lengths of different occupation columns. -/
theorem contraction (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (re : 1/2 ≤ s.re) :
    ∃ T : Gas →L[ℂ] PairGas, represents (kernel s u v) T ∧ ‖T‖=1 := by
  let K := kernel s u v
  have bound (n : ℕ+) : ‖scale K n‖ ≤ 1 := by
    rw [scale_norm,Real.sqrt_le_one]
    exact mass_le_one s hu hv re n
  let D := lpDiagonalCLM (scale K) zero_le_one bound
  let W := normalizedMap s u v
  let T := W.toContinuousLinearMap ∘L D
  have waveT : represents K T := by
    intro f x
    change normalizedMap s u v (D f) x=_
    rw [normalized_apply,wave]
    change (gain K (x.1*x.2)*K x.1 x.2)*(scale K (x.1*x.2)*f (x.1*x.2))=_
    calc
      _ = (gain K (x.1*x.2)*scale K (x.1*x.2))*(K x.1 x.2*f (x.1*x.2)) := by ring
      _ = _ := by rw [cancels,one_mul]
  refine ⟨T,waveT,le_antisymm ?_ ?_⟩
  · apply T.opNorm_le_bound zero_le_one
    intro f
    change ‖W (D f)‖ ≤ 1*‖f‖
    rw [LinearIsometry.norm_map]
    exact (D.le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (norm_lpDiagonalCLM_le (scale K) zero_le_one bound) (norm_nonneg f))
  · have low := T.le_opNorm (lp.single 2 1 (1:ℂ))
    rw [basis_norm s u v waveT,vacuum_mass s hu hv,Real.sqrt_one,
      lp.norm_single (by norm_num),norm_one,mul_one] at low
    exact low

#print axioms basis_norm
#print axioms contraction

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality
