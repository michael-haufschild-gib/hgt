import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Law
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentShellTrace

/-! # Action of thermal mixtures on prime-gas amplitudes -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open Set MeasureTheory OccupationRefinement.NormalizedTrace

def dampedHeat (μ : Law) (s : ℂ) (n : ℕ+) : ℂ := (weight μ n : ℂ)*heat s n

/-- Joint thermal draw on a shell before the ordered split. -/
def joint (μ : Law) (s : ℂ) (i j : ℕ+) : ℂ := (weight μ (i*j) : ℂ)*channel s (i*j) i

/-- Independent thermal draws on the two outgoing factors. -/
def independent (μ : Law) (s : ℂ) (i j : ℕ+) : ℂ :=
  (weight μ i : ℂ)*(weight μ j : ℂ)*channel s (i*j) i

def wave (μ : Law) (s : ℂ) (f : Gas) (x : ℕ+ × ℕ+) := joint μ s x.1 x.2 * f (x.1*x.2)

/-- Equality of the two actual split amplitudes on all outputs is already forced by the prime-two square. -/
theorem joint_iff (μ : Law) (s : ℂ) :
    (∀ i j, joint μ s i j = independent μ s i j) ↔ defect μ=0 := by
  constructor
  · intro all
    have h := all 2 2
    have nz : channel s (2*2) 2 ≠ 0 := by
      rw [channel]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') (Complex.exp_ne_zero _)
    have eqn := mul_right_cancel₀ nz h
    change (weight μ 4 : ℂ) = (weight μ 2 : ℂ)*(weight μ 2 : ℂ) at eqn
    rw [←Complex.ofReal_mul] at eqn
    exact sub_eq_zero.mpr ((Complex.ofReal_injective eqn).trans (sq _).symm)
  · intro h i j
    rw [joint,independent,(multiplicative_iff μ).mpr h i j,Complex.ofReal_mul]

/-- Added inverse temperature for a nonzero attenuation. -/
def temperature (r : Level) := -Real.log r.val / energy 2

theorem temperature_nonneg (r : Level) : 0 ≤ temperature r :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos r.property.1 r.property.2)) log_two_pos.le

theorem single_weight (r : Level) (hr : 0 < r.val) (n : ℕ+) :
    weight (single r) n = boltzmann (temperature r) n := by
  rw [weight,single_moment,Real.rpow_def_of_pos hr,boltzmann,temperature,exponent]
  congr 1
  ring

private theorem heat_real (a : ℝ) (n : ℕ+) : (boltzmann a n : ℂ) = heat (a:ℂ) n := by
  simp only [boltzmann,heat,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

theorem single_heat (r : Level) (hr : 0 < r.val) (s : ℂ) (n : ℕ+) :
    dampedHeat (single r) s n = heat (s+(temperature r : ℂ)) n := by
  rw [dampedHeat,single_weight r hr,heat_real,heat_add,mul_comm]

theorem single_wave (r : Level) (hr : 0 < r.val) (s : ℂ) (f : Gas) (x : ℕ+ × ℕ+) :
    wave (single r) s f x = split (s+(temperature r:ℂ)) f x := by
  rw [wave,joint,split,channel,channel,single_weight r hr,heat_real,heat_add]
  ring

/-- Thermal damping translates the probability-conserving line by precisely its inverse temperature. -/
theorem shifted_isometry (r : Level) (hr : 0 < r.val) (s : ℂ) :
    (∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = wave (single r) s f x) ↔
      s.re=1/2-temperature r := by
  simp_rw [single_wave r hr]
  rw [split_isometric_iff,Complex.add_re,Complex.ofReal_re]
  exact eq_sub_iff_add_eq.symm

theorem vacuum_weight (n : ℕ+) : weight (single vacuum) n = if n=1 then 1 else 0 := by
  rw [weight,single_moment]
  change (0:ℝ)^(exponent n) = _
  by_cases h : n=1
  · simp [h,exponent_one]
  · rw [if_neg h,Real.zero_rpow]
    have pos := exponent_mono (lt_of_le_of_ne (show 1 ≤ n from one_le) (Ne.symm h))
    rw [exponent_one] at pos
    exact pos.ne'

theorem vacuum_heat (s : ℂ) (n : ℕ+) : dampedHeat (single vacuum) s n =
    if n=1 then 1 else 0 := by
  rw [dampedHeat,vacuum_weight]
  by_cases h : n=1
  · simp [h,heat,energy]
  · simp [h]

/-- The vacuum selector annihilates the entire prime-two input even at its otherwise isometric exponent. -/
theorem vacuum_no_isometry (s : ℂ) :
    ¬ ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = wave (single vacuum) s f x := by
  rintro ⟨T,equal⟩
  let f : Gas := lp.single 2 (2:ℕ+) (1:ℂ)
  have vanished : T f = 0 := by
    apply lp.ext
    funext x
    rw [equal,wave,joint,vacuum_weight]
    by_cases h : x.1*x.2=1
    · rw [h]
      simp [f,lp.single_apply]
    · simp [h]
  have h := T.norm_map f
  rw [vanished,norm_zero] at h
  dsimp only [f] at h
  rw [lp.norm_single (by norm_num),norm_one] at h
  exact zero_ne_one h

#print axioms joint_iff
#print axioms shifted_isometry
#print axioms vacuum_no_isometry

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
