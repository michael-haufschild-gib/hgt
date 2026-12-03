import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration.Spread
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Extremizers

/-! # Least achievable error in two log probability readings -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open PairComposition

def error (μ : Law) (s : ℂ) (i j : Excited) :=
  max |Real.log (outputMass μ s i.val)| |Real.log (outputMass μ s j.val)|

/-- Symmetric compromise between the calibration lines with weights given by the two energies. -/
def balance (μ : Law) (i j : Excited) :=
  (line μ i*energy i.val+line μ j*energy j.val)/(energy i.val+energy j.val)

theorem least_error (μ : Law) (hm : 0 < average μ) (i j : Excited) :
    let q := exponent j.val/exponent i.val
    let E := |2*gap μ (exponent i.val) (exponent j.val)|/(1+q)
    (∀ s : ℂ, E ≤ error μ s i j) ∧ error μ (balance μ i j : ℂ) i j = E := by
  intro q E
  have hq : 0 < q := div_pos (zero_lt_one.trans_le (power_ge_one j)) (zero_lt_one.trans_le (power_ge_one i))
  have hp : 0 < 1+q := by positivity
  constructor
  · intro s
    let A := Real.log (outputMass μ s i.val)
    let B := Real.log (outputMass μ s j.val)
    have exact_gap : B-q*A=2*gap μ (exponent i.val) (exponent j.val) := log_mass_gap μ hm s i j
    change |2*gap μ (exponent i.val) (exponent j.val)|/(1+q) ≤ max |A| |B|
    apply (div_le_iff₀ hp).mpr
    rw [← exact_gap]
    calc
      _ ≤ |B|+|q*A| := abs_sub _ _
      _ ≤ max |A| |B| + q*max |A| |B| := by
        rw [abs_mul,abs_of_pos hq]
        exact add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) hq.le)
      _ = _ := by ring
  · let s : ℂ := (balance μ i j : ℂ)
    let A := Real.log (outputMass μ s i.val)
    let B := Real.log (outputMass μ s j.val)
    have opposite : A+B=0 := by
      dsimp only [A,B]
      rw [mass_exp μ hm, mass_exp μ hm, Real.log_exp, Real.log_exp]
      change 2*(line μ i-balance μ i j)*energy i.val+2*(line μ j-balance μ i j)*energy j.val=0
      unfold balance
      field_simp [(add_pos (energy_pos i) (energy_pos j)).ne']
      ring
    have h : B-q*A=2*gap μ (exponent i.val) (exponent j.val) := log_mass_gap μ hm s i j
    have aeq : A = -B := eq_neg_of_add_eq_zero_left opposite
    have beq : B*(1+q) = 2*gap μ (exponent i.val) (exponent j.val) := by
      rw [aeq] at h; linarith only [h]
    change max |A| |B| = |2*gap μ (exponent i.val) (exponent j.val)|/(1+q)
    rw [aeq,abs_neg,max_self,← beq,abs_mul,abs_of_pos hp,mul_div_cancel_right₀ _ hp.ne']

/-- Lower bound on two simultaneous readings with independent errors and any common real setting. -/
theorem uniform_floor (μ : Law) (hm : 0 < average μ) (i j : Excited) (hij : i < j)
    (hj : (4 : ℕ+) ≤ j.val) (s : ℂ) :
    2*(exponent j.val/exponent i.val-1)*spread μ/(1+exponent j.val/exponent i.val) ≤ error μ s i j := by
  have bound := relative_bound μ hm (power_ge_one i) (exponent_mono (show i.val < j.val from hij))
    (exponent_four ▸ exponent_mono.monotone hj)
  apply le_trans _ ((least_error μ hm i j).1 s)
  have q := div_pos (zero_lt_one.trans_le (power_ge_one j)) (zero_lt_one.trans_le (power_ge_one i))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (show 2*(_-1)*spread μ ≤ 2*gap μ (exponent i.val) (exponent j.val) by linarith only [bound]).trans (le_abs_self _)

/-- Direct comparison of the two observed squared norms at any common setting. -/
theorem mass_bound (μ : Law) (hm : 0 < average μ) (s : ℂ) (i j : Excited) (hij : i < j)
    (hj : (4 : ℕ+) ≤ j.val) :
    let q := exponent j.val/exponent i.val
    (outputMass μ s i.val)^q*(1+defect μ/(average μ)^2)^(2*(q-1)) ≤ outputMass μ s j.val := by
  intro q
  have hi : 0 < outputMass μ s i.val := mass_exp μ hm s i ▸ Real.exp_pos _
  have hj' : 0 < outputMass μ s j.val := mass_exp μ hm s j ▸ Real.exp_pos _
  have hr : 0 < 1+defect μ/(average μ)^2 := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (defect_nonneg μ) (sq_nonneg _))
  have h := relative_bound μ hm (power_ge_one i) (exponent_mono (show i.val < j.val from hij))
    (exponent_four ▸ exponent_mono.monotone hj)
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hi _) (Real.rpow_pos_of_pos hr _)) hj').mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hi _).ne' (Real.rpow_pos_of_pos hr _).ne',
    Real.log_rpow hi,Real.log_rpow hr,← spread_eq μ hm]
  dsimp only [q]
  linarith only [h,log_mass_gap μ hm s i j]

/-- Squaring any excited input gives the same relative-variance threshold as repeating prime two. -/
theorem square_reading (μ : Law) (hm : 0 < average μ) (s : ℂ) (i : Excited) :
    (outputMass μ s i.val)^2*(1+defect μ/(average μ)^2)^2 ≤ outputMass μ s (i.val*i.val) := by
  have four : (4 : ℕ+) ≤ i.val*i.val := Nat.mul_le_mul i.property i.property
  let j : Excited := ⟨i.val*i.val,(show (2:ℕ+)≤4 by decide).trans four⟩
  have hi : 1 < i.val.val := (by decide : 1 < 2).trans_le (show 2 ≤ i.val.val from i.property)
  have hij : i < j := by
    change i.val.val < i.val.val*i.val.val
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hi i.val.pos
  have q : exponent j.val/exponent i.val=2 := by
    change exponent (i.val*i.val)/exponent i.val=2
    rw [exponent_mul, div_eq_iff (zero_lt_one.trans_le (power_ge_one i)).ne']; ring
  have h := mass_bound μ hm s i j hij four
  dsimp only at h
  rw [q,show (2:ℝ)*(2-1)=2 by norm_num,Real.rpow_two,Real.rpow_two] at h
  exact h

private theorem atom_moment (p u : Level) {a : ℝ} (ha : 0 < a) :
    moment (twoPoint p u vacuum) a = p.val*u.val^a := by
  rw [moment_twoPoint _ _ _ ha.le]
  change _+_*(0:ℝ)^a = _
  rw [Real.zero_rpow ha.ne',mul_zero,add_zero]

private theorem atom_mean (p u : Level) : average (twoPoint p u vacuum) = p.val*u.val := by
  rw [← first_eq,atom_moment _ _ zero_lt_one,Real.rpow_one]

private theorem atom_second (p u : Level) : second (twoPoint p u vacuum) = p.val*u.val^2 := by
  rw [second,atom_moment _ _ (by norm_num : (0:ℝ)<2),Real.rpow_two]

/-- A vacuum admixture attains the same log-spread coefficient for all positive powers. -/
theorem atom_gap (p u : Level) (hp : 0 < p.val) (hu : 0 < u.val) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gap (twoPoint p u vacuum) a b = (b/a-1)*spread (twoPoint p u vacuum) := by
  rw [gap,spread,atom_moment _ _ ha,atom_moment _ _ hb,atom_mean,atom_second,
    Real.log_mul hp.ne' (sq_pos_of_pos hu).ne',Real.log_mul hp.ne' hu.ne', Real.log_pow,
    Real.log_mul hp.ne' (Real.rpow_pos_of_pos hu a).ne',Real.log_mul hp.ne' (Real.rpow_pos_of_pos hu b).ne',
    Real.log_rpow hu,Real.log_rpow hu]
  push_cast
  field_simp [ha.ne']
  ring

/-- At every feasible positive mean and variance one preparation realizes the minimum for every pair
with larger input at least four. The best setting may depend on the measured pair. -/
theorem simultaneous_attainment (μ : Law) (hm : 0 < average μ) :
    ∃ ν : Law, average ν = average μ ∧ defect ν = defect μ ∧ ∀ i j : Excited, i < j →
      error ν (balance ν i j : ℂ) i j =
        2*(exponent j.val/exponent i.val-1)*spread μ/(1+exponent j.val/exponent i.val) := by
  let u : Level := ⟨pivot μ,(average_mem μ).1.trans (pivot_bounds μ hm).1,(pivot_bounds μ hm).2⟩
  have hu : 0 < u.val := hm.trans_le (pivot_bounds μ hm).1
  let p : Level := ⟨average μ/u.val, (div_pos hm hu).le,(div_le_one₀ hu).mpr (pivot_bounds μ hm).1⟩
  let ν := twoPoint p u vacuum
  have hp : 0 < p.val := div_pos hm hu
  have pm : p.val*u.val=average μ := div_mul_cancel₀ _ hu.ne'
  have m : average ν=average μ := (atom_mean p u).trans pm
  have S : second ν=second μ := by
    rw [atom_second,sq,← mul_assoc,pm,mul_comm]; exact pivot_mul μ hm
  have v : defect ν=defect μ := by rw [variance_eq,variance_eq μ,S,m]
  have same : spread ν=spread μ := by rw [spread,spread,S,m]
  refine ⟨ν,m,v,fun i j hij => ?_⟩
  have ai := zero_lt_one.trans_le (power_ge_one i)
  have bj := zero_lt_one.trans_le (power_ge_one j)
  have q := (one_lt_div ai).mpr (exponent_mono (show i.val < j.val from hij))
  have sp : 0 ≤ spread μ := by
    rw [spread_eq μ hm]; apply Real.log_nonneg
    exact le_add_of_nonneg_right (div_nonneg (defect_nonneg μ) (sq_nonneg _))
  rw [(least_error ν (m.symm ▸ hm) i j).2,atom_gap p u hp hu ai bj,same,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg (sub_nonneg.mpr q.le) sp))]
  ring

#print axioms least_error
#print axioms uniform_floor
#print axioms mass_bound
#print axioms square_reading
#print axioms simultaneous_attainment

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
