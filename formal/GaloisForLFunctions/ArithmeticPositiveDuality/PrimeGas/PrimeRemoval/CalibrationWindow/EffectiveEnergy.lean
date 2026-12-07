import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.EnergyWindow
import Mathlib.Topology.Order.IntermediateValue

/-! # The effective log energy of a finite removal window -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
open Finset Set Filter Topology

/-- The power-weighted mass of a removal window is its harmonic mass times an
exponential evaluated at one log energy between the two cutoffs. -/
theorem effective_energy (δ : ℝ) {d : ℕ} (hd : 1 < d) (N : ℕ) :
    ∃ u ∈ Icc (Real.log N - Real.log d) (Real.log N),
      window (δ-1) d N = window (-1) d N * Real.exp (δ*u) := by
  let l := Real.log N - Real.log d
  let h := Real.log N
  have interval : l ≤ h := sub_le_self _ (Real.log_nonneg (by exact_mod_cast hd.le))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0,?_,by simp [window]⟩
    simp [Real.log_nonneg (by exact_mod_cast hd.le : 1 ≤ (d:ℝ))]
  let W := Finset.Ico (N/d) N
  let f (x : ℝ) := Real.exp (δ*x)
  have H : 0 < window (-1) d N :=
    Finset.sum_pos (fun i _ => power_pos (-1) i) (Finset.nonempty_Ico.mpr (Nat.div_lt_self hN hd))
  have bounds (i : ℕ) (hi : i ∈ W) : Real.log ((i:ℝ)+1) ∈ Icc l h := by
    obtain ⟨lower,upper⟩ := Finset.mem_Ico.mp hi
    have dn := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mp (Nat.lt_succ_of_le lower)
    have p : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have v : (N:ℝ) ≤ ((i:ℝ)+1)*(d:ℝ) := by exact_mod_cast dn.le
    have low := Real.log_le_log p v
    rw [Real.log_mul (by positivity) (by exact_mod_cast (by omega : d≠0))] at low
    refine ⟨sub_le_iff_le_add.mpr low, Real.log_le_log (by positivity) ?_⟩
    exact_mod_cast (Nat.succ_le_of_lt upper)
  have split (i : ℕ) : power (δ-1) i = power (-1) i * f (Real.log ((i:ℝ)+1)) := by
    have expPower : f (Real.log ((i:ℝ)+1)) = ((i:ℝ)+1)^δ := by
      rw [Real.rpow_def_of_pos (by positivity)]
      dsimp only [f]
      rw [mul_comm]
    rw [expPower,power,power,←Real.rpow_add (by positivity : 0 < (i:ℝ)+1)]
    congr 1
    ring
  have ordered (a b : ℝ) (lo : ∀ i ∈ W, a ≤ f (Real.log ((i:ℝ)+1)))
      (hi : ∀ i ∈ W, f (Real.log ((i:ℝ)+1)) ≤ b) :
      window (δ-1) d N / window (-1) d N ∈ Icc a b := by
    constructor
    · apply (le_div_iff₀ H).mpr
      rw [mul_comm a,window,sum_mul]
      change _ ≤ ∑ i ∈ W, power (δ-1) i
      exact sum_le_sum fun i hx => (mul_le_mul_of_nonneg_left (lo i hx) (power_pos _ _).le).trans_eq (split i).symm
    · apply (div_le_iff₀ H).mpr
      change (∑ i ∈ W, power (δ-1) i) ≤ b*(∑ i ∈ W, power (-1) i)
      rw [mul_comm b,sum_mul]
      exact sum_le_sum fun i hx => (split i).trans_le (mul_le_mul_of_nonneg_left (hi i hx) (power_pos _ _).le)
  have cont : ContinuousOn f (Icc l h) := by dsimp [f]; fun_prop
  have mean : window (δ-1) d N / window (-1) d N ∈ f '' Icc l h := by
    rcases le_total 0 δ with pos | neg
    · have mono : Monotone f := fun x y hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy pos)
      exact intermediate_value_Icc interval cont (ordered _ _
        (fun i hi => mono (bounds i hi).1) (fun i hi => mono (bounds i hi).2))
    · have anti : Antitone f := fun x y hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy neg)
      exact intermediate_value_Icc' interval cont (ordered _ _
        (fun i hi => anti (bounds i hi).2) (fun i hi => anti (bounds i hi).1))
  obtain ⟨u,hu,eqn⟩ := mean
  refine ⟨u,hu,?_⟩
  change _ = window (-1) d N * f u
  rw [eqn,mul_comm,div_mul_cancel₀ _ H.ne']

#print axioms effective_energy
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
