import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Columns

/-! # Complete survival as a ratio of multiplicative arithmetic functions -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly

open Finset ModeCapacities NormalizedTime LossChannel

/-- The powered occupation profile keeps the vacuum convention at the integer zero. -/
def powered (a : ℝ) (u : ℕ → ℝ) := _root_.RHTower.Sieve.localEuler fun p k => (divided (u p) k)^a

theorem powered_eval (a : ℝ) {u : ℕ → ℝ} (hu : positive u) (n : ℕ+) :
    powered a u n.val = (profile u n.val)^a := by
  unfold powered profile _root_.RHTower.Sieve.localEuler
  change (if n.val = 0 then 0 else _) = (if n.val = 0 then 0 else _)^a
  simp only [if_neg n.ne_zero]
  exact Real.finsetProd_rpow _ _ (fun p hp =>
    (div_pos (pow_pos (hu ⟨p,Nat.prime_of_mem_primeFactors hp⟩) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))).le) a

theorem powered_prime (a : ℝ) (u : ℕ → ℝ) (p : Nat.Primes) (k : ℕ) :
    powered a u (p.val^k) = (divided (u p.val) k)^a := by
  rw [powered,_root_.RHTower.Sieve.localEuler_prime_pow _ p]
  split_ifs with h
  · simp [h,divided]
  · rfl

private theorem mass_eq (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    mass (kernel s u v) n =
      (powered (2*s.re) u * powered (2*s.re) v) n.val / (profile (u+v) n.val)^(2*s.re) := by
  rw [ArithmeticFunction.mul_apply,Finset.sum_div,mass]
  rw [←sum_attach n.val.divisorsAntidiagonal (fun d : ℕ × ℕ =>
    (powered (2*s.re) u d.1 * powered (2*s.re) v d.2) / (profile (u+v) n.val)^(2*s.re)),←univ_eq_attach]
  apply sum_congr rfl
  intro i _
  let x := divisorsAntidiagonalFactors n i
  have labels : x.1.val * x.2.val = n.val := divisorsAntidiagonalFactors_eq i
  change ‖kernel s u v x.1 x.2‖^2 = (powered _ u x.1.val * powered _ v x.2.val) / _
  rw [kernel_norm s hu hv,branch,labels,Real.div_rpow (mul_nonneg (profile_pos hu x.1).le (profile_pos hv x.2).le)
    (profile_pos (positive_add hu hv) n).le,Real.mul_rpow (profile_pos hu x.1).le (profile_pos hv x.2).le,
    powered_eval _ hu,powered_eval _ hv]

/-- Probability of retaining every particle when both outputs are normalized on each input. -/
def stay (s : ℂ) (u v : ℕ → ℝ) (n : ℕ+) :=
  ‖gained (gain (kernel s u v)) (kernel s u v) 1 n‖^2

theorem stay_eq (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    stay s u v n = powered (2*s.re) v n.val / (powered (2*s.re) u * powered (2*s.re) v) n.val := by
  have num : ‖kernel s u v 1 n‖^2 = powered (2*s.re) v n.val / (profile (u+v) n.val)^(2*s.re) := by
    rw [kernel_norm s hu hv,show (1:ℕ+).val=1 from rfl,branch,profile_one,one_mul,one_mul,
      Real.div_rpow (profile_pos hv n).le (profile_pos (positive_add hu hv) n).le,powered_eval _ hv]
  rw [stay,gained_probability (all_isometric s u v),one_mul,num,mass_eq s hu hv]
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (profile_pos (positive_add hu hv) n) _).ne' _ _

#print axioms stay_eq

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly
