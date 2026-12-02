import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration.Clock
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Survival
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.UniversalResponse.Isometry

/-! # The fixed-duration test realized by a normalized isometry on the full gas -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration

open Finset ModeCapacities CoassociativeSplitting UniversalResponse LossChannel
open NormalizedTime (singlePrime gained gain)

def splitter (A : ℝ → ℂ) (t : Duration) := routing A (emit t.val) (survive t.val)

private theorem positive_mass {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (t : Duration) (n : ℕ+) :
    0 < mass (splitter A t) n := by
  let i : n.val.divisorsAntidiagonal :=
    ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩
  let x := divisorsAntidiagonalFactors n i
  have nz : splitter A t x.1 x.2≠0 :=
    nonzero_on_shares seq half (branch_mem (emit_pos t.property) (survive_pos t.val) x.1 x.2)
  apply (pow_pos (norm_pos_iff.mpr nz) 2).trans_le
  exact single_le_sum (f:=fun j : n.val.divisorsAntidiagonal =>
    ‖splitter A t (divisorsAntidiagonalFactors n j).1 (divisorsAntidiagonalFactors n j).2‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The normalizing gains exist on the entire gas for every nondegenerate sequential response. -/
theorem available {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (t : Duration) :
    isometric (gained (gain (splitter A t)) (splitter A t)) := by
  apply (NormalizedTime.gained_isometry_iff _ _).mpr
  intro n
  have pos := positive_mass seq half t n
  rw [gain,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

private theorem mass_prime (A : ℝ → ℂ) (p : Nat.Primes) (t : Duration) :
    mass (splitter A t) (singlePrime p)=weight A (survive t.val p.val)+weight A (emit t.val p.val) := by
  let F (d : ℕ × ℕ) := weight A (branch (emit t.val) (survive t.val) d.1 d.2)
  change (∑ i : p.val.divisorsAntidiagonal, F i.val)=_
  rw [univ_eq_attach,sum_attach _ F,NormalizedTime.pair_sum p F]
  exact congrArg₂ (fun a b => weight A a+weight A b)
    (NormalizedTime.prime_branches p t).1 (NormalizedTime.prime_branches p t).2

/-- Any isometric gains, with arbitrary phases, give the same observed population. -/
theorem readout {A : ℝ → ℂ} {g : ℕ+ → ℂ} (p : Nat.Primes) (t : Duration)
    (iso : isometric (gained g (splitter A t))) :
    ‖gained g (splitter A t) 1 (singlePrime p)‖^2=observed A p t.val := by
  rw [NormalizedTime.gained_probability iso,one_mul,mass_prime]
  have numerator : ‖splitter A t 1 (singlePrime p)‖^2=weight A (survive t.val p.val) :=
    congrArg (weight A) (NormalizedTime.prime_branches p t).1
  rw [numerator]
  rfl

#print axioms available
#print axioms readout

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration
