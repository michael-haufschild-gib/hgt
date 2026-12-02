import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ModeCapacities.TimeRefinement
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CoherentRay.Readings

/-! # The conditional loss distribution is a product of independent prime binomials -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open Finset ModeCapacities

private theorem profile_product (u : ℕ → ℝ) (a : ℕ+) (S : Finset ℕ) (covers : a.val.primeFactors ⊆ S) :
    profile u a.val=∏ p ∈ S, divided (u p) (a.val.factorization p) := by
  have localValue (p k : ℕ) :
      _root_.RHTower.Sieve.normalizedPrimePowerValue (fun q j => divided (u q) j) p k=divided (u p) k := by
    by_cases hk : k=0
    · simp [_root_.RHTower.Sieve.normalizedPrimePowerValue,hk,divided]
    · simp [_root_.RHTower.Sieve.normalizedPrimePowerValue,hk]
  simpa only [profile,if_neg a.ne_zero,Finset.union_eq_left.mpr covers,localValue] using
    _root_.RHTower.Sieve.localEuler_eq_prod_on_union (fun q j => divided (u q) j) a.val S

/-- Species-dependent capacities preserve independence across all distinct primes. -/
theorem factorization {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (a b : ℕ+) :
    branch u v a.val b.val = ∏ p ∈ (a*b).val.primeFactors,
      binomial (u p) (v p) (a.val.factorization p) (b.val.factorization p) := by
  let S := a.val.primeFactors ∪ b.val.primeFactors
  have factors : (a*b).val.primeFactors=S := Nat.primeFactors_mul a.ne_zero b.ne_zero
  have exps (p) : (a*b).val.factorization p=a.val.factorization p+b.val.factorization p := by
    rw [PNat.mul_coe,Nat.factorization_mul a.ne_zero b.ne_zero,Finsupp.add_apply]
  change profile u a.val * profile v b.val / profile (u+v) (a*b).val = _
  rw [profile_product u a S subset_union_left,profile_product v b S subset_union_right,
    profile_product (u+v) (a*b) S factors.le,←prod_mul_distrib,←prod_div_distrib,factors]
  apply prod_congr rfl
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors (show p∈(a*b).val.primeFactors from factors.symm ▸ hp)
  rw [exps,Pi.add_apply,local_probability (hu ⟨p,prime⟩) (hv ⟨p,prime⟩)]

def factor (t : ℝ) (p j k : ℕ) :=
  ((j+k).choose j:ℝ)*(emit t p/survive t p)^j

def oddsProduct (t : ℝ) (a b : ℕ+) :=
  ∏ p ∈ (a*b).val.primeFactors, factor t p (a.val.factorization p) (b.val.factorization p)

/-- Relative to all particles surviving, an emission pays binomial multiplicity
times one factor of the emission-to-survival odds per emitted particle. -/
theorem relative_branch {t : ℝ} (ht : 0 < t) (a b : ℕ+) :
    branch (emit t) (survive t) a.val b.val = Real.exp (-t*energy (a*b)) * oddsProduct t a b := by
  rw [factorization (emit_pos ht) (survive_pos t),←survive_all,twistFactor,oddsProduct,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have capacities : emit t p+survive t p=1 := sub_add_cancel _ _
  have exps : (a*b).val.factorization p=a.val.factorization p+b.val.factorization p := by
    rw [PNat.mul_coe,Nat.factorization_mul a.ne_zero b.ne_zero,Finsupp.add_apply]
  rw [exps,pow_add,binomial,capacities,div_one,div_one,factor,div_pow]
  field_simp [(survive_pos t ⟨p,prime⟩).ne']

#print axioms factorization
#print axioms relative_branch

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
