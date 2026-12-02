import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Measurement

/-! # Normalization separates into one binomial sum per prime species -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly

open Finset ModeCapacities

def row (a x : ℝ) (k : ℕ) := ∑ j ∈ range (k+1), ((k.choose j:ℝ)*x^j)^a

theorem row_zero (a x : ℝ) : row a x 0 = 1 := by simp [row]

theorem row_pos (a : ℝ) {x : ℝ} (hx : 0<x) (k : ℕ) : 0 < row a x k := by
  apply sum_pos
  · intro j hj
    exact Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (mem_range_succ_iff.mp hj)))
      (pow_pos hx j)) a
  · exact ⟨0,mem_range_succ_iff.mpr (Nat.zero_le _)⟩

private theorem separate_term {u v : ℝ} (hv : 0<v) {k j : ℕ} (hj : j≤k) :
    divided u j * divided v (k-j) = divided v k * ((k.choose j:ℝ)*(u/v)^j) := by
  let l := k-j
  have split : j+l=k := by dsimp only [l]; omega
  have powers : v^k=v^j*v^l := (congrArg (fun r : ℕ => v^r) split.symm).trans (pow_add _ _ _)
  have facts := choose_quotient hj
  change (k.choose j:ℝ)/(k.factorial:ℝ) = 1/((j.factorial:ℝ)*(l.factorial:ℝ)) at facts
  change (u^j/(j.factorial:ℝ))*(v^l/(l.factorial:ℝ)) = (v^k/(k.factorial:ℝ))*(_*(u/v)^j)
  calc
    _ = (u^j*v^l)*(1/((j.factorial:ℝ)*(l.factorial:ℝ))) := by rw [div_mul_div_comm,mul_one_div]
    _ = _ := by
      rw [←facts,powers,div_pow]
      have nz : (k.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [(pow_pos hv j).ne',nz]

/-- Independent prime species multiply their reciprocal survival probabilities. -/
def inverseStay (a : ℝ) (u v : ℕ → ℝ) :=
  _root_.RHTower.Sieve.localEuler fun p k => row a (u p/v p) k

private theorem inverse_prime (a : ℝ) (u v : ℕ → ℝ) (p : Nat.Primes) (k : ℕ) :
    inverseStay a u v (p.val^k) = row a (u p.val/v p.val) k := by
  rw [inverseStay,_root_.RHTower.Sieve.localEuler_prime_pow _ p]
  split_ifs with h
  · rw [h,row_zero]
  · rfl

private theorem convolution (a : ℝ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    powered a u * powered a v = (powered a v).pmul (inverseStay a u v) := by
  have L (w : ℕ → ℝ) : (powered a w).IsMultiplicative := _root_.RHTower.Sieve.localEuler_isMultiplicative _
  have R : (inverseStay a u v).IsMultiplicative := _root_.RHTower.Sieve.localEuler_isMultiplicative _
  apply (((L u).mul (L v)).eq_iff_eq_on_prime_powers _ _ ((L v).pmul R)).mpr
  intro p k hp
  let q : Nat.Primes := ⟨p,hp⟩
  change (powered a u * powered a v) (q.val^k) = (powered a v).pmul (inverseStay a u v) (q.val^k)
  rw [_root_.RHTower.DampedMobius.mul_apply_prime_pow _ _ hp,ArithmeticFunction.pmul_apply,
    powered_prime a v q,inverse_prime a u v q,row,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [powered_prime a u q,powered_prime a v q]
  have pos (w : ℝ) (hw : 0<w) (n : ℕ) : 0 < divided w n :=
    div_pos (pow_pos hw _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have le := mem_range_succ_iff.mp hj
  rw [←Real.mul_rpow (pos _ (hu q) _).le (pos _ (hv q) _).le,separate_term (hv q) le,
    Real.mul_rpow (pos _ (hv q) _).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_pos (hu q) (hv q)).le _))]

theorem stay_reciprocal (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    stay s u v n = 1 / inverseStay (2*s.re) u v n.val := by
  rw [stay_eq s hu hv,convolution _ hu hv,ArithmeticFunction.pmul_apply]
  have pos : 0 < powered (2*s.re) v n.val := (powered_eval _ hv n).symm ▸ Real.rpow_pos_of_pos (profile_pos hv n) _
  simpa only [mul_one] using mul_div_mul_left (1:ℝ) (inverseStay (2*s.re) u v n.val) pos.ne'

theorem inverse_product (a : ℝ) (u v : ℕ → ℝ) (n : ℕ+) (S : Finset ℕ) (sub : n.val.primeFactors ⊆ S) :
    inverseStay a u v n.val = ∏ p ∈ S, row a (u p/v p) (n.val.factorization p) := by
  have unit (p k : ℕ) : _root_.RHTower.Sieve.normalizedPrimePowerValue
      (fun q e => row a (u q/v q) e) p k = row a (u p/v p) k := by
    by_cases hz : k=0
    · simp [_root_.RHTower.Sieve.normalizedPrimePowerValue,hz,row_zero]
    · simp [_root_.RHTower.Sieve.normalizedPrimePowerValue,hz]
  simpa only [inverseStay,if_neg n.ne_zero,Finset.union_eq_left.mpr sub,unit] using
    _root_.RHTower.Sieve.localEuler_eq_prod_on_union (fun p k => row a (u p/v p) k) n.val S

#print axioms stay_reciprocal
#print axioms inverse_product

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly
