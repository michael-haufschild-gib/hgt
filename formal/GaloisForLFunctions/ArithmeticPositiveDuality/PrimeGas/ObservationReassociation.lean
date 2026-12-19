import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationSupportRatio
import Mathlib.Tactic.FieldSimp

/-!
# Information in the failure of weighted reassociation

For fixed last input, the squared ratio of the two path amplitudes
recovers precisely the prime support gained in multiplying the middle
input by the first. For equal first and middle inputs it measures the
last input itself. Exact equality has only three possibilities.
-/

open Finset
noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open SupportRatio

def coefficient (a b : ℕ+) : ℝ := amplitude (compose a b) a b

def leftPath (a b c : ℕ+) : ℝ := coefficient a b * coefficient (compose a b) c
def rightPath (a b c : ℕ+) : ℝ := coefficient b c * coefficient a (compose b c)

/-- Relative probability of the two bracketings, before taking any logarithm. -/
def ratio (a b c : ℕ+) : ℝ := (leftPath a b c / rightPath a b c)^2

theorem coefficient_pos (a b : ℕ+) : 0 < coefficient a b := by
  rw [coefficient, compose_eq, amplitude, Real.sqrt_pos, frequency, histogram_eq, if_pos rfl]
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr a.pos)) (Nat.cast_pos.mpr (a*b).pos)

theorem coefficient_sq (a b : ℕ+) :
    coefficient a b ^ 2 = (a.val.totient : ℝ) / ((a.val : ℝ) * b.val) := by
  rw [coefficient, compose_eq, amplitude_sq, frequency, histogram_eq, if_pos rfl,
    PNat.mul_coe, Nat.cast_mul]

theorem coefficient_channel (a b : ℕ+) :
    (coefficient a b : ℂ) = channel (1/2) (a*b) a.val := by
  rw [coefficient, compose_eq, amplitude_on]

theorem ratio_one (a b c : ℕ+) : ratio a b c = 1 ↔ leftPath a b c = rightPath a b c := by
  have l : 0 < leftPath a b c := mul_pos (coefficient_pos _ _) (coefficient_pos _ _)
  have r : 0 < rightPath a b c := mul_pos (coefficient_pos _ _) (coefficient_pos _ _)
  rw [ratio, div_pow, div_eq_one_iff_eq (pow_pos r _).ne', sq_eq_sq₀ l.le r.le]

private theorem base_ne (a b : ℕ+) : (bases (supportChange a b) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (change_primes a b).bases_pos.ne'

/-- Each newly encountered prime contributes a factor (p-1)/p. -/
theorem ratio_formula (a b c : ℕ+) :
    ratio a b c = (c.val : ℝ) * ((reduced (supportChange a b) : ℝ) /
      bases (supportChange a b)) := by
  have na : (a.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
  have nb : (b.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.ne_zero
  have nc : (c.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.ne_zero
  have fa : (a.val.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr a.pos).ne'
  have fb : (b.val.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr b.pos).ne'
  calc
    _ = (c.val : ℝ) * (((a*b).val.totient : ℝ) / ((a.val : ℝ)*b.val.totient)) := by
      simp only [ratio, leftPath, rightPath, compose_eq, div_pow, mul_pow, coefficient_sq,
        PNat.mul_coe, Nat.cast_mul]
      field_simp
    _ = _ := by
      apply congrArg ((c.val : ℝ) * ·)
      rw [div_eq_div_iff (mul_ne_zero na fb) (base_ne a b), mul_comm (reduced _ : ℝ)]
      exact_mod_cast totient_change a b

/-- One exact real number at fixed last input identifies the entire set difference. -/
theorem ratio_eq_iff (a b u v c : ℕ+) :
    ratio a b c = ratio u v c ↔ supportChange a b = supportChange u v := by
  rw [ratio_formula, ratio_formula]
  constructor
  · intro h
    have e := mul_left_cancel₀ (Nat.cast_ne_zero.mpr c.ne_zero) h
    rw [div_eq_div_iff (base_ne a b) (base_ne u v), mul_comm (reduced _ : ℝ),
      mul_comm (reduced (supportChange u v) : ℝ)] at e
    apply ratio_injective (change_primes a b) (change_primes u v)
    exact_mod_cast e.symm
  · intro h
    rw [h]

theorem diagonal_ratio (a c : ℕ+) : ratio a a c = c.val := by
  simp only [ratio_formula, supportChange, Finset.sdiff_self, reduced, bases, prod_empty,
    Nat.cast_one, div_one, mul_one]

theorem energy_from_ratio (a c : ℕ+) :
    Real.log (ratio a a c) = measuredEnergy c := by
  rw [diagonal_ratio, measuredEnergy_eq, energy]

theorem support_order (a b : ℕ+) :
    leftPath a b 1 = rightPath a b 1 ↔ a.val.primeFactors ⊆ b.val.primeFactors := by
  rw [← ratio_one]
  have eq : ratio b b 1 = 1 := by rw [diagonal_ratio, PNat.one_coe, Nat.cast_one]
  rw [← eq, ratio_eq_iff, supportChange, supportChange, Finset.sdiff_self,
    Finset.sdiff_eq_empty_iff_subset]

/-- The ratios are coherent around all five bracketings of four inputs.
They are a multiplicative coboundary of the squared coefficients. -/
theorem pentagon (a b c d : ℕ+) :
    ratio a b c * ratio a (b*c) d * ratio b c d = ratio (a*b) c d * ratio a b (c*d) := by
  have ne (x y : ℕ+) : coefficient x y ≠ 0 := (coefficient_pos x y).ne'
  unfold ratio
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  apply congrArg (fun x : ℝ => x^2)
  simp only [leftPath, rightPath, compose_eq, mul_assoc]
  field_simp [ne]

/-- Exactly the triples with agreeing path amplitudes. -/
theorem reassociation_iff (a b c : ℕ+) :
    leftPath a b c = rightPath a b c ↔
      (supportChange a b = ∅ ∧ c.val = 1) ∨
      (supportChange a b = {2} ∧ c.val = 2) ∨
      (supportChange a b = {2,3} ∧ c.val = 3) := by
  rw [← ratio_one, ratio_formula, ← mul_div_assoc, div_eq_one_iff_eq (base_ne a b),
    ← integral_iff (change_primes a b)]
  exact_mod_cast Iff.rfl

/-- The exact agreement locus for the critical splitter. -/
theorem critical_channel_iff (a b c : ℕ+) :
    channel (1/2) (a*b) a.val * channel (1/2) ((a*b)*c) (a*b).val =
      channel (1/2) (b*c) b.val * channel (1/2) (a*(b*c)) a.val ↔
      (supportChange a b = ∅ ∧ c.val = 1) ∨
      (supportChange a b = {2} ∧ c.val = 2) ∨
      (supportChange a b = {2,3} ∧ c.val = 3) := by
  rw [← coefficient_channel, ← coefficient_channel, ← coefficient_channel, ← coefficient_channel,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, ← reassociation_iff,
    leftPath, rightPath, compose_eq, compose_eq]

#print axioms coefficient_channel
#print axioms ratio_formula
#print axioms ratio_eq_iff
#print axioms energy_from_ratio
#print axioms support_order
#print axioms pentagon
#print axioms critical_channel_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
