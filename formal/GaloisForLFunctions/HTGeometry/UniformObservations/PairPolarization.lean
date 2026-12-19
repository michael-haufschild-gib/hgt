import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnDefect

/-!
# Four phases before an order has been chosen

For a reversible pair exchange, the four-phase mixed part of the
return is the quadratic form of that exchange on the symmetric
product of the two inputs. In particular no rectangular coordinates
are needed to compute it.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} (p : Pairs N)

def pairing (f : E × E → ℂ) := ∑ t, f (p.perm t) * conj (f t)

def squares (z : E → ℂ) (t : E × E) := z t.1 * z t.2

def mixed (z w : E → ℂ) (t : E × E) := z t.1 * w t.2 + w t.1 * z t.2

theorem on_squares (z : E → ℂ) : returned N z = pairing p (squares z) := by
  rw [returned_eq]
  exact sum_congr rfl fun t _ => congrArg (· * conj (z t.1 * z t.2)) (p.signal_perm z t)

theorem parallelogram (f g : E × E → ℂ) :
    pairing p (f+g) + pairing p (f-g) = 2 * (pairing p f + pairing p g) := by
  simp only [pairing,← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  ring

theorem rotate (f : E × E → ℂ) : pairing p (I • f) = pairing p f := by
  refine sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,conj_I,
    mul_mul_mul_comm,mul_neg,I_mul_I,neg_neg,one_mul]

omit [Fintype E] in
theorem square_add (z w : E → ℂ) : squares (z+w) = (squares z + squares w) + mixed z w := by
  funext t
  simp only [squares,mixed,Pi.add_apply]
  ring

omit [Fintype E] in
theorem square_sub (z w : E → ℂ) : squares (z-w) = (squares z + squares w) - mixed z w := by
  funext t
  simp only [squares,mixed,Pi.add_apply,Pi.sub_apply]
  ring

theorem even_part (z w : E → ℂ) :
    returned N (z+w) + returned N (z-w) =
      2 * (pairing p (squares z + squares w) + pairing p (mixed z w)) := by
  rw [on_squares p,on_squares p,square_add,square_sub,parallelogram]

theorem quarter_part (z w : E → ℂ) :
    returned N (z+I • w) + returned N (z-I • w) =
      2 * (pairing p (squares z - squares w) + pairing p (mixed z w)) := by
  have a : squares (I • w) = - squares w := by
    funext t
    simp only [squares,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,I_mul_I,neg_one_mul]
  have b : mixed z (I • w) = I • mixed z w := by
    funext t
    simp only [mixed,Pi.smul_apply,smul_eq_mul]
    ring
  rw [even_part p,a,b,rotate,← sub_eq_add_neg]

theorem mixed_part (z w : E → ℂ) :
    (returned N (z+w) + returned N (z-w) + returned N (z+I • w) + returned N (z-I • w)
      - 4 * returned N z - 4 * returned N w) / 8 = pairing p (mixed z w) / 2 := by
  rw [add_assoc _ (returned N (z+I • w)),even_part p,quarter_part p,on_squares p z,on_squares p w]
  have e := parallelogram p (squares z) (squares w)
  rw [show pairing p (squares z - squares w) =
      2 * (pairing p (squares z) + pairing p (squares w)) - pairing p (squares z + squares w)
      from eq_sub_of_add_eq' e]
  ring

#print axioms on_squares
#print axioms parallelogram
#print axioms mixed_part

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
