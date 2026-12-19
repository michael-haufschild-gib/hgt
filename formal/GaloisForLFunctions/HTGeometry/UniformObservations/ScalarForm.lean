import GaloisForLFunctions.HTGeometry.UniformObservations.PairPolarization
import GaloisForLFunctions.HTGeometry.UniformObservations.RealReturn

/-!
# The symmetric conjugate form encoded by a scalar return

Two real phase differences isolate the terms quadratic in the conjugate
input. Polarizing that square recovers the entire symmetric signal as a
form on pairs of test vectors. Its definition requires only addition,
complex scaling and the scalar. Reality of the scalar is enough for
the decoding formula, even when there is no consistent order.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

open Activation Polar

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def difference (R : V → ℂ) (z w : V) :=
  R (z+w) + R (z-w) - (R (z+I • w) + R (z-I • w))

def quadratic (R : V → ℂ) (z w : V) :=
  (2 * difference R z w + I * difference R z ((1+I) • w)) / 16

def form (R : V → ℂ) (z u v : V) :=
  (quadratic R z (u+v) - quadratic R z u - quadratic R z v) / 2

variable {E : Type*} [Fintype E] {N : Set (Set E)} (p : Pairs N)

def cross (f g : E × E → ℂ) := ∑ t, f (p.perm t) * conj (g t)

theorem polarization (f g : E × E → ℂ) :
    pairing p (f+g) - pairing p (f-g) = 2 * (cross p f g + cross p g f) := by
  simp only [pairing,cross,← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  ring

theorem difference_eq (z w : E → ℂ) :
    difference (returned N) z w =
      4 * (cross p (squares z) (squares w) + cross p (squares w) (squares z)) := by
  rw [difference,even_part p,quarter_part p,← mul_sub,add_sub_add_right_eq_sub,polarization]
  ring

theorem rotate_left (z w : E → ℂ) :
    cross p (squares ((1+I) • z)) (squares w) = 2*I * cross p (squares z) (squares w) := by
  have u : (1+I)*(1+I) = 2*I := by rw [add_mul,mul_add I,one_mul,I_mul_I,mul_one]; ring
  rw [cross,cross,Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [squares,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm (1+I),u,mul_assoc]

theorem rotate_right (z w : E → ℂ) :
    cross p (squares z) (squares ((1+I) • w)) = -(2*I) * cross p (squares z) (squares w) := by
  have u : (1+I)*(1+I) = 2*I := by rw [add_mul,mul_add I,one_mul,I_mul_I,mul_one]; ring
  rw [cross,cross,Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [squares,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm (1+I),u,map_mul,map_mul (conj : ℂ →+* ℂ) 2,conj_ofNat,
    conj_I,mul_neg,mul_left_comm]

private theorem isolate (x y : ℂ) :
    (2 * (4 * (x+y)) + I * (4 * (-(2*I)*x + 2*I*y))) / 16 = x := by
  have h : I*I = -1 := I_mul_I
  calc
    _ = x + (I*I+1) * ((y-x)/2) := by ring
    _ = x := by rw [h,neg_add_cancel,zero_mul,add_zero]

theorem quadratic_eq (z w : E → ℂ) :
    quadratic (returned N) z w = cross p (squares z) (squares w) := by
  rw [quadratic,difference_eq p,difference_eq p,rotate_right,rotate_left,isolate]

def evaluate (N : Set (Set E)) (z u v : E → ℂ) :=
  ∑ t : E × E, signal N z t.1 t.2 * conj (u t.1 * v t.2)

include p in
theorem signal_swap (z : E → ℂ) (x y : E) :
    signal N z y x = signal N z x y := by
  by_cases t : Touch N x y
  · simp only [signal,Matrix.of_apply,if_pos t,if_pos t.flip,mul_comm (z y)]
  obtain ⟨a,b,q⟩ := p.partner t
  have r := p.reciprocal t q
  rw [r.signal_eq q.1,r.flip.signal_eq q.1]

include p in
theorem evaluate_swap (z u v : E → ℂ) : evaluate N z v u = evaluate N z u v := by
  apply Fintype.sum_equiv (Equiv.prodComm E E)
  intro t
  change signal N z t.1 t.2 * conj (v t.1 * u t.2) =
    signal N z t.2 t.1 * conj (u t.2 * v t.1)
  rw [signal_swap p,mul_comm (v t.1)]

include p in
theorem form_eq (z u v : E → ℂ) : form (returned N) z u v = evaluate N z u v := by
  have a (w : E → ℂ) : quadratic (returned N) z w = evaluate N z w w := by
    rw [quadratic_eq p]
    simp only [cross,squares,evaluate,p.signal_perm]
  have expand : evaluate N z (u+v) (u+v) =
      evaluate N z u u + evaluate N z v v + evaluate N z u v + evaluate N z v u := by
    simp only [evaluate,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply,map_mul,map_add]
    ring
  rw [form,a,a,a,expand,evaluate_swap p z u v]
  ring

#print axioms difference_eq
#print axioms quadratic_eq
#print axioms form_eq

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
