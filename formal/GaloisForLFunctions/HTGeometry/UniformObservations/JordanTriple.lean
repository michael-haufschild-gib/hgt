import GaloisForLFunctions.HTGeometry.UniformObservations.QuadraticMetric

/-!
# The Jordan triple product and its quadratic operators

The symmetric outer variables recover the product from Q(x)y by
polarization. The Jordan identity implies the fundamental identity
abstractly. For matrices the normalized symmetric product of XYᴴZ
and ZYᴴX satisfies all these identities by associativity.
-/

open Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Complex Jordan triple law, linear in the outer arguments and
conjugate linear in the middle. Symmetry supplies the last slot. -/
structure Jordan (T : V → V → V → V) : Prop where
  swap : ∀ x y z, T x y z = T z y x
  addL : ∀ a b c d, T (a+b) c d = T a c d + T b c d
  addM : ∀ a b c d, T a (b+c) d = T a b d + T a c d
  scaleL : ∀ (c : ℂ) x y z, T (c • x) y z = c • T x y z
  scaleM : ∀ (c : ℂ) x y z, T x (c • y) z = conj c • T x y z
  identity : ∀ a b x y z, T a b (T x y z) + T x (T b a y) z =
    T (T a b x) y z + T x y (T a b z)

def polarize (q : V → V → V) (x y z : V) :=
  (2 : ℂ)⁻¹ • (q (x+z) y - q x y - q z y)

def diagonalOf {U : Type*} (T : U → U → U → U) (x y : U) := T x y x

namespace Jordan

variable {T : V → V → V → V} (h : Jordan T)

include h in
theorem addR (a b c d : V) : T a b (c+d) = T a b c + T a b d := by
  rw [h.swap,h.addL,h.swap c,h.swap d]

include h in
theorem scaleR (c : ℂ) (x y z : V) : T x y (c • z) = c • T x y z := by
  rw [h.swap,h.scaleL,h.swap z]

include h in
theorem recover : polarize (diagonalOf T) = T := by
  funext x y z
  have e : T (x+z) y (x+z) - T x y x - T z y z = (2 : ℂ) • T x y z := by
    rw [h.addL,h.addR,h.addR,h.swap z y x,two_smul]
    abel
  rw [polarize,diagonalOf,diagonalOf,diagonalOf,e,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem solve {a b c : V} (u : a+c = b+b) (v : b+c = a+a) : a = c := by
  have eq : a+a+a = b+b+b := calc
    _ = a+(b+c) := by rw [v,add_assoc]
    _ = (a+c)+b := by abel
    _ = _ := by rw [u]
  have e : a = b := by
    apply smul_right_injective V (by norm_num : (3 : ℂ) ≠ 0)
    change (3 : ℂ) • a = (3 : ℂ) • b
    simpa only [show (3 : ℂ) = 2+1 by norm_num,add_smul,two_smul,one_smul] using eq
  subst b
  exact (add_left_cancel u).symm

include h

/-- Move an operation through the repeated outer argument. -/
theorem shift (x y z : V) : T x y (T x z x) = T x (T y x z) x := by
  have u := h.identity x y x z x
  have v := h.identity x z x y x
  rw [h.swap (T x y x) z x] at u
  rw [h.swap (T x z x) y x,h.swap z x y] at v
  exact solve u v

theorem fundamental : Fundamental (diagonalOf T) := by
  intro x y z
  let k := T x y x
  let w := T y x z
  have e : T k z x = T x w x := by
    rw [h.swap k z x]
    exact (h.shift x z y).trans (congrArg (fun a => T x a x) (h.swap z x y))
  have f : T z k y = T z x (T y x y) := by
    have v := h.identity y x y x z
    rw [add_comm (T (T y x y) x z)] at v
    rw [h.swap z k y,h.swap z x (T y x y)]
    exact add_left_cancel v
  have a := h.identity k z x y x
  rw [e,h.swap (T x w x) y x,h.shift x y w] at a
  have b := h.identity z x y x y
  rw [← f,h.swap z x y,h.swap (T y x z) x y] at b
  have t := congrArg (fun u => T x u x) b
  change T x (_ + _) x = T x (_ + _) x at t
  rw [h.addM,h.addM,add_comm (T x (T z k y) x)] at t
  exact add_right_cancel (a.trans t.symm)

end Jordan

section Matrix

open Order
universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]

def standardProduct (A B C : Space X Y) := (2 : ℂ)⁻¹ • sym triple A B C

private theorem unscaled (A B X' D E : Space X Y) :
    sym triple A B (sym triple X' D E) + sym triple X' (sym triple B A D) E =
      sym triple (sym triple A B X') D E + sym triple X' D (sym triple A B E) := by
  simp only [sym,triple,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem standard_jordan : Jordan (standardProduct (X := X) (Y := Y)) := by
  have s := (standard (X := X) (Y := Y)).symmetrized
  constructor
  · intro a b c
    rw [standardProduct,standardProduct,sym,sym,add_comm]
  · intro a b c d
    simp only [standardProduct,s.addL,smul_add]
  · intro a b c d
    simp only [standardProduct,s.addM,smul_add]
  · intro r a b c
    rw [standardProduct,s.scaleL,smul_comm,standardProduct]
  · intro r a b c
    rw [standardProduct,s.scaleM,smul_comm,standardProduct]
  intro a b x y z
  simp only [standardProduct,s.scaleL,s.scaleM,s.scaleR,conj_inv,conj_ofNat,← smul_add]
  rw [unscaled]

theorem standard_diagonal (x y : Space X Y) : standardProduct x y x = x * yᴴ * x := by
  rw [standardProduct,sym,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0),triple]

end Matrix

#print axioms Jordan.recover
#print axioms Jordan.shift
#print axioms Jordan.fundamental
#print axioms standard_jordan
#print axioms standard_diagonal

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic
