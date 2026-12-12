import GaloisForLFunctions.HTGeometry.HaferkampTerminalPauliCoordinate

/-! # A two-spin basis visible from either end

Vectorize I + aX + bY + abZ for each pair of signs a,b.
Both reduced states retain all three nonconstant characters
of the two input bits. Transposition reverses only Y. -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section

abbrev Pair := Bool × Bool
abbrev Local := Matrix Pair Pair ℂ

def sign (x : Bool) : ℂ := if x then -1 else 1

theorem sign_conj (x : Bool) : star (sign x)=sign x := by
  cases x <;> simp [sign]

theorem sign_corr (x y : Bool) :
    1+sign x*sign y = if x=y then 2 else 0 := by
  cases x <;> cases y <;> simp [sign,one_add_one_eq_two]

def raw : Local := fun x z =>
  let a := sign z.1
  let b := sign z.2
  if x.1 then
    if x.2 then 1-a*b else a+Complex.I*b
  else
    if x.2 then a-Complex.I*b else 1+a*b

def scale : ℂ := (1+Complex.I)/4
def gate : Local := scale • raw

private theorem normal : star scale*scale = 1/8 := by
  simp only [scale,Complex.star_def,map_div₀,map_add,map_one,map_ofNat,Complex.conj_I]
  linear_combination (-1/16) * Complex.I_sq

private theorem gram (x y : Pair) :
    (star raw*raw) x y =
      2*(1+sign x.1*sign y.1)*(1+sign x.2*sign y.2) := by
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.conjTranspose_apply,raw,Bool.false_eq_true,if_false,if_true,
    star_add,star_sub,star_mul,star_one,sign_conj,
    show star Complex.I= -Complex.I from Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem gate_unitary : gate ∈ unitary Local := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [gate,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,normal]
  ext x y
  rw [Matrix.smul_apply,smul_eq_mul,gram,sign_corr,sign_corr,Matrix.one_apply,Prod.ext_iff]
  by_cases hx : x.1=y.1
  · by_cases hy : x.2=y.2 <;> norm_num [hx,hy]
  simp [hx]

/-- The three Walsh characters, labelled by X,Y,Z. -/
def char (q : Fin 3) (z : Pair) : ℂ :=
  if q=0 then sign z.1 else if q=1 then sign z.2 else sign z.1*sign z.2

def reverse (q : Fin 3) : ℂ := if q=1 then -1 else 1

private theorem left_form (z : Pair) (M : Matrix Bool Bool ℂ) :
    (star raw*(Matrix.kronecker M (1 : Matrix Bool Bool ℂ))*raw) z z =
      (2+2*sign z.1*sign z.2) * M false false +
      (2*sign z.1+2*Complex.I*sign z.2) * M false true +
      (2*sign z.1-2*Complex.I*sign z.2) * M true false +
      (2-2*sign z.1*sign z.2) * M true true := by
  have h (b : Bool) : sign b^2=1 := by cases b <;> simp [sign]
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,mul_zero,mul_one,zero_mul,
    add_zero,zero_add,raw,star_add,star_sub,star_mul,star_one,sign_conj,
    show star Complex.I= -Complex.I from Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq,h]
  ring

private theorem right_form (z : Pair) (M : Matrix Bool Bool ℂ) :
    (star raw*(Matrix.kronecker (1 : Matrix Bool Bool ℂ) M)*raw) z z =
      (2+2*sign z.1*sign z.2) * M false false +
      (2*sign z.1-2*Complex.I*sign z.2) * M false true +
      (2*sign z.1+2*Complex.I*sign z.2) * M true false +
      (2-2*sign z.1*sign z.2) * M true true := by
  have h (b : Bool) : sign b^2=1 := by cases b <;> simp [sign]
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,mul_zero,mul_one,zero_mul,
    add_zero,zero_add,raw,star_add,star_sub,star_mul,star_one,sign_conj,
    show star Complex.I= -Complex.I from Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq,h]
  ring

private theorem scaled (P : Local) :
    star gate*P*gate = (1/8:ℂ) • (star raw*P*raw) := by
  rw [gate,star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,normal]

theorem left_reading (q : Fin 3) (z : Pair) :
    (star gate*boolTwoQubitPauli (some q) none*gate) z z = 1/2*char q z := by
  rw [scaled,Matrix.smul_apply,smul_eq_mul]
  change 1/8*(star raw*Matrix.kronecker (finiteQubitPauli q) (1 : Matrix Bool Bool ℂ)*raw) z z=_
  rw [left_form]
  fin_cases q <;> norm_num [finiteQubitPauli,char] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem right_reading (q : Fin 3) (z : Pair) :
    (star gate*boolTwoQubitPauli none (some q)*gate) z z = reverse q/2*char q z := by
  rw [scaled,Matrix.smul_apply,smul_eq_mul]
  change 1/8*(star raw*Matrix.kronecker (1 : Matrix Bool Bool ℂ) (finiteQubitPauli q)*raw) z z=_
  rw [right_form]
  fin_cases q <;> norm_num [finiteQubitPauli,char,reverse] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

#print axioms gate_unitary
#print axioms left_reading
#print axioms right_reading

end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
