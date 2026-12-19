import GaloisForLFunctions.HTGeometry.Distinctions.TheAlgebraOfOneSite

/-!
# Arbitrary compatibility on a single first support

In a product of three-point permutation groups, put one
reflection at the chosen input, a different reflection at
every incompatible input and the identity elsewhere. Two
such elements commute exactly at the prescribed entries.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Patterns

variable {R : X → X → Prop} {i j l : X}

abbrev Sym (X : Type*) := X → Equiv.Perm (Fin 3)

def red : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def blue : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem conflict : red * blue ≠ blue * red := by decide

def paint (R : X → X → Prop) (i : X) : Sym X :=
  fun j => if i = j then red else if R i j then 1 else blue

theorem at_self (i : X) : paint R i i = red := if_pos rfl

theorem off (k : i ≠ j) : paint R i j = 1 ∨ paint R i j = blue := by
  rw [paint,if_neg k]
  split
  · exact .inl rfl
  exact .inr rfl

theorem faithful (R : X → X → Prop) : Function.Injective (paint R) := by
  intro i j e
  by_contra k
  have t := congrFun e i
  rw [at_self] at t
  rcases off (R := R) (Ne.symm k) with h|h
  · exact (show red ≠ 1 by decide) (t.trans h)
  exact (show red ≠ blue by decide) (t.trans h)

theorem nonidentity (R : X → X → Prop) (i : X) : paint R i ≠ 1 := by
  intro e
  have t := congrFun e i
  rw [at_self,Pi.one_apply] at t
  exact (show red ≠ 1 by decide) t

theorem square (R : X → X → Prop) (i : X) : paint R i * paint R i = 1 := by
  funext j
  rw [Pi.mul_apply,Pi.one_apply]
  rcases eq_or_ne i j with rfl|d
  · rw [at_self]
    decide
  rcases off (R := R) d with e|e <;> rw [e] <;> decide

theorem compatibility (s : ∀ i j, R i j → R j i) :
    paint R i * paint R j = paint R j * paint R i ↔ i = j ∨ R i j := by
  constructor
  · intro e
    by_cases n : i = j
    · exact .inl n
    right
    by_contra k
    have b : paint R j i = blue := by rw [paint,if_neg (Ne.symm n),if_neg (mt (s j i) k)]
    have t := congrFun e i
    rw [Pi.mul_apply,Pi.mul_apply,at_self,b] at t
    exact conflict t
  rintro (rfl|k)
  · rfl
  by_cases n : i = j
  · rw [n]
  funext l
  rw [Pi.mul_apply,Pi.mul_apply]
  rcases eq_or_ne i l with rfl|p
  · have m : paint R j i = 1 := by rw [paint,if_neg (Ne.symm n),if_pos (s i j k)]
    rw [m,mul_one,one_mul]
  rcases eq_or_ne j l with rfl|t
  · have m : paint R i j = 1 := by rw [paint,if_neg n,if_pos k]
    rw [m,mul_one,one_mul]
  rcases off (R := R) p with a|a <;> rcases off (R := R) t with b|b <;>
    rw [a,b] <;> simp only [mul_one,one_mul]

#print axioms conflict
#print axioms faithful
#print axioms nonidentity
#print axioms square
#print axioms compatibility

end Patterns

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
