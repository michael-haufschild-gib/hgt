import GaloisForLFunctions.HTGeometry.Distinctions.PositiveGluing

/-!
# Eliminating one reading from integer balance equations

Balance is expressed by homogeneous equations with integer entries.
The unknown weights may belong to any abelian group. Eliminating one
column uses integer combinations of rows, with no division.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Balance

open Finset

variable {J K R : Type*} [Fintype J] [AddCommGroup R] {A : K → J → ℤ}
  {x z : J → R} {y : J → ℤ} {i j : J} {k : K}

def test (p : J → ℤ) (x : J → R) := ∑ i, p i • x i

def Balanced (A : K → J → ℤ) (x : J → R) := ∀ k, test (A k) x = 0

def used {R : Type*} [Zero R] (x : J → R) := {j | x j ≠ 0}

def spike (i : J) (r : R) (j : J) := if i = j then r else 0

def strike (A : K → J → ℤ) (k : K) (i : J) (l : K) (j : J) :=
  A k i * A l j - A l i * A k j

def eraseAt (x : J → R) (i j : J) := if i = j then 0 else x j

def restore (A : K → J → ℤ) (k : K) (i : J) (x : J → R) :=
  A k i • x - spike i (test (A k) x)

theorem test_sub (p : J → ℤ) (x z : J → R) : test p (x-z) = test p x - test p z := by
  simp only [test,Pi.sub_apply,smul_sub,sum_sub_distrib]

theorem test_scale (p : J → ℤ) (x : J → R) (m : ℤ) : test p (m • x) = m • test p x := by
  unfold test
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,← mul_zsmul,mul_comm, mul_zsmul]

theorem test_spike (p : J → ℤ) (i : J) (r : R) : test p (spike i r) = p i • r := by
  unfold test
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [spike,if_pos rfl]
  intro j _ d
  rw [spike,if_neg d.symm,smul_zero]

theorem test_strike (A : K → J → ℤ) (k : K) (i : J) (l : K) (x : J → R) :
    test (strike A k i l) x = A k i • test (A l) x - A l i • test (A k) x := by
  unfold test
  rw [Finset.smul_sum,Finset.smul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [strike,sub_smul,mul_zsmul,mul_zsmul]

theorem Balanced.strike_out (s : Balanced A x) (k : K) (i : J) :
    Balanced (strike A k i) (eraseAt x i) := by
  intro l
  have v : test (strike A k i l) x = 0 := by rw [test_strike,s,s,smul_zero,smul_zero,sub_self]
  refine Eq.trans ?_ v
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j
    simp only [strike,mul_comm (A k i),sub_self,zero_smul]
  rw [eraseAt,if_neg e]

theorem Balanced.restore (s : Balanced (strike A k i) x) :
    Balanced A (Balance.restore A k i x) := by
  intro l
  rw [Balance.restore,test_sub,test_scale,test_spike,← test_strike]
  exact s l

theorem Balanced.scale (s : Balanced A x) (m : ℤ) : Balanced A (m • x) :=
  fun k => by rw [test_scale,s,smul_zero]

theorem Balanced.sub (s : Balanced A x) (t : Balanced A z) : Balanced A (x-z) :=
  fun k => by rw [test_sub,s,t,sub_self]

theorem Balanced.replace_unit (s : Balanced A y) (r : R) :
    Balanced A (fun j => y j • r) := by
  intro k
  have t : (∑ j, A k j * y j) = 0 := by simpa only [test,zsmul_eq_mul,Int.cast_id] using s k
  unfold test
  simp only [← mul_zsmul,← Finset.sum_smul,t,zero_smul]

#print axioms test_strike
#print axioms Balanced.strike_out
#print axioms Balanced.restore
#print axioms Balanced.replace_unit

end Balance

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
