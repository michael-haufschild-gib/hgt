import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Even moments under independent sign changes

Track cancellation in a scalar recursion before applying any norm.
One marked letter needs a second copy in the word. Extracting that
copy costs at most the number of remaining positions. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
noncomputable section

abbrev Signs (I : Type) := I → Bool
variable {I : Type} [Fintype I] [DecidableEq I]

def sign (w : Signs I) (i : I) : ℝ := if w i then -1 else 1
def marked (f : Signs I → ℝ) (i : I) (w : Signs I) := f w*sign w i
def turnOver (i : I) (w : Signs I) : Signs I := fun j => if j=i then !(w j) else w j

private theorem twice (i : I) : Function.Involutive (turnOver i) := by
  intro w
  funext j
  by_cases h : j=i <;> simp [turnOver,h]

private theorem cancel (f : Signs I → ℝ) (i : I) (hf : ∀ w, f (turnOver i w)=f w) :
    (∑ w, marked f i w)=0 := by
  let e := Function.Involutive.toPerm _ (twice i)
  have h (w) : marked f i (e w)= -marked f i w := by
    change f (turnOver i w)*sign (turnOver i w) i=_
    rw [hf]
    cases h : w i <;> simp [marked,sign,turnOver,h]
  have he := Equiv.sum_comp e (marked f i)
  simp only [h,sum_neg_distrib] at he
  linarith only [he]

def expense (x : I → ℝ) : ℕ → (Signs I → ℝ) → ℝ
  | 0, f => |∑ w, f w|
  | k+1, f => ∑ i, |x i| *expense x k (marked f i)

private theorem positive (x : I → ℝ) (k : ℕ) (f : Signs I → ℝ) : 0 ≤ expense x k f := by
  induction k generalizing f with
  | zero => exact abs_nonneg _
  | succ k ih => exact sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (ih _)

private theorem marked_twice (f : Signs I → ℝ) (i : I) :
    marked (marked f i) i=f := by
  funext w
  cases h : w i <;> simp [marked,sign,h]

private theorem marked_comm (f : Signs I → ℝ) (i j : I) :
    marked (marked f i) j=marked (marked f j) i := by
  funext w
  exact mul_right_comm ..

private theorem extract (x : I → ℝ) (i : I) (k : ℕ) (f : Signs I → ℝ)
    (hf : ∀ w, f (turnOver i w)=f w) :
    expense x (k+1) (marked f i) ≤ ((k+1:ℕ):ℝ)*|x i| *expense x k f := by
  have keep (g : Signs I → ℝ) (hg : ∀ w, g (turnOver i w)=g w) (j : I) (hj : j ≠ i) :
      ∀ w, marked g j (turnOver i w)=marked g j w := by
    intro w
    simp [marked,hg,sign,turnOver,hj]
  induction k generalizing f with
  | zero =>
    rw [expense,sum_eq_single i,marked_twice,Nat.cast_one,one_mul]
    · intro j _ hj
      rw [marked_comm,expense,cancel _ _ (keep f hf j hj),abs_zero,mul_zero]
    exact fun h => (h (mem_univ _)).elim
  | succ k ih =>
    let a := ((k+1:ℕ):ℝ)*|x i|
    let c := |x i| *expense x (k+1) f
    have h (j : I) :
        |x j| *expense x (k+1) (marked (marked f i) j) ≤
          a*(|x j| *expense x k (marked f j)) + (if j=i then c else 0) := by
      by_cases hj : j=i
      · subst j
        rw [marked_twice,if_pos rfl]
        exact le_add_of_nonneg_left (mul_nonneg (by unfold a; positivity)
          (mul_nonneg (abs_nonneg _) (positive ..)))
      rw [marked_comm,if_neg hj,add_zero,mul_left_comm a]
      exact mul_le_mul_of_nonneg_left (ih _ (keep f hf j hj)) (abs_nonneg _)
    rw [expense]
    apply (sum_le_sum (s:=univ) fun j _ => h j).trans_eq
    rw [sum_add_distrib,←mul_sum,sum_ite_eq' _ i,if_pos (mem_univ i)]
    change a*expense x (k+1) f+c=_
    unfold a c
    rw [Nat.cast_succ (k+1)]
    ring

def variance (x : I → ℝ) := ∑ i, (x i)^2

private theorem pair (x : I → ℝ) (k : ℕ) :
    expense x (k+1+1) 1 ≤ ((k+1:ℕ):ℝ)*variance x*expense x k 1 := by
  rw [expense,variance,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (extract x i k 1 (fun _ => rfl)) (abs_nonneg _)).trans_eq
  rw [←sq_abs (x i)]
  ring

theorem even_expense (x : I → ℝ) (r : ℕ) :
    expense x (2*r) 1 ≤ (Fintype.card (Signs I):ℝ)*(2*r*variance x)^r := by
  have hv : 0 ≤ variance x := sum_nonneg fun _ _ => sq_nonneg _
  have h (k : ℕ) (hk : k ≤ r) :
      expense x (2*k) 1 ≤ (Fintype.card (Signs I):ℝ)*(2*r*variance x)^k := by
    induction k with
    | zero => simp [expense]
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega]
      have he : ((2*k+1:ℕ):ℝ) ≤ 2*r := by exact_mod_cast (show 2*k+1 ≤ 2*r by omega)
      apply (pair ..).trans
      exact (mul_le_mul (mul_le_mul_of_nonneg_right he hv) (ih (by omega))
        (positive ..) (by positivity)).trans_eq (by rw [pow_succ];ring)
  exact h r le_rfl

section
variable {B : Type} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B]

def signed (x : I → ℝ) (w : Signs I) (i : I) := sign w i*x i
def series (A : I → B) (x : I → ℝ) := ∑ i, x i • A i
def coefficient (A : I → B) (x : I → ℝ) (k : ℕ) (f : Signs I → ℝ) :=
  ∑ w, f w • series A (signed x w)^k

theorem recurse (A : I → B) (x : I → ℝ) (k : ℕ) (f : Signs I → ℝ) :
    coefficient A x (k+1) f =
      ∑ i, x i • (coefficient A x k (marked f i)*A i) := by
  simp only [coefficient,pow_succ,series,mul_sum,smul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,smul_smul,smul_smul]
  congr 1
  unfold marked signed
  ring

theorem majorize {A : I → B} (ha : ∀ i, ‖A i‖ ≤ 1) (x : I → ℝ)
    (k : ℕ) (f : Signs I → ℝ) : ‖coefficient A x k f‖ ≤ expense x k f := by
  induction k generalizing f with
  | zero =>
    simp only [coefficient,pow_zero,←sum_smul,norm_smul,Real.norm_eq_abs,norm_one,mul_one,expense]
    exact le_rfl
  | succ k ih =>
    rw [recurse,expense]
    refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ha i)).trans (ih _))) (abs_nonneg _)

/-- Average the even powers first. No commutation of the letters is used. -/
theorem even_sum {A : I → B} (ha : ∀ i, ‖A i‖ ≤ 1) (x : I → ℝ) (r : ℕ) :
    ‖∑ w, series A (signed x w)^(2*r)‖ ≤ (Fintype.card (Signs I):ℝ)*(2*r*variance x)^r := by
  simpa only [coefficient,Pi.one_apply,one_smul] using
    (majorize ha x (2*r) 1).trans (even_expense x r)

end
#print axioms even_sum

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
