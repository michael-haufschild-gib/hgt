import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Counting repeated shadows of a discrete box -/

open Finset
open scoped Pointwise
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
noncomputable section

/-- The first pair of fibers gives one difference, each additional
pair of levels in the two fibers gives two more. -/
def weight (j : ℕ) := if j = 0 then 1 else 2

private theorem partial_weight (m : ℕ) :
    ∑ j ∈ range m, weight j = 2*m-1 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ']
    simp only [weight, Nat.succ_ne_zero, ↓reduceIte, sum_const,card_range,smul_eq_mul]
    omega

theorem layer_cauchy (k : ℕ) (x : ℕ → ℕ) :
    2 * (∑ j ∈ range k, x j)^2 ≤ (k+1)*∑ j ∈ range k, weight j * (x j)^2 := by
  let f : ℕ → ℕ := fun j => 1 + if j = 0 then 1 else 0
  have hf : ∑ j ∈ range k, f j ≤ k+1 := by
    simp only [f,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,sum_ite_eq']
    split <;> omega
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range k)
    (r := fun j => 2*x j) (f := f) (g := fun j => 2*(weight j*x j^2))
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (by
      intro j _
      by_cases hj : j = 0 <;> simp only [f,weight,hj,↓reduceIte] <;> exact le_of_eq (by ring))
  rw [←mul_sum,←mul_sum] at h
  have h' := h.trans (Nat.mul_le_mul_right _ hf)
  rw [mul_pow,show (2:ℕ)^2 = 4 by norm_num,mul_left_comm (k+1)] at h'
  omega

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Word (I : Type) := I → ℤ

def drop (i : I) (x : Word I) := Function.update x i (0:ℤ)

def slice (s : Finset (Word I)) (i : I) (a : Word I) := s.filter fun x => drop i x = a

def shadow (s : Finset (Word I)) (i : I) (j : ℕ) :=
  (s.image (drop i)).filter fun a => j < (slice s i a).card

theorem sum_slice (s : Finset (Word I)) (i : I) :
    ∑ a ∈ s.image (drop i), (slice s i a).card = s.card := by
  unfold slice
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
  exact fun _ hx => mem_image_of_mem _ hx

theorem sum_shadow (s : Finset (Word I)) (i : I) (k : ℕ)
    (h : ∀ a, (slice s i a).card ≤ k) :
    ∑ j ∈ range k, (shadow s i j).card = s.card := by
  simp only [shadow,card_filter]
  rw [sum_comm,←sum_slice s i]
  refine sum_congr rfl (fun a _ => ?_)
  have he : (range k).filter (fun j => j < (slice s i a).card) = range (slice s i a).card := by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun hj => hj.trans_le (h a))
  rw [←card_filter,he,card_range]

theorem weighted_shadow (s : Finset (Word I)) (i : I) (k : ℕ) :
    ∑ j ∈ range k, weight j * (shadow s i (2*j)).card ≤ s.card := by
  simp only [shadow,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,←sum_slice s i]
  refine sum_le_sum (fun a _ => ?_)
  let n := (slice s i a).card
  have he : (range k).filter (fun j => 2*j < n) = range (min k ((n+1)/2)) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  change ∑ j ∈ range k, (if 2*j < n then weight j else 0) ≤ n
  rw [← sum_filter,he,partial_weight]
  omega

#print axioms weighted_shadow
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
