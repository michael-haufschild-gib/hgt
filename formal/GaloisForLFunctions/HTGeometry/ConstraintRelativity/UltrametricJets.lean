import GaloisForLFunctions.HilbertMetric.Kernels.SiteInputs

/-!
# Encoding finite ultrametrics by polynomial jets

At coefficient j write the name of the open ball of radius N−j.
The first coefficient where two names differ determines the least
shift making their difference divisible by X^N. The names are
positive to give two units in the later three-branch construction.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial
namespace Balls

variable {κ : Type*} [Fintype κ] {N : ℕ} {d : κ → κ → ℕ}

def ball (N : ℕ) (d : κ → κ → ℕ) (i : κ) (j : ℕ) :=
  Finset.univ.filter fun k => d i k + j < N

theorem ball_eq (z : ∀ i, d i i = 0) (s : ∀ i k, d i k = d k i)
    (u : ∀ i k l, d i l ≤ max (d i k) (d k l))
    (i k : κ) {j : ℕ} (hj : j < N) :
    ball N d i j = ball N d k j ↔ d i k + j < N := by
  have h (x y l : κ) (hy : d x y + j < N) (hl : d y l + j < N) :
      d x l + j < N := by
    have := u x y l
    omega
  constructor
  · intro e
    have hm : k ∈ ball N d i j := by
      rw [e]
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,z,zero_add,hj]
    exact (Finset.mem_filter.mp hm).2
  intro e
  ext l
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨h _ _ _ (by rw [s k i];exact e),h _ _ _ e⟩

def label (b : Finset κ) : ℝ := ((Fintype.equivFin (Finset κ) b).val : ℝ) + 1

theorem label_injective : Function.Injective (label (κ := κ)) := by
  intro b c e
  apply (Fintype.equivFin (Finset κ)).injective
  apply Fin.ext
  unfold label at e
  exact Nat.cast_injective (R := ℝ) (add_right_cancel e)

def code (N : ℕ) (d : κ → κ → ℕ) (i : κ) : ℝ[X] :=
  ∑ j ∈ Finset.range N, monomial j (label (ball N d i j))

theorem digit (d : κ → κ → ℕ) (i : κ) {j : ℕ} (hj : j < N) :
    (code N d i).coeff j = label (ball N d i j) := by
  simp [code,coeff_monomial,hj]

theorem positive (d : κ → κ → ℕ) (i : κ) (hn : 0 < N) :
    0 < (code N d i).coeff 0 := by
  rw [digit d i hn,label]
  positivity

/-- Agreement of low coefficients, after any delay. -/
theorem realizes (z : ∀ i, d i i = 0) (s : ∀ i k, d i k = d k i)
    (u : ∀ i k l, d i l ≤ max (d i k) (d k l))
    (b : ∀ i k, d i k ≤ N) (i k : κ) (m : ℕ) :
    (X : ℝ[X])^N ∣ X^m * (code N d i - code N d k) ↔ d i k ≤ m := by
  rw [X_pow_dvd_iff]
  have he (j : ℕ) (hj : j < N) :
      (code N d i - code N d k).coeff j = 0 ↔ d i k + j < N := by
    rw [coeff_sub,sub_eq_zero,digit d i hj,digit d k hj,label_injective.eq_iff,
      ball_eq z s u i k hj]
  constructor
  · intro e
    by_contra! h
    have ht := b i k
    have hc := e (N-1) (by omega)
    rw [coeff_X_pow_mul',if_pos (show m ≤ N-1 by omega),he _ (by omega)] at hc
    omega
  intro h j hj
  rw [coeff_X_pow_mul']
  split
  · rw [he _ (by omega)]
    omega
  rfl

end Balls

end
end HTGeometry.ConstraintRelativity.ThreeBranches
