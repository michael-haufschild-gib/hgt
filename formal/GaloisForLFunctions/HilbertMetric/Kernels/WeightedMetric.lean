import GaloisForLFunctions.HilbertMetric.Kernels.BilinearMetric

/-!
# The diagonal metrics and the filtration of an operation

At each coordinate prescribe the first admissible exponent. A fixed
bilinear tensor respects the metrics exactly when every nonzero
structure coefficient respects the sum of the two input exponents
and its ordinary linear norm on the tensor product is controlled.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable {ν : Type*} [DecidableEq ι]

def delay (d : ι → ℕ) : PolyMatrix ι ι := diagonal fun i => X ^ d i

def weights (d : ι → ℕ) : PolyMatrix ι ι := diagonal fun i => X ^ (2 * d i)

theorem delay_disk (d : ι → ℕ) (z : ℂ) :
    atDisk z (delay d) = diagonal (fun i => z ^ d i) := by
  ext i j
  simp only [atDisk,delay,Matrix.map_apply,diagonal_apply]
  split
  · change eval₂ Complex.ofRealHom z (X^d i) = _
    rw [eval₂_pow,eval₂_X]
  · exact map_zero _

theorem delay_one (d : ι → ℕ) : atScale 1 (delay d) = 1 := by
  ext i j
  simp only [atScale,delay,Matrix.map_apply,diagonal_apply,Matrix.one_apply]
  split
  · change eval 1 (X^d i) = _
    rw [eval_pow,eval_X,one_pow]
  · exact map_zero _

variable [Fintype ι]

theorem delay_det (d : ι → ℕ) : (delay d).det = X ^ ∑ i, d i := by
  rw [delay,det_diagonal,Finset.prod_pow_eq_pow_sum]

theorem delay_gram (d : ι → ℕ) : gram (delay d) = weights d := by
  rw [gram,delay,diagonal_transpose,diagonal_mul_diagonal,weights]
  simp only [two_mul,pow_add]

theorem delay_inner (d : ι → ℕ) : InnerRows (delay d) := by
  intro z hz
  have hp : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj',hz,Complex.ofReal_one,one_pow]
  have he : (diagonal (fun i => z^d i))ᴴ = diagonal (fun i => star (z^d i)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp only [conjTranspose_apply,diagonal_apply_eq]
    · simp only [conjTranspose_apply,diagonal_apply,if_neg h,if_neg (Ne.symm h),star_zero]
  rw [delay_disk,he,diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply,star_pow,← mul_pow,hp,one_pow,Matrix.one_apply]

variable [DecidableEq κ] [Fintype κ]

theorem delay_division (d : ι → ℕ) (e : κ → ℕ) (R : Matrix ι κ ℝ) :
    (∃ S, delay d * S = constant R * delay e) ↔ ∀ i j, R i j ≠ 0 → d i ≤ e j := by
  have hd : (∃ S, delay d * S = constant R * delay e) ↔
      ∀ i j, (X:ℝ[X])^d i ∣ C (R i j) * X^e j := by
    constructor
    · rintro ⟨S,hs⟩ i j
      have he := congrArg (fun M : PolyMatrix ι κ => M i j) hs
      change (delay d * S) i j = (constant R * delay e) i j at he
      rw [delay,delay,diagonal_mul,mul_diagonal] at he
      exact ⟨_,he.symm⟩
    · intro h
      choose f hf using h
      refine ⟨Matrix.of f,Matrix.ext fun i j => ?_⟩
      rw [delay,delay,diagonal_mul,mul_diagonal]
      exact (hf i j).symm
  rw [hd]
  constructor
  · intro h i j hij
    by_contra! hn
    have hz := X_pow_dvd_iff.mp (h i j) _ hn
    rw [coeff_C_mul_X_pow,if_pos rfl] at hz
    exact hij hz
  · intro h i j
    rw [X_pow_dvd_iff]
    intro k hk
    rw [coeff_C_mul_X_pow]
    split
    · subst k
      by_contra hn
      exact hk.not_ge (h i j hn)
    · rfl

theorem weighted_linear (d : ι → ℕ) (e : κ → ℕ) (R : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Below (push R (weights e)) (weights d) c ↔
      Controls R c ∧ ∀ i j, R i j ≠ 0 → d i ≤ e j := by
  rw [← delay_gram,← delay_gram,exact_bound (delay_det _) (delay_inner _) (delay_inner _)
    (delay_one _) (delay_one _) _ hc,delay_division]

omit [Fintype ι] [Fintype κ] in
theorem weight_tensor (d : ι → ℕ) (e : κ → ℕ) :
    kronecker (weights d) (weights e) = weights (fun p : ι × κ => d p.1 + e p.2) := by
  unfold weights kronecker
  rw [diagonal_kronecker_diagonal]
  simp only [mul_add,pow_add]

theorem weighted_bilinear [Fintype ν] [DecidableEq ν] (d : ν → ℕ) (e : ι → ℕ) (f : κ → ℕ)
    (R : Matrix ν (ι × κ) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Below (push R (kronecker (weights e) (weights f))) (weights d) c ↔
      Controls R c ∧ ∀ i j k, R i (j,k) ≠ 0 → d i ≤ e j + f k := by
  rw [weight_tensor,weighted_linear _ _ _ hc]
  exact and_congr_right' ⟨fun h i j k => h i (j,k),fun h i p => h i p.1 p.2⟩

end
end HilbertMetric.PolynomialFrame
