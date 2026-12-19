import GaloisForLFunctions.HilbertMetric.Kernels.CircleFrame

/-!
# Comparing two Gram matrices

An inequality between quadratic forms, with any finite constant on any
set of scales accumulating at zero, forces polynomial divisibility. The
adjugate selects one entry at a time. Conversely the sharp comparison
on the circle descends to the entire interval for a polynomial quotient.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology
variable [Fintype ι]

/-- A quadratic form on combinations of the labels. -/
def form (G : PolyMatrix ι ι) (t : ℝ) (x : ι → ℝ) :=
  x ⬝ᵥ (atScale t G *ᵥ x)

/-- Loewner comparison of matrix polynomials over the interval. -/
def Below (G H : PolyMatrix ι ι) (c : ℝ := 1) :=
  ∀ t : ℝ, |t| ≤ 1 → ∀ x, form G t x ≤ c ^ 2 * form H t x

theorem below_one (G H : PolyMatrix ι ι) :
    Below G H ↔ ∀ t : ℝ, |t| ≤ 1 → ∀ x, form G t x ≤ form H t x := by
  simp only [Below,one_pow,one_mul]

theorem gram_form [Fintype κ] (A : PolyMatrix ι κ) (t : ℝ) (x : ι → ℝ) :
    form (gram A) t x = sizeAt (x ᵥ* atScale t A)^2 := by
  rw [form,gram_scale,← mulVec_mulVec,mulVec_transpose,dotProduct_mulVec,size_sq_real]

omit [Fintype ι] in
theorem entry_le [Fintype κ] (x : κ → ℝ) (j : κ) : (x j)^2 ≤ sizeAt x^2 := by
  rw [size_sq_real,dotProduct]
  simpa only [sq] using Finset.single_le_sum (f := fun i => (x i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

variable [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
theorem adj_form {d : ℕ} {A : PolyMatrix ι ι} (hd : A.det = X^d) (t : ℝ) (i : ι) :
    form (gram A) t ((atScale t A.adjugate).row i) = (t^d)^2 := by
  have he : atScale t A.adjugate * atScale t A = (t^d) • 1 := by
    unfold atScale
    rw [← Matrix.map_mul,Matrix.adjugate_mul,hd]
    ext k j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    change eval t (X^d * (if k = j then 1 else 0)) = _
    rw [eval_mul,eval_pow,eval_X]
    split <;> simp
  rw [gram_form,size_sq_real]
  change ((atScale t A.adjugate * atScale t A).row i) ⬝ᵥ
    ((atScale t A.adjugate * atScale t A).row i) = _
  rw [he,dotProduct]
  simp [Matrix.one_apply,sq]

theorem divide_of_bound {A : PolyMatrix ι ι} {B : PolyMatrix ι κ} {d : ℕ}
    (hd : A.det = X^d) {c : ℝ}
    (h : ∃ᶠ t in 𝓝[≠] (0:ℝ), ∀ x, form (gram B) t x ≤ c^2 * form (gram A) t x) :
    ∃ S, A * S = B := by
  have hv (i : ι) (j : κ) : X^d ∣ (A.adjugate * B) i j := by
    apply vanishes (C := |c|)
    apply h.mono
    intro t ht
    have hx := ht ((atScale t A.adjugate).row i)
    rw [gram_form,adj_form hd] at hx
    have hb := (entry_le _ j).trans hx
    rw [← mul_pow] at hb
    have hs := sq_le_sq.mp hb
    rw [abs_mul,abs_pow,mul_comm |c|] at hs
    change |atScale t (A.adjugate * B) i j| ≤ _
    have he : atScale t (A.adjugate * B) = atScale t A.adjugate * atScale t B :=
      Matrix.map_mul
    rw [he]
    exact hs
  choose f hf using hv
  apply (solve_columns _ _).mpr
  intro j
  let x : VectorPolys ι := fun i => f i j
  have he : A.adjugate *ᵥ B.col j = (X:ℝ[X])^d • x := funext fun i => hf i j
  have hx := congrArg A.mulVec he
  rw [mulVec_mulVec,mul_adjugate,hd,smul_mulVec,one_mulVec,mulVec_smul] at hx
  exact ⟨x,funext fun i => mul_left_cancel₀ (pow_ne_zero d X_ne_zero) (congrFun hx.symm i)⟩

theorem divide_of_below {A : PolyMatrix ι ι} {B : PolyMatrix ι κ} {d : ℕ}
    (hd : A.det = X^d) {c : ℝ} (h : Below (gram B) (gram A) c) : ∃ S, A * S = B := by
  have hu := (tendsto_id.mono_left (nhdsWithin_le_nhds :
    𝓝[≠] (0:ℝ) ≤ 𝓝 0)).abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)
  exact divide_of_bound hd (c := c) (hu.frequently.mono fun t ht => h t ht.le)

/-- The bound for the boundary values of the numerator becomes a
bound for the quotient, since the denominator is unitary there. -/
theorem below_of_divide {A : PolyMatrix ι ι} {B : PolyMatrix ι κ}
    (ha : InnerRows A) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ∀ u, sizeAt (u ᵥ* atDisk z B) ≤ c * sizeAt u)
    (hs : ∃ S, A * S = B) : Below (gram B) (gram A) c := by
  obtain ⟨S,rfl⟩ := hs
  have hg : ∀ z : ℂ, ‖z‖ = 1 → ∀ u, sizeAt (u ᵥ* atDisk z S) ≤ c * sizeAt u := by
    intro z hz u
    have he : atDisk z (A*S) = atDisk z A * atDisk z S := Matrix.map_mul
    have hi := mul_eq_one_comm.mp (ha z hz)
    have hl : (atDisk z A)ᴴ * ((atDisk z A)ᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,hi]
    have hu := hb z hz (u ᵥ* (atDisk z A)ᴴ)
    rwa [he,size_orthogonal hl,vecMul_vecMul,← Matrix.mul_assoc,hi,Matrix.one_mul] at hu
  intro t ht x
  have he : atScale t (A*S) = atScale t A * atScale t S := Matrix.map_mul
  rw [gram_form,gram_form,he,← vecMul_vecMul,← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr
    (real_contraction S c hg ht _)

/-- With boundary-normalized frames every finite comparison improves
to the constant one on the whole interval. -/
theorem comparison_iff {A : PolyMatrix ι ι} {B : PolyMatrix ι κ} {d : ℕ}
    (hd : A.det = X^d) (ha : InnerRows A) (hb : InnerRows B) :
    Below (gram B) (gram A) ↔ ∃ S, A * S = B := by
  refine ⟨divide_of_below hd,below_of_divide ha zero_le_one ?_⟩
  intro z hz u
  rw [size_orthogonal (hb z hz),one_mul]

end
end HilbertMetric.PolynomialFrame
