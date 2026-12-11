import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Bidiagonal

/-! # Leading signed minors in an orthogonal frame -/

open Matrix Finset Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K r : ℕ}

private theorem corner_mul_transpose (h : r ≤ K) (A B : Square K) :
    corner h (A * (lower B)ᵀ) = corner h A * (corner h (lower B))ᵀ := by
  have he := congrArg Matrix.transpose (corner_lower_mul h B Aᵀ)
  have ht (M : Square K) : (corner h M)ᵀ = corner h Mᵀ := rfl
  simpa only [transpose_mul,ht,transpose_transpose] using he

/-- Undoing both triangular changes of basis commutes with taking corners. -/
theorem corner_transfer (h : r ≤ K) {A B : Square K} (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (y : Fin K → ℝ) :
    corner h (A * diagonal y * Bᵀ) = corner h (lower A) *
      corner h (transfer A B y) * (corner h (lower B))ᵀ := by
  rw [← corner_lower_mul,← corner_mul_transpose,lower_transfer B y ha,
    Matrix.mul_assoc (A * diagonal y),← transpose_mul,lower_frame hb]

theorem corner_moments (h : r ≤ K) (d : Fin K → ℝ) {w : Fin K → ℝ}
    (hw : ∀ i, 0 < w i) (x : Fin K → Bool) :
    moments r d w x = corner h (evenRows d w * diagonal (spin x) * (oddRows d w)ᵀ) := by
  ext i j
  rw [corner,submatrix_apply,Matrix.mul_apply,moments,of_apply]
  apply sum_congr rfl
  intro k _
  rw [mul_diagonal,transpose_apply,even_entry,odd_entry]
  change _ = ((d k ^ 2)^i.val * √(w k) * spin x k) * ((d k ^ 2)^j.val * √(w k) * d k)
  calc
    _ = (d k ^ 2)^i.val * (d k ^ 2)^j.val * d k * spin x k * (√(w k))^2 := by
      rw [Real.sq_sqrt (hw k).le]
    _ = _ := by ring

def normalization (h : r ≤ K) (d w : Fin K → ℝ) : ℝ :=
  (corner h (lower (evenRows d w))).det * (corner h (lower (oddRows d w))).det

def compression (h : r ≤ K) (d w : Fin K → ℝ) (x : Fin K → Bool) : ℝ :=
  (corner h (transfer (evenRows d w) (oddRows d w) (spin x))).det

theorem normalization_ne (h : r ≤ K) {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (hw : ∀ i, 0 < w i) :
    normalization h d w ≠ 0 :=
  mul_ne_zero (det_corner_lower (det_even hi hw) h) (det_corner_lower (det_odd hd hi hw) h)

/-- The dependence on the sign configuration is entirely in the minor. -/
theorem det_moments (h : r ≤ K) {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (hw : ∀ i, 0 < w i) (x : Fin K → Bool) :
    (moments r d w x).det = normalization h d w * compression h d w x := by
  rw [corner_moments h d hw,corner_transfer h (det_even hi hw) (det_odd hd hi hw),
    det_mul,det_mul,det_transpose,normalization,compression]
  ring

theorem polynomial_compression (h : r ≤ K) {d : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (T : Finset (Fin K))
    (c : (Fin K → Bool) → ℝ) {t : ℝ} (hw : ∀ i, 0 < masses T t i) :
    eval t (response r d T c) =
      normalization h d (masses T t) * ∑ x, c x * compression h d (masses T t) x := by
  rw [eval_response,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [det_moments h hd hi hw]
  ring

#print axioms polynomial_compression
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
