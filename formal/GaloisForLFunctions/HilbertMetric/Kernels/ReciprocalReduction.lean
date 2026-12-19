import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalEnds

/-!
# Lowering the degree of a reciprocal metric

After dividing at both ends the two quotients are still reverses
of one another. The forward quotient is reciprocal, and restoring
the missing projection factor recovers the input exactly.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]
variable {W : Direction ι} {G B H K : PolyMatrix ι ι}

theorem quotient_scale (he : back W * G * back W = (X:ℝ[X])^2 • H)
    {t : ℝ} (ht : t ≠ 0) :
    atScale t H = atScale t⁻¹ (step W) * atScale t G * atScale t⁻¹ (step W) := by
  have hx := congrArg (atScale t) he
  rw [scale_mul,scale_mul,scaled_back _ ht,Matrix.smul_mul,smul_mul_smul_comm,
    scale_smul,eval_pow,eval_X,← sq] at hx
  exact Matrix.ext fun i j => mul_left_cancel₀ (pow_ne_zero 2 ht)
    (congrArg (fun M : Matrix ι ι ℝ => M i j) hx.symm)

theorem restore (he : back W * G * back W = (X:ℝ[X])^2 • H) :
    G = step W * H * step W := by
  apply scale_ext
  intro t ht
  have hi := reciprocal_step W ht
  rw [scale_mul,scale_mul,quotient_scale he ht,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,
    one_mul,Matrix.mul_assoc,mul_eq_one_comm.mp hi,mul_one]

theorem quotient_inverse (he : back W * G * back W = (X:ℝ[X])^2 • H)
    (h : Reciprocal (N+1) G) {t : ℝ} (ht : t ≠ 0) :
    atScale t H * atScale t⁻¹ H = 1 := by
  let a := atScale t (step W)
  let b := atScale t⁻¹ (step W)
  have hi : b * a = 1 := mul_eq_one_comm.mp (reciprocal_step W ht)
  rw [quotient_scale he ht,quotient_scale he (inv_ne_zero ht),inv_inv]
  change b * atScale t G * b * (a * atScale t⁻¹ G * a) = 1
  rw [Matrix.mul_assoc (b * _),← Matrix.mul_assoc b (a * _),← Matrix.mul_assoc b a,hi,
    one_mul,Matrix.mul_assoc b,← Matrix.mul_assoc (atScale t G),h.2.2.1 t ht,one_mul,hi]

theorem quotient_reverses (hr : Reverses (2*(N+1)) G B)
    (he : back W * G * back W = (X:ℝ[X])^2 • H)
    (hk : step W * B * step W = (X:ℝ[X])^2 • K) : Reverses (2*N) H K := by
  intro t ht
  have hx := congrArg (atScale t) hk
  rw [scale_mul,scale_mul,hr _ ht,Matrix.mul_smul,Matrix.smul_mul,scale_smul,eval_pow,
    eval_X,mul_add,mul_one,add_comm (2*N),pow_add,mul_smul] at hx
  rw [quotient_scale he (inv_ne_zero ht),inv_inv]
  exact Matrix.ext fun i j => mul_left_cancel₀ (pow_ne_zero 2 ht)
    (congrArg (fun M : Matrix ι ι ℝ => M i j) hx.symm)

/-- Strip off the unique first plane determined by G(0). -/
theorem reduce_reciprocal (h : Reciprocal (N+1) G) :
    ∃ H, Reciprocal N H ∧ G = step (initial G) * H * step (initial G) := by
  obtain ⟨B,hr⟩ := (degree_iff _ _).mp h.2.2.2
  obtain ⟨⟨H,he,hs,hp⟩,⟨K,hk,_⟩⟩ := reduce_ends h hr
  exact ⟨H,⟨hs,hp,fun _ ht => quotient_inverse he h ht,
    (degree_iff _ _).mpr ⟨K,quotient_reverses hr he hk⟩⟩,restore he⟩

end
end HilbertMetric.PolynomialFrame
