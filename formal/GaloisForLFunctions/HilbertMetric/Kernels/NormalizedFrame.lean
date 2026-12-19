import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalFrame

/-!
# Recognition of a normalized polynomial frame

A real matrix polynomial based at the identity with inverse given by
transpose and parameter inversion is determined by its column module.
The change between two such bases has degree zero by reversing it.
This is the finite polynomial part of the pure paraunitary model.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {A B U : PolyMatrix ι ι} {L : Family ι}

/-- Normalization and paraunitarity, tested on the punctured real line. -/
def Based (A : PolyMatrix ι ι) :=
  atScale 1 A = 1 ∧ ∀ t : ℝ, t ≠ 0 → atScale t A * (atScale t⁻¹ A)ᵀ = 1

theorem based_frame (n : ℕ) (L : Family ι) : Based (frame n L) :=
  ⟨frame_one _ _,fun _ ht => reciprocal_frame _ _ ht⟩

theorem Based.mul (a : Based A) (b : Based B) : Based (A*B) := by
  constructor
  · rw [scale_mul,a.1,b.1,mul_one]
  intro t ht
  rw [scale_mul,scale_mul,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (atScale t B),b.2 t ht,one_mul,a.2 t ht]

theorem Based.delay (a : Based A) (n : ℕ) : Based ((X:ℝ[X])^n • A) := by
  constructor
  · rw [scale_smul,eval_pow,eval_X,one_pow,one_smul,a.1]
  intro t ht
  rw [scale_smul,scale_smul,eval_pow,eval_pow,eval_X,eval_X,transpose_smul,
    smul_mul_smul_comm,← mul_pow,mul_inv_cancel₀ ht,one_pow,one_smul,a.2 t ht]

theorem Based.quotient (a : Based A) (he : A * U = B) {t : ℝ} (ht : t ≠ 0) :
    atScale t U = (atScale t⁻¹ A)ᵀ * atScale t B := by
  rw [← he,scale_mul,← Matrix.mul_assoc,mul_eq_one_comm.mp (a.2 t ht),one_mul]

theorem Based.factor (a : Based A) (b : Based B) (he : A * U = B) : Based U := by
  constructor
  · have hc := congrArg (atScale 1) he
    rwa [scale_mul,a.1,b.1,one_mul] at hc
  intro t ht
  rw [a.quotient he ht,a.quotient he (inv_ne_zero ht),inv_inv,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc (atScale t B),b.2 t ht,one_mul]
  exact mul_eq_one_comm.mp (a.2 t ht)

omit [Fintype ι] [DecidableEq ι] in
theorem constant_reversal {C D : PolyMatrix ι κ} (h : Reverses 0 C D) (t : ℝ) :
    atScale t C = atScale 1 C := by
  ext i j
  have hd := (degree_iff _ C).mpr ⟨_,h⟩ i j
  change eval t (C i j) = eval 1 (C i j)
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C,eval_C]

theorem Based.unique (a : Based A) (b : Based B) (ha : Represents A L) (hb : Represents B L) :
    A = B := by
  obtain ⟨U,hu⟩ := divides ha hb
  obtain ⟨V,hv⟩ := divides hb ha
  have hr : Reverses 0 U Vᵀ := by
    intro t ht
    rw [scale_transpose,pow_zero,one_smul,b.quotient hv ht,a.quotient hu (inv_ne_zero ht),
      inv_inv,transpose_mul,transpose_transpose]
  have he : U = 1 := by
    apply scale_ext
    exact fun t _ => (constant_reversal hr t).trans ((a.factor b hu).1.trans (scale_one t).symm)
  rwa [he,mul_one] at hu

theorem Based.canonical (a : Based A) (ha : Represents A L) (h : Depth N L) : A = frame N L :=
  a.unique (based_frame N L) ha (represents h)

theorem frame_independent {n : ℕ} (h : Depth N L) (k : Depth n L) : frame N L = frame n L :=
  (based_frame _ _).canonical (represents h) k

end
end HilbertMetric.PolynomialFrame
