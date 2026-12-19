import GaloisForLFunctions.HilbertMetric.Kernels.ColumnFamilies

/-!
# Complementary frames

For a normalized frame Y of precision N there is a normalized
polynomial frame W with YW = WY = X^N I. Taking this complement
twice returns the original column family, with no change of basis.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {A B : PolyMatrix ι ι}

def complementFrame (N : ℕ) (L : Family ι) := (reversedFrame N L)ᵀ

theorem frame_complete (N : ℕ) (L : Family ι) :
    frame N L * complementFrame N L = (X:ℝ[X])^N • (1:PolyMatrix ι ι) := by
  apply scale_ext
  intro t ht
  rw [complementFrame,scale_mul,scale_transpose,reversed_frame N L t ht,transpose_smul,
    Matrix.mul_smul,reciprocal_frame N L ht,scale_smul,scale_one,eval_pow,eval_X]

theorem based_identity : Based (1:PolyMatrix ι ι) := by
  refine ⟨scale_one _,fun t _ => ?_⟩
  rw [scale_one,scale_one,transpose_one,one_mul]

theorem based_complement (N : ℕ) (L : Family ι) : Based (complementFrame N L) :=
  (based_frame _ _).factor (based_identity.delay _) (frame_complete N L)

theorem complete_frame (N : ℕ) (L : Family ι) :
    complementFrame N L * frame N L = (X:ℝ[X])^N • (1:PolyMatrix ι ι) := by
  apply (based_frame N L).cancel
  rw [← Matrix.mul_assoc,frame_complete,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]

def complementFamily (N : ℕ) (L : Family ι) := columns (complementFrame N L)

theorem complement_depth (N : ℕ) (L : Family ι) : Depth N (complementFamily N L) :=
  columns_depth (complete_frame N L)

theorem frame_complement (N : ℕ) (L : Family ι) :
    frame N (complementFamily N L) = complementFrame N L :=
  columns_basis (based_complement _ _) (complement_depth N L)

theorem complement_twice (N : ℕ) (L : Family ι) :
    complementFrame N (complementFamily N L) = frame N L := by
  apply (based_complement N L).cancel
  rw [complete_frame,← frame_complement N L,frame_complete]

theorem complement_involution (h : Depth N L) :
    complementFamily N (complementFamily N L) = L := by
  rw [complementFamily,complement_twice,frame_columns h]

theorem Based.precision (a : Based A) :
    Depth N (columns A) ↔ ∀ i j, (A i j).natDegree ≤ N := by
  rw [degree_iff]
  constructor
  · intro h
    have he := columns_basis a h
    rw [← he]
    exact ⟨_,reversed_frame _ _⟩
  rintro ⟨B,hb⟩
  apply columns_depth (B := Bᵀ)
  apply scale_ext
  intro t ht
  rw [scale_mul,scale_transpose,hb t ht,transpose_smul,Matrix.mul_smul,a.2 t ht,scale_smul,
    eval_pow,eval_X,scale_one]

end
end HilbertMetric.PolynomialFrame
