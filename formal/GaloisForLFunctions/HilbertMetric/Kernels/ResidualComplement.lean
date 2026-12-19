import GaloisForLFunctions.HilbertMetric.Kernels.ContactCompression
import GaloisForLFunctions.HilbertMetric.Kernels.ColumnFamilies

/-!
# The complementary part of the hidden system

Projection onto the kernel of the residual test sends any covered
family to any other. It intertwines all their frames. On this
complement every transition acts by the required delay alone.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Contact

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R : Matrix κ ι ℝ} {L H : Family κ}

omit [DecidableEq κ] [Fintype ι] in
theorem constant_difference (R : Matrix κ ι ℝ) :
    constant (1 - Rᵀ * R) = 1 - constant Rᵀ * constant R := by
  unfold constant
  rw [Matrix.map_sub _ (map_sub C),Matrix.map_one _ (map_zero C) (map_one C),Matrix.map_mul]

theorem complementary (hr : R * Rᵀ = 1) (hz : test R 1 = 0) (N : ℕ) (L H : Family κ) :
    Preserves (1 - Rᵀ * R) (cover (test R) N L) (cover (test R) N H) := by
  rintro _ ⟨f,y,_,rfl⟩
  have hc : constant (1 - Rᵀ * R) *ᵥ common f = common f := by
    rw [constant_difference,sub_mulVec,one_mulVec,← mulVec_mulVec,← test_apply R,
      kills_common hz,mulVec_zero,sub_zero]
  rw [mulVec_add,hc,mulVec_smul]
  apply Submodule.add_mem _ (includes_base _ _ _ _)
  apply includes_change
  rw [test_apply,constant_difference,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,test_right hr,Matrix.one_mul,sub_self,zero_mulVec]
  exact H.zero_mem

theorem complementary_frame (hr : R * Rᵀ = 1) (hz : test R 1 = 0) (N : ℕ) (L H : Family κ) :
    constant (1 - Rᵀ * R) * frame (2*N) (cover (test R) N L) =
      frame (2*N) (cover (test R) N H) * constant (1 - Rᵀ * R) := by
  apply frame_between (complementary hr hz N L H)
  rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  exact complementary hr hz _ _ _

theorem complementary_transfer (hr : R * Rᵀ = 1) (hz : test R 1 = 0)
    {U : PolyMatrix ι ι} {m : ℕ}
    (he : frame (2*N) (cover (test R) N L) * U =
      (X:ℝ[X])^m • frame (2*N) (cover (test R) N H)) :
    constant (1 - Rᵀ * R) * U = (X:ℝ[X])^m • constant (1 - Rᵀ * R) := by
  apply (based_frame (2*N) (cover (test R) N H)).cancel
  rw [← Matrix.mul_assoc,← complementary_frame hr hz N L H,Matrix.mul_assoc,he,mul_smul_comm,
    complementary_frame hr hz N H H,mul_smul_comm]

end Contact

end
end HilbertMetric.PolynomialFrame
