import GaloisForLFunctions.HilbertMetric.Kernels.ContactCompression
import GaloisForLFunctions.HilbertMetric.Kernels.TransitionBlocks

/-!
# Distances and transitions inside an observation fibre

The embedding preserves the least delay of every ordered pair. For
orthonormal residual coordinates it also preserves the entire
transition, including the nonvanishing map between limiting fibres.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact

variable {ρ : Test ι κ} {L H : Family κ}

theorem absorbs (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (N m : ℕ) (L H : Family κ) :
    Absorbs (cover ρ N L) (cover ρ N H) m ↔ Absorbs L H m := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := ho y
    have hh := h _ (includes_change hy N)
    rw [smul_comm,change_iff hz,map_smul] at hh
    exact hh
  · rintro h _ ⟨p,x,hx,rfl⟩
    refine ⟨X^m*p,(X:ℝ[X])^m • x,by rw [map_smul];exact h _ hx,?_⟩
    rw [smul_add,smul_comm]
    rfl

theorem isometry (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (N : ℕ) (L H : Family κ) :
    lag (cover ρ N L) (cover ρ N H) = lag L H := by
  unfold lag
  exact congrArg sInf (Set.ext fun m => absorbs hz ho N m L H)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {R : Matrix κ ι ℝ}

theorem transitions (hr : R * Rᵀ = 1) (hz : test R 1 = 0) (h : Depth N L) (k : Depth N H) :
    constant R * transition (depth (test R) h) (depth (test R) k) =
      transition h k * constant R := by
  let S := transition (depth (test R) h) (depth (test R) k)
  have he := congrArg (constant R * ·) (transition_eq (depth (test R) h) (depth (test R) k))
  rw [← Matrix.mul_assoc,compression hr hz,Matrix.mul_smul,compression hr hz,
    isometry hz (test_onto hr),Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc,smul_comm ((X:ℝ[X])^(lag L H))] at he
  have hd : frame N L * (constant R * S) = frame N L * (transition h k * constant R) := by
    rw [← Matrix.mul_assoc (frame N L) (transition h k),transition_eq,Matrix.smul_mul]
    apply Matrix.ext
    intro i j
    exact mul_left_cancel₀ (pow_ne_zero N X_ne_zero)
      (congrArg (fun M : PolyMatrix κ ι => M i j) he)
  have hm := congrArg ((frame N L).adjugate * ·) hd
  simp only [← Matrix.mul_assoc (frame N L).adjugate (frame N L),adjugate_mul,
    frame_det h,Matrix.smul_mul,Matrix.one_mul] at hm
  exact Matrix.ext fun i j => mul_left_cancel₀ (pow_ne_zero _ X_ne_zero)
    (congrArg (fun M : PolyMatrix κ ι => M i j) hm)

theorem compressed_transition (hr : R * Rᵀ = 1) (hz : test R 1 = 0)
    (h : Depth N L) (k : Depth N H) :
    push R (transition (depth (test R) h) (depth (test R) k)) = transition h k := by
  rw [push,transitions hr hz,Matrix.mul_assoc,← show constant Rᵀ = (constant R)ᵀ from transpose_map,
    test_right hr,mul_one]

end Contact

end
end HilbertMetric.PolynomialFrame
