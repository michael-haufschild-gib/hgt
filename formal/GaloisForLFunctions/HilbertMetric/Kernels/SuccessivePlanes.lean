import GaloisForLFunctions.HilbertMetric.Kernels.ConstantDirections

/-!
# Consecutive projections detect coupling

The extracted planes project onto their predecessors. Consequently
two successive orthogonal projections commute precisely when the earlier
plane is contained in the later one. The family admits every term of each
of its elements separately exactly when these local tests all pass.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

theorem projection_product {U V : Direction ι} (h : U ≤ V) :
    projector V * projector U = projector U := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec]
  exact proj_eq V (h (proj_in _ _))

theorem projection_swap {U V : Direction ι} (h : U ≤ V) :
    projector U * projector V = projector V * projector U := by
  have he := congrArg Matrix.transpose (projection_product h)
  rw [transpose_mul,symmetric,symmetric] at he
  exact he.trans (projection_product h).symm

theorem successive (L : Family ι) :
    projector (value L) * projector (value (peel L)) =
        projector (value (peel L)) * projector (value L) ↔
      value L ≤ value (peel L) := by
  refine ⟨?_,projection_swap⟩
  intro he v hv
  obtain ⟨w,hw,rfl⟩ := covers hv
  have hx := congrArg (fun M : Matrix ι ι ℝ => M *ᵥ w) he
  rw [← mulVec_mulVec,← mulVec_mulVec,proj_eq _ hw] at hx
  rw [hx]
  exact proj_in _ _

def planes (L : Family ι) (j : ℕ) := value (peel^[j] L)

theorem planes_succ (L : Family ι) (j : ℕ) :
    planes L (j+1) = planes (peel L) j := by
  rw [planes,Function.iterate_succ_apply,planes]

theorem split_next (h : Depth N L) :
    Split L ↔ value L ≤ value (peel L) ∧ Split (peel L) := by
  rw [split_step h]
  constructor
  · exact fun ⟨hc,hp⟩ =>
      ⟨fun _ ⟨x,hx,he⟩ => ⟨_,(pure_shift h hc _).mpr (h.1 _ _ hx),he⟩,hp⟩
  · rintro ⟨hv,hp⟩
    refine ⟨fun v hL => ?_,hp⟩
    have hx := (in_peel _ _).mp (hp.constants v (hv hL))
    rwa [constant_step hL] at hx

theorem split_iff_nested (h : Depth N L) :
    Split L ↔ ∀ j < N, planes L j ≤ planes L (j+1) := by
  induction N generalizing L with
  | zero =>
    rw [h.zero]
    exact iff_of_true (fun _ _ _ => trivial) (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
  | succ n ih =>
    rw [split_next h,ih h.peel_depth]
    constructor
    · rintro ⟨h0,hs⟩ (_|j) hj
      · exact h0
      · rw [planes_succ,planes_succ L]
        exact hs j (Nat.succ_lt_succ_iff.mp hj)
    · intro hn
      refine ⟨hn 0 (Nat.zero_lt_succ _),fun j hj => ?_⟩
      have he := hn (j+1) (Nat.succ_lt_succ hj)
      rwa [planes_succ,planes_succ L] at he

theorem split_iff_commuting (h : Depth N L) :
    Split L ↔ ∀ j < N, projector (planes L j) * projector (planes L (j+1)) =
      projector (planes L (j+1)) * projector (planes L j) := by
  rw [split_iff_nested h]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  unfold planes
  rw [Function.iterate_succ_apply',successive]

end
end HilbertMetric.PolynomialFrame
