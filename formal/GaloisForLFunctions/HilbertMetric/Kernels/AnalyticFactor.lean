import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticDeterminantOrder
import GaloisForLFunctions.HilbertMetric.Kernels.DiagramFactorization

/-!
# Analytic normal form at a collision

Every generically nonsingular positive analytic germ on both sides
of zero is congruent by a normalized polynomial frame to an analytic
germ nonsingular at zero. The determinant order is twice the dimension
lost by the frame. The same lost dimension bounds the precision needed.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

/-- A congruence with a middle matrix regular at the collision. -/
def Factor (G : Path ι) (Y : PolyMatrix ι ι) (H : Path ι) :=
  Entries H ∧ Nonnegative H ∧ (H 0).det ≠ 0 ∧
    ∀ t : ℝ, G t = atScale t Y * H t * (atScale t Y)ᵀ

theorem factor_order {Y : PolyMatrix ι ι} (e : Factor G Y H) {d : ℕ}
    (hy : Y.det = X^d) : detOrder G = ↑(2*d) := by
  rw [order_change e.1 hy e.2.2.2,(zero_order e.1).mpr e.2.2.1,add_zero]

theorem reduction {n : ℕ} (g : Entries G) (hp : Nonnegative G) (hn : detOrder G = ↑n) :
    ∃ Y, Based Y ∧ ∃ H, Factor G Y H := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hz : (G 0).det = 0
    · obtain ⟨M,h,hm,e,he⟩ := lower_order g hp
      obtain ⟨m,hlt,em⟩ := strict_drop hn hz he
      obtain ⟨Y,hy,H,hH⟩ := ih m hlt h hm em
      refine ⟨_,(step_based (first G)).mul hy,H,hH.1,hH.2.1,hH.2.2.1,fun t => ?_⟩
      rw [e t,hH.2.2.2 t,scale_mul,transpose_mul]
      simp only [Matrix.mul_assoc]
    exact ⟨1,based_identity,G,g,hp,hz,fun t => by rw [scale_one,transpose_one,one_mul,mul_one]⟩

theorem length_bound {L : Family ι} (h : Depth N L) : Depth (loss L) L := by
  have e : frame N L * (frame N L).adjugate =
      (X:ℝ[X])^(loss L) • (1:PolyMatrix ι ι) := by
    rw [mul_adjugate,frame_det h]
  have hl := columns_depth e
  rwa [frame_columns h] at hl

/-- The frame precision can be taken to be half the determinant order. -/
theorem factor (g : Entries G) (hp : Nonnegative G)
    (hn : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    ∃ L : Family ι, Depth (loss L) L ∧ detOrder G = ↑(2*loss L) ∧
      ∃ H, Factor G (frame (loss L) L) H := by
  have hf := finite_order.mpr hn
  obtain ⟨Y,hy,H,hH⟩ := reduction g hp (ENat.coe_toNat hf).symm
  obtain ⟨n,hn⟩ := Diagram.based_depth hy
  have hu := length_bound hn
  rw [← columns_basis hy hu] at hH
  exact ⟨_,hu,factor_order hH (frame_det hu),H,hH⟩

end LocalGram

end
end HilbertMetric.PolynomialFrame
