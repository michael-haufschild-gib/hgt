import GaloisForLFunctions.HilbertMetric.Kernels.ReadingTails
import GaloisForLFunctions.HilbertMetric.Kernels.ProductMetric

/-!
# Algebra laws above a fixed one-site deletion

Among polynomial submodules, enlarging a law without enlarging
the outside record automatically respects multiplication. The
interval above any given point has one member at each lower level.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

theorem coarsening (h : Depth N L) (k : Depth n H)
    (a : AlgebraMetric (metric N L)) (e : outside i L = outside i H) (hle : L ≤ H) :
    AlgebraMetric (metric n H) := by
  obtain ⟨hu,hm⟩ := (algebra_metric h).mp a
  refine (algebra_metric k).mpr ⟨hle hu,?_⟩
  have hs (v : VectorPolys ι) (p : ℝ[X]) (hp : p • mark i ∈ H) :
      v * (p • mark i) ∈ H := by
    rw [isolate_multiple,smul_comm p (v i)]
    exact k.1 _ _ hp
  intro v hv w hw
  obtain ⟨x,hx,p,rfl⟩ := (relative _ _ _).mp e.ge v hv
  obtain ⟨y,hy,q,rfl⟩ := (relative _ _ _).mp e.ge w hw
  have hp : p • mark i ∈ H := by simpa only [add_sub_cancel_left] using H.sub_mem hv (hle hx)
  have hq : q • mark i ∈ H := by simpa only [add_sub_cancel_left] using H.sub_mem hw (hle hy)
  rw [add_mul,mul_add x,mul_comm (p • mark i)]
  exact H.add_mem (H.add_mem (hle (hm _ hx _ hy)) (hs x q hq)) (hs _ p hp)

theorem ancestor_algebra (h : Depth N L) (a : AlgebraMetric (metric N L)) (i : ι) (m : ℕ) :
    AlgebraMetric (metric N (ancestor i L m)) :=
  coarsening h (ancestor_depth h i m) a (ancestor_outside i L m).symm (below_ancestor i L m)

theorem coarsening_iff (k : Depth n H) (u : Depth m U)
    (e : outside i L = outside i H) (hl : L ≤ H) (hu : L ≤ U) :
    H ≤ U ↔ level i U ≤ level i H := by
  refine ⟨fun h => level_anti k i h,fun h => ?_⟩
  exact (ancestor_class k e hl).le.trans ((ancestor_le u L i _).mpr ⟨hu,h⟩)

theorem chain (k : Depth n H) (u : Depth m U)
    (e : outside i L = outside i H) (f : outside i L = outside i U)
    (hl : L ≤ H) (hu : L ≤ U) : H ≤ U ∨ U ≤ H :=
  (le_total (level i U) (level i H)).imp
    (coarsening_iff k u e hl hu).mpr (coarsening_iff u k f hu hl).mpr

theorem at_level (h : Depth N L) (i : ι) (hm : m ≤ level i L) :
    ∃! U, Depth N U ∧ outside i U = outside i L ∧ L ≤ U ∧ level i U = m := by
  refine ⟨ancestor i L m,⟨ancestor_depth h i m,ancestor_outside _ _ _,below_ancestor _ _ _,
    (ancestor_level h i m).trans (min_eq_left hm)⟩,?_⟩
  rintro H ⟨k,e,hl,u⟩
  exact (ancestor_class k e.symm hl).trans (congrArg (ancestor i L) u)

end Deletion

end
end HilbertMetric.PolynomialFrame
