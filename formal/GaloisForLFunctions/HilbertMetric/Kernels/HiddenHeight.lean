import GaloisForLFunctions.HilbertMetric.Kernels.DeletionTree

/-!
# Height and common state space

Height above the compatible envelope is both the dimension of
discrepancies missed by every deletion and the common delay
required to enter the law from its envelope.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

def height (L : Family ι) := finrank ℝ (⨅ i, Memory.plane L i : Submodule ℝ (State L))

theorem height_loss (h : Depth N L) :
    loss (compatible L) + height L = loss L := by
  letI := h.finite
  let P : State L →ₗ[ℝ] State (compatible L) :=
    L.mapQ (compatible L) LinearMap.id (below_compatible L)
  have hs : Function.Surjective P := by
    intro v
    obtain ⟨x,rfl⟩ := (compatible L).mkQ_surjective v
    exact ⟨L.mkQ x,rfl⟩
  have hk : LinearMap.ker P = ⨅ i, Memory.plane L i := by
    ext v
    obtain ⟨x,rfl⟩ := L.mkQ_surjective v
    rw [LinearMap.mem_ker,← in_compatible]
    exact Submodule.Quotient.mk_eq_zero _
  have e := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,hk] at e
  exact e

variable [Nonempty ι]

theorem remaining (h : Depth N L) :
    lag L (compatible L) = height L := by
  have e := distance h (compatible_depth h) (same_root L (Classical.arbitrary ι))
  rw [sup_eq_right.mpr (below_compatible L)] at e
  have f := height_loss h
  omega

theorem common_height (h : Depth N L) (k : Depth N H) (e : Same L H) :
    lag L H + height (L ⊔ H) = height L := by
  have u := height_loss (h.join k)
  rw [← (same_iff _ _).mp e.join] at u
  have v := distance h k (e (Classical.arbitrary ι))
  have w := height_loss h
  omega

theorem maximal_hidden (h : Depth N L) (a : AlgebraMetric (metric N L))
    (hr : r ≤ height L) :
    ∃! U, Depth N U ∧ AlgebraMetric (metric N U) ∧ Same L U ∧ L ≤ U ∧ height U = r := by
  have u := height_loss h
  obtain ⟨U,⟨k,b,e,hl,hv⟩,hu⟩ := every_level h a
    (Nat.le_add_right (loss (compatible L)) r) (by omega)
  have ht := height_loss k
  rw [← (same_iff _ _).mp e] at ht
  refine ⟨U,⟨k,b,e,hl,by omega⟩,?_⟩
  rintro V ⟨v,g,f,le,hc⟩
  have hs := height_loss v
  rw [← (same_iff _ _).mp f] at hs
  exact hu V ⟨v,g,f,le,by omega⟩
end Deletion

end
end HilbertMetric.PolynomialFrame
