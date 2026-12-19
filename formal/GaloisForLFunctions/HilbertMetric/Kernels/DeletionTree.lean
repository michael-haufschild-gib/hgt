import GaloisForLFunctions.HilbertMetric.Kernels.DeletionUltrametric
import GaloisForLFunctions.HilbertMetric.Kernels.AllDeletions

/-!
# The tree with all proper images fixed

The compatible envelope is the root, and the sum of two laws is
their least common coarsening. Each law has exactly one ancestor at
each intermediate colength. No choice of omitted site enters this
description.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

theorem Same.le_root (e : Same L H) : H ≤ compatible L :=
  by rw [(same_iff L H).mp e];exact below_compatible H

theorem between (L : Family ι) (hl : L ≤ H) (hu : H ≤ compatible L) : Same L H := by
  intro i
  exact le_antisymm (outside_mono i hl)
    ((outside_mono i hu).trans (same_root L i).ge)

theorem Same.join (e : Same L H) : Same L (L ⊔ H) :=
  fun i => (outside_common (e i)).symm

variable [Nonempty ι]

theorem root_algebra (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    AlgebraMetric (metric N (compatible L)) :=
  coarsening h (compatible_depth h) a (same_root L (Classical.arbitrary ι)) (below_compatible L)

theorem sum_algebra (h : Depth N L) (k : Depth N H) (a : AlgebraMetric (metric N L))
    (e : Same L H) : AlgebraMetric (metric N (L ⊔ H)) :=
  coarsening h (h.join k) a (e.join (Classical.arbitrary ι)) le_sup_left

theorem same_chain (k : Depth n H) (u : Depth m U)
    (e : Same L H) (f : Same L U) (hl : L ≤ H) (hu : L ≤ U) : H ≤ U ∨ U ≤ H :=
  chain k u (e (Classical.arbitrary ι)) (f (Classical.arbitrary ι)) hl hu

theorem every_level (h : Depth N L) (a : AlgebraMetric (metric N L))
    (hc : loss (compatible L) ≤ r) (hr : r ≤ loss L) :
    ∃! U, Depth N U ∧ AlgebraMetric (metric N U) ∧ Same L U ∧ L ≤ U ∧ loss U = r := by
  let i := Classical.arbitrary ι
  let d := loss (outside i L)
  have e : d + level i (compatible L) = loss (compatible L) := by
    have e := level_size (compatible_depth h) i
    rwa [← same_root L i] at e
  have f : d + level i L = loss L := level_size h i
  obtain ⟨U,⟨u,hout,hl,he⟩,hu⟩ := at_level h i (show r-d ≤ level i L by omega)
  have hle : U ≤ compatible L :=
    (coarsening_iff u (compatible_depth h) hout.symm hl (below_compatible L)).mpr (by omega)
  have hs : loss U = r := by
    have v := level_size u i
    rw [hout] at v
    change d + level i U = loss U at v
    omega
  refine ⟨U,⟨u,coarsening h u a hout.symm hl,between L hl hle,hl,hs⟩,?_⟩
  rintro V ⟨v,_,hv,hb,hy⟩
  apply hu
  refine ⟨v,(hv i).symm,hb,?_⟩
  have z := level_size v i
  rw [← hv i] at z
  change d + level i V = loss V at z
  omega
end Deletion

end
end HilbertMetric.PolynomialFrame
