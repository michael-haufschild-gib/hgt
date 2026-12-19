import GaloisForLFunctions.HilbertMetric.Kernels.HiddenHeight
import GaloisForLFunctions.HilbertMetric.Kernels.OneSensorLimit

/-!
# Effective operations along the tree

Each level of genuine joint constraints adds one missing state.
The same step adds one independent effective operation for each
site except one and reduces the best unobservable dimension.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

theorem count_along_path (h : Depth N L) {d : ℕ} (hn : Fintype.card ι = d+1) :
    relationCount L = relationCount (compatible L) + d * height L :=
  change_of_rank (compatible_depth h) h hn (same_deletions (same_root L)).symm (height_loss h).symm

theorem invisible_along_path (h : Depth N L) (a : AlgebraMetric (metric N L))
    {d : ℕ} (hn : Fintype.card ι = d+2) :
    unseen (compatible L) = unseen L + d * height L := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact drop_in_unseen (compatible_depth h) h (root_algebra h a) a hn
    (same_deletions (same_root L)).symm (height_loss h).symm

theorem scalar_complete (h : Depth N L) (a : AlgebraMetric (metric N L))
    {d : ℕ} (hn : Fintype.card ι = d+2) :
    (∃ z, Distinguishes h a z) ↔ unseen (compatible L) = d * height L := by
  rw [all_states h a,← state_balance h,invisible_along_path h a hn,unseen]
  have := relation_bound h a
  omega

theorem along_edge (h : Depth N L) (k : Depth N H) (e : Same L H)
    {d : ℕ} (hn : Fintype.card ι = d+1) :
    relationCount L = relationCount (L ⊔ H) + d * lag L H := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply change_of_rank (h.join k) h hn (same_deletions e.join).symm
  exact (distance h k (e (Classical.arbitrary ι))).symm.trans (add_comm _ _)

end Deletion

end
end HilbertMetric.PolynomialFrame
