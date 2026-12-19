import GaloisForLFunctions.HilbertMetric.Kernels.DeletionBalance
import GaloisForLFunctions.HilbertMetric.Kernels.SensorDuality

/-!
# A sharp constraint at fixed partial observations

For at least three sites, a law whose whole state can be read
by one scalar output has the largest possible colength at its
deletion volumes. Increasing colength strictly decreases the minimum
dimension left invisible to a scalar experiment.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

def unseen (L : Family ι) := loss L - relationCount L

theorem observation_balance (h : Depth N L) (a : AlgebraMetric (metric N L)) {d : ℕ}
    (hn : Fintype.card ι = d+2) :
    deletionSum L = d * loss L + unseen L := by
  have e := deletion_eq h (d := d+1) hn
  rw [add_mul,one_mul] at e
  have := relation_bound h a
  unfold unseen
  omega

theorem optimal_iff (h : Depth N L) (a : AlgebraMetric (metric N L)) {d : ℕ}
    (hn : Fintype.card ι = d+2) :
    (∃ z, Distinguishes h a z) ↔ deletionSum L = d * loss L := by
  rw [all_states h a,← state_balance h,observation_balance h a hn,unseen]
  have := relation_bound h a
  omega

theorem drop_in_unseen (h : Depth N L) (k : Depth n H) (a : AlgebraMetric (metric N L))
    (b : AlgebraMetric (metric n H)) {d : ℕ} (hn : Fintype.card ι = d+2)
    (he : deletionSum L = deletionSum H) {r : ℕ} (hr : loss H = loss L + r) :
    unseen L = unseen H + d*r := by
  rw [observation_balance h a hn,observation_balance k b hn,hr,mul_add] at he
  omega

theorem largest_loss (h : Depth N L) (k : Depth n H) (a : AlgebraMetric (metric N L))
    (b : AlgebraMetric (metric n H)) (hn : 3 ≤ Fintype.card ι)
    (he : deletionSum L = deletionSum H) (hz : ∃ z, Distinguishes h a z) :
    loss H ≤ loss L := by
  let d := Fintype.card ι-2
  have hd : 0 < d := by unfold d;omega
  have en : Fintype.card ι = d+2 := by unfold d;omega
  have e := (optimal_iff h a en).mp hz
  rw [he,observation_balance k b en] at e
  exact le_of_mul_le_mul_left (show d * loss H ≤ d * loss L by omega) hd

end Memory

end
end HilbertMetric.PolynomialFrame
