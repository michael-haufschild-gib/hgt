import GaloisForLFunctions.HilbertMetric.Kernels.StateRelations
import GaloisForLFunctions.HilbertMetric.Kernels.ForgettingInputs

/-!
# Relations when all deletions stay fixed

The total dimension lost on deleting individual sites determines
the effective actions. If the proper projections stay fixed, each
extra missing state creates exactly one fewer new effective action
than there are sites.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

def deletionSum (L : Family ι) := ∑ i, loss (onSites L (apart i))

/-- A linear relation between three quantities observable in different experiments. -/
theorem deletion_balance (h : Depth N L) :
    deletionSum L + (loss L + relationCount L) = Fintype.card ι * loss L := by
  rw [deletionSum,state_balance h,← Finset.sum_add_distrib]
  simp only [drop_site h,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem deletion_eq (h : Depth N L) {d : ℕ} (hn : Fintype.card ι = d+1) :
    deletionSum L + relationCount L = d * loss L := by
  have e := deletion_balance h
  rw [hn,add_mul,one_mul] at e
  omega

/-- Equal deletion volumes suffice, even if the partial images differ. -/
theorem change_of_rank (h : Depth N L) (k : Depth n H) {d : ℕ} (hn : Fintype.card ι = d+1)
    (he : deletionSum L = deletionSum H) {r : ℕ} (hr : loss H = loss L + r) :
    relationCount H = relationCount L + d*r := by
  have e := deletion_eq h hn
  have f := deletion_eq k hn
  rw [hr,mul_add] at f
  omega

theorem same_deletions (e : ∀ i, onSites L (apart i) = onSites H (apart i)) :
    deletionSum L = deletionSum H :=
  Finset.sum_congr rfl fun i _ => congrArg loss (e i)

end Memory

end
end HilbertMetric.PolynomialFrame
