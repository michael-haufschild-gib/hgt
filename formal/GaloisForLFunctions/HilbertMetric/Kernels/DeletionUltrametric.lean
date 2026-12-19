import GaloisForLFunctions.HilbertMetric.Kernels.DeletionDistance

/-!
# The ultrametric on a level of the deletion tree

Any two common coarsenings sharing one descendant are comparable.
Consequently two records that both agree far enough with a third
record agree that far with one another. On each level the directed
cost is symmetric and satisfies the strong triangle inequality.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

theorem common_level (h : Depth N L) (k : Depth N H) (u : Depth N U)
    (e : outside i L = outside i H) (f : outside i H = outside i U) :
    min (level i (L ⊔ H)) (level i (H ⊔ U)) ≤ level i (L ⊔ U) := by
  have el : outside i H = outside i (L ⊔ H) := e.symm.trans (outside_common e).symm
  have eu := (outside_common f).symm
  rcases chain (h.join k) (k.join u) el eu le_sup_right le_sup_left with h₁|h₂
  · exact (min_le_right _ _).trans (level_anti (h.join u) i
      (sup_le (le_sup_left.trans h₁) le_sup_right))
  exact (min_le_left _ _).trans (level_anti (h.join u) i
    (sup_le le_sup_left (le_sup_right.trans h₂)))

theorem strong_triangle (h : Depth N L) (k : Depth N H) (u : Depth N U)
    (e : outside i L = outside i H) (f : outside i H = outside i U) (he : loss L = loss H) :
    lag L U ≤ max (lag L H) (lag H U) := by
  have ht := common_level h k u e f
  have h₁ := levels h k e
  have h₂ := levels k u f
  have h₃ := levels h u (e.trans f)
  have hl := (level_eq h k e).mpr he
  omega

theorem ultrametric (h : Depth N L) (k : Depth N H) (u : Depth N U)
    (e : outside i L = outside i H) (f : outside i H = outside i U) (he : loss L = loss H)
    (hf : loss H = loss U) :
    (lag L H = 0 ↔ L = H) ∧ lag L H = lag H L ∧
      lag L U ≤ max (lag L H) (lag H U) ∧ lag L U = lag U L := by
  have hs := (reversible_iff h k e).mpr he
  refine ⟨?_,hs,strong_triangle h k u e f he,
    (reversible_iff h u (e.trans f)).mpr (he.trans hf)⟩
  exact ⟨fun hx => le_antisymm ((lag_zero k L).mp (hs.symm.trans hx)) ((lag_zero h H).mp hx),
    fun hx => (lag_zero h H).mpr hx.ge⟩

/-- The common ancestor at level r exists exactly up to the level of the sum. -/
theorem shared_ancestor (h : Depth N L) (k : Depth N H) (e : outside i L = outside i H)
    (r : ℕ) :
    (∃! W, Depth N W ∧ outside i W = outside i L ∧ L ≤ W ∧ H ≤ W ∧ level i W = r) ↔
      r ≤ level i (L ⊔ H) := by
  constructor
  · rintro ⟨W,⟨_,_,hl,hr,rfl⟩,_⟩
    exact level_anti (h.join k) i (sup_le hl hr)
  intro hr
  obtain ⟨W,⟨hw,he,hb,hc⟩,hu⟩ := at_level (h.join k) i hr
  refine ⟨W,⟨hw,he.trans (outside_common e),le_sup_left.trans hb,le_sup_right.trans hb,hc⟩,?_⟩
  rintro V ⟨hv,hx,hl,hr,hm⟩
  exact hu V ⟨hv,hx.trans (outside_common e).symm,sup_le hl hr,hm⟩
end Deletion

end
end HilbertMetric.PolynomialFrame
