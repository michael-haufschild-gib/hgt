import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticSubfamilies
import GaloisForLFunctions.HilbertMetric.Kernels.SensorDuality
import GaloisForLFunctions.HilbertMetric.Kernels.ForgettingInputs

/-!
# Reading the best scalar experiment from principal volume orders

Only the full determinant and the determinants obtained by omitting
one site at a time are needed. The relation count is the sum of their
half-order drops minus the full half-order.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

open Memory
variable [Fintype ι] [DecidableEq ι] {G : Path ι} {L : Family ι}

def totalDrop (G : Path ι) := ∑ i : ι, (defect G - defect (retain G (apart i)))

def bestRank (G : Path ι) := totalDrop G - defect G

theorem Model.site_drop (b : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (i : ι) :
    defect G - defect (retain G (apart i)) = lateness L (mark i) := by
  rw [b.defect_eq p g u,b.defect_part p g u,← drop_site b.1 i,Nat.add_sub_cancel_left]

theorem Model.drop_sum (b : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    totalDrop G = ∑ i, lateness L (mark i) :=
  Finset.sum_congr rfl fun i _ => b.site_drop p g u i

theorem Model.best_rank (b : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    bestRank G = relationCount L := by
  rw [bestRank,b.drop_sum p g u,b.defect_eq p g u,← state_balance b.1,Nat.add_sub_cancel_left]

theorem Model.maximum_visibility (b : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (a : AlgebraMetric (metric N L)) :
    IsGreatest (Set.range (visibility b.1 a)) (bestRank G) := by
  rw [b.best_rank p g u]
  exact best_sensor b.1 a

theorem Model.one_sensor (b : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (a : AlgebraMetric (metric N L)) :
    (∃ z, Distinguishes b.1 a z) ↔ totalDrop G = 2 * defect G := by
  rw [b.drop_sum p g u,b.defect_eq p g u,all_states b.1 a]

theorem Model.order_bound (b : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (a : AlgebraMetric (metric N L)) :
    totalDrop G ≤ 2 * defect G := by
  rw [b.drop_sum p g u,b.defect_eq p g u]
  exact conductor_bound b.1 a
end LocalGram

end
end HilbertMetric.PolynomialFrame
