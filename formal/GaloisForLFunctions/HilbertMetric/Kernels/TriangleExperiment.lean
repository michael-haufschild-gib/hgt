import GaloisForLFunctions.HilbertMetric.Kernels.TriangleRanks
import GaloisForLFunctions.HilbertMetric.Kernels.SharpExperiment

/-!
# A hidden geometric parameter changes the optimal measurement count

When the tilt is nonzero three controls expose all memory and four
force the entire update. At zero tilt the corresponding thresholds
are four and five. No difference in determinant orders is needed.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

theorem count (r : ℝ) : horizon (depth_four r) = if r = 0 then 4 else 3 := by
  letI := (depth_four r).finite
  have h₂ : ¬ horizon (depth_four r) ≤ 2 := by
    intro h
    have e := (stable_iff _ _).mpr h
    have k := four_states r
    rw [e,third_rank] at k
    split at k <;> omega
  have h₃ : horizon (depth_four r) ≤ 3 ↔ r ≠ 0 := by
    rw [horizon_iff,Submodule.eq_top_iff_finrank_eq,third_rank,
      show finrank ℝ (State (readings r)) = 6 from volume_loss r]
    by_cases e : r = 0 <;> simp [e]
  have h₄ := horizon_bound (depth_four r)
  split
  · rename_i e
    have hn := mt h₃.mp (not_not.mpr e)
    omega
  · rename_i e
    have hn := h₃.mpr e
    omega

theorem rank_three (r : ℝ) {S : Finset ℝ} (hs : Admissible S) (hn : S.card = 3) :
    (Memory.samples 4 (readings r) S).rank = if r = 0 then 5 else 6 := by
  rw [rank_controls (depth_four r) hs,hn,third_rank]

theorem third_freedom (r : ℝ) {S : Finset ℝ} (hn : S.card = 3) :
    finrank ℝ (freePorts (depth_four r) S) = if r = 0 then 1 else 2 := by
  have hS := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [free_dimension (depth_four r) hS,hn,third_rank,show 3-1=2 from rfl,four_states]
  split <;> rfl

theorem fourth_freedom (r : ℝ) {S : Finset ℝ} (hn : S.card = 4) :
    finrank ℝ (freePorts (depth_four r) S) = if r = 0 then 1 else 0 := by
  have hS := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [free_dimension (depth_four r) hS,hn,six_states _ _ le_rfl,show 4-1=3 from rfl,third_rank]
  split <;> rfl

theorem unique_four (r : ℝ) {S : Finset ℝ} (hn : S.card = 4) :
    (∃! U, Memory.Fits (depth_four r) S U) ↔ r ≠ 0 := by
  have hS := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [Memory.unique_iff _ hS,hn,count]
  by_cases e : r = 0 <;> simp [e]

end Triangle

end
end HilbertMetric.PolynomialFrame
