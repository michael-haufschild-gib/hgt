import GaloisForLFunctions.HilbertMetric.Kernels.NumberOfUpdates
import GaloisForLFunctions.HilbertMetric.Kernels.TriangleExperiment

/-!
# The sudden change of the completion space at zero tilt

At three distinct admissible measurements, the untilted triangle has
two minimal updates and neither can match the next measurement. Every
tilted triangle has a real family of inequivalent minimal updates and
exactly one that matches the next measurement. At four measurements
the respective numbers of updates are two and one.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

variable {S : Finset ℝ} {r : ℝ}

theorem two_at_three (hn : S.card = 3) :
    Nat.card (Solutions (depth_four 0) S) = 2 :=
  two_updates _ (by rw [third_freedom _ hn,if_pos rfl])

theorem none_extend {t : ℝ} (hn : S.card = 3) (ht : t ∉ S)
    (hs : Admissible (insert t S)) (U) (hu : Memory.Fits (depth_four 0) S U) :
    ¬ Matches 4 (readings 0) U (insert t S) := by
  intro e
  have he := extra_forces_full hu ht hs e
  rw [count,if_pos rfl,hn] at he
  omega

theorem family_at_three (hr : r ≠ 0) (hn : S.card = 3) (hs : Admissible S) :
    ∃ f : ℝ → Solutions (depth_four r) S, ∀ s t : ℝ,
      Realizes (depth_four r) S (storedForm (depth_four r) S) (f s).val (f t).val ↔ s = t :=
  different_updates _ hs (by rw [third_freedom _ hn,if_neg hr];decide)

theorem one_extends {t : ℝ} (hr : r ≠ 0) (hn : S.card = 3) (ht : t ∉ S)
    (hs : Admissible (insert t S)) :
    ∃! U, Memory.Fits (depth_four r) S U ∧ Matches 4 (readings r) U (insert t S) := by
  rw [extension_test _ ht hs,count,if_neg hr,hn]

theorem two_at_four (hn : S.card = 4) :
    Nat.card (Solutions (depth_four 0) S) = 2 :=
  two_updates _ (by rw [fourth_freedom _ hn,if_pos rfl])

theorem all_at_five (r : ℝ) (hn : S.card = 5) :
    ∃! U, Memory.Fits (depth_four r) S U := by
  have hs := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [Memory.unique_iff _ hs,count,hn]
  split <;> decide

end Triangle

end
end HilbertMetric.PolynomialFrame
