import GaloisForLFunctions.HilbertMetric.Kernels.TriangleCompletions
import GaloisForLFunctions.HilbertMetric.Kernels.MarkedAdvance
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TriangleChannel

/-!
# Three readings of the same coefficient

In the moving triangle, an input relation in the state space singles
out precisely the signal preserving determinant order. Existence of
one polynomial generator can be read either from the rank at three controls
or from the ambiguity and continuation of minimum realizations.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame
open HilbertMetric.PolynomialFrame.LocalGram HilbertMetric.PolynomialFrame.Memory
open HilbertMetric.PolynomialFrame.Triangle

/-- A relation between two labelled impulses exactly predicts the effect of a new channel. -/
theorem response_preserves_order (r u : ℝ) :
    (advance (depth_four r) ^ 2) (input (readings r) (send (1,0))) +
      u • (advance (depth_four r) ^ 3) (input (readings r) (send (0,1))) = 0 ↔
    detOrder (evals (Triangle.shape r)+channel (Triangle.test u)) = 12 := by
  rw [marked,slope_measure]
  split
  · exact iff_of_true ‹_› rfl
  · exact iff_of_false ‹_› (by decide)

variable {S : Finset ℝ}

theorem generator_from_rank (r : ℝ) (hs : Admissible S) (hn : S.card = 3) :
    Monogenic (law (tilt_valid r)) ↔ (Memory.samples 4 (readings r) S).rank = 5 := by
  rw [triangle_generator,rank_three r hs hn]
  split
  · exact iff_of_true ‹_› rfl
  · exact iff_of_false ‹_› (by decide)

theorem generator_from_updates (r : ℝ) (hn : S.card = 4) :
    Monogenic (law (tilt_valid r)) ↔ Nat.card (Solutions (depth_four r) S) = 2 := by
  rw [triangle_generator]
  constructor
  · rintro rfl
    exact two_at_four hn
  intro hc
  by_contra hne
  obtain ⟨v,w,hw,_⟩ := Nat.card_eq_two_iff.mp hc
  exact hw (Subtype.ext (((unique_four r hn).mpr hne).unique v.property w.property))

/-- At three settings none of the least devices continues in the monogenic case.
Otherwise exactly one continues, regardless of the new admissible setting. -/
theorem generator_from_continuation (r : ℝ) {t : ℝ} (hn : S.card = 3) (ht : t ∉ S)
    (hs : Admissible (insert t S)) :
    Monogenic (law (tilt_valid r)) ↔ ∀ U, Memory.Fits (depth_four r) S U →
      ¬ Matches 4 (readings r) U (insert t S) := by
  rw [triangle_generator]
  constructor
  · rintro rfl
    exact none_extend hn ht hs
  intro h
  by_contra hne
  obtain ⟨U,hU,_⟩ := one_extends hne hn ht hs
  exact h U hU.1 hU.2

end
end HTGeometry.ConstraintRelativity.ThreeBranches
