import GaloisForLFunctions.HilbertMetric.Kernels.ScaleRecognition

/-!
# A non-split family under any fixed change of scale

Failure of separation makes the ratio of some squared lengths arbitrarily
large at every sufficiently small nonzero scale. The test vector may vary
with the scale. All constant combinations still have finite lengths.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology
variable [Fintype ι] [DecidableEq ι] {L : Family ι}

/-- For any one positive dilation factor other than 1, the best
comparison constant tends to infinity. -/
theorem distortion (h : Depth N L) (hn : ¬ Split L) {s : ℝ} (hs : 0 < s) (hne : s ≠ 1)
    (c : ℝ) : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ x, c^2 * form (metric N L) t x <
      form (metric N L) (s*t) x := by
  by_contra he
  apply hn
  apply (transport h hs hne).mp
  rw [bounded_transform (frame_det h)]
  apply divide_of_bound (frame_det h) (c := c)
  apply (not_eventually.mp he).mono
  intro t ht x
  rw [move_metric]
  exact le_of_not_gt (fun hx => ht ⟨x,hx⟩)

/-- Either all contractions decrease every length or every nontrivial
positive change of scale has unbounded distortion. -/
theorem scale_dichotomy (h : Depth N L) :
    (∀ s t : ℝ, |s| ≤ 1 → 0 < t → ∀ x,
      form (metric N L) (s*t) x ≤ form (metric N L) t x) ∨
    (∀ s : ℝ, 0 < s → s ≠ 1 → ∀ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ x,
      c^2 * form (metric N L) t x < form (metric N L) (s*t) x) := by
  by_cases hl : Split L
  · exact Or.inl fun _ _ hs ht => scale_mono (split_metric h hl) hs ht
  · exact Or.inr fun _ hs hne => distortion h hl hs hne

end
end HilbertMetric.PolynomialFrame
