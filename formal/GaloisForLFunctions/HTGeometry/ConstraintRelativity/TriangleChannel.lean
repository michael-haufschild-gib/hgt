import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TriangleGenerator
import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticReadout

/-!
# Reading the residue through one additional channel

The determinant has order twelve before the change. After adjoining
the mixed signal with proposed slope s, it retains order twelve at the
true slope and has order ten at every other value. The zero proposal
therefore detects exact polynomial generation.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame

open HilbertMetric.PolynomialFrame.LocalGram HilbertMetric.PolynomialFrame.Bend Filter Topology

theorem triangle_regular (r : ℝ) :
    ∃ᶠ t in 𝓝 (0:ℝ), (evals (Triangle.shape r) t).det ≠ 0 := by
  intro hn
  have h : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (h.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  have hne : (atScale t (Triangle.shape r)).det ≠ 0 := by
    rw [Triangle.determinant]
    exact pow_ne_zero _ ht
  exact he hne

theorem triangle_delay (r s : ℝ) :
    lateness (liftLaw (Triangle.system r)) (Triangle.test s) = if s = r then 0 else 1 := by
  have d := lift_depth (Triangle.system r) (diagonal_in _ _)
  have e := lateness_zero d (Triangle.test s)
  rw [lifted,Triangle.admissible] at e
  split
  · exact e.mpr ‹s = r›
  have h : lateness (liftLaw (Triangle.system r)) (Triangle.test s) ≤ 1 := by
    rw [lateness_iff d,pow_one]
    apply Triangle.lag_one r s
    rw [lifted,Triangle.admissible]
  have hn := mt e.mp ‹s ≠ r›
  omega

theorem slope_measure (r s : ℝ) :
    detOrder (evals (Triangle.shape r)+channel (Triangle.test s)) =
      if s = r then 12 else 10 := by
  have d := lift_depth (Triangle.system r) (diagonal_in _ _)
  have e := extend_loss d (Triangle.test s)
  rw [triangle_delay,Triangle.volume_loss] at e
  unfold Triangle.shape curve
  rw [(own d).volume_channel (entries _) (nonnegative_metric _ _) (triangle_regular r)]
  split
  · rename_i h
    rw [if_pos h] at e
    rw [show loss (extendBy (liftLaw (Triangle.system r)) (Triangle.test s)) = 6 by omega]
    rfl
  · rename_i h
    rw [if_neg h] at e
    rw [show loss (extendBy (liftLaw (Triangle.system r)) (Triangle.test s)) = 5 by omega]
    rfl

theorem generator_measure (r : ℝ) :
    Monogenic (law (tilt_valid r)) ↔
      detOrder (evals (Triangle.shape r)+channel (Triangle.test 0)) = 12 := by
  rw [triangle_generator,slope_measure]
  split
  · rename_i e
    rw [e]
    simp
  rename_i e
  exact iff_of_false (Ne.symm e) (by decide)

end
end HTGeometry.ConstraintRelativity.ThreeBranches
