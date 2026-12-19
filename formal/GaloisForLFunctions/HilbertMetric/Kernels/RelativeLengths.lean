import GaloisForLFunctions.HilbertMetric.Kernels.TransitionPole

/-!
# The full limiting relative quadratic form

The adjugate of the target frame gives polynomial directions with
known squared lengths. The scaled squared lengths of these same
directions in the source give the Gram matrix of the transition at
zero. For a unital source one of these ratios has a positive limit.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open Filter Topology
variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

/-- The target adjugate makes the target metric scalar in all directions. -/
theorem flat_test (h : Depth N L) (t : ℝ) (v : ι → ℝ) :
    form (metric N L) t (v ᵥ* atScale t (frame N L).adjugate) =
      t^(2*loss L) * form (gram (1:PolyMatrix ι ι)) t v := by
  have he := measured_transition h h t v
  rwa [(lag_zero h _).mpr le_rfl,mul_zero,pow_zero,one_mul,transition_self] at he

/-- Squared length in the source, divided by the scalar factor for the target. -/
def relativeForm (N n : ℕ) (L H : Family ι) (v : ι → ℝ) (t : ℝ) : ℝ :=
  t^(2*lag L H) * form (metric n H) t (v ᵥ* atScale t (frame N L).adjugate) / t^(2*loss L)

theorem relative_scale (h : Depth N L) (k : Depth n H) {t : ℝ} (ht : t ≠ 0) (v : ι → ℝ) :
    relativeForm N n L H v t = form (gram (transition h k)) t v := by
  rw [relativeForm,measured_transition h k,mul_comm (t^(2*loss L))]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ ht)

theorem relative_limit (h : Depth N L) (k : Depth n H) (v : ι → ℝ) :
    Tendsto (relativeForm N n L H v) (𝓝[≠] (0:ℝ))
      (𝓝 (form (gram (transition h k)) 0 v)) := by
  apply ((form_continuous (gram (transition h k)) v).continuousWithinAt (s := {(0:ℝ)}ᶜ) (x := 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (relative_scale h k ht v).symm

theorem exact_pole [Nonempty ι] (h : Depth N L) (k : Depth n H)
    (hu : (1:VectorPolys ι) ∈ H) :
    ∃ i : ι, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t : ℝ =>
        let x := (atScale t (frame N L).adjugate).row i
        t^(2*lag L H) * form (metric n H) t x / form (metric N L) t x)
        (𝓝[≠] (0:ℝ)) (𝓝 c) := by
  obtain ⟨i,hi⟩ := witness h k hu
  refine ⟨i,_,hi,(relative_limit h k (Pi.single i 1)).congr' ?_⟩
  filter_upwards with t
  dsimp only [relativeForm,metric]
  rw [single_vecMul,one_smul,adj_form (frame_det h),two_mul (loss L),pow_add,sq]

end
end HilbertMetric.PolynomialFrame
