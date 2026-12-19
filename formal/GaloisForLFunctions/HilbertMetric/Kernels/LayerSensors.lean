import GaloisForLFunctions.HilbertMetric.Kernels.BranchCriterion
import GaloisForLFunctions.HilbertMetric.Kernels.SensorRank

/-!
# Reading the entire layer from one fixed state space

The base is formed from the prescribed law U alone. Every stricter
law at distance r is exactly the part of U invisible to one output
on this base under unforced motion. All outputs meeting the string
ends give such laws when the level exists. Each of these outputs
is optimal when one permits the full multiplication action.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

/-- A sensor on a further quotient can also be used on the original state. -/
def pullSensor (e : H ≤ L) (z : Dual ℝ (State L)) : Dual ℝ (State H) :=
  z.comp (H.mapQ L LinearMap.id e)

omit [Fintype ι] [DecidableEq ι] in
theorem pulled (e : H ≤ L) (z : Dual ℝ (State L)) (x : VectorPolys ι) :
    pullSensor e z (H.mkQ x) = z (L.mkQ x) := rfl

omit [Fintype ι] in
theorem pulled_ends (e : H ≤ L) (el : ∀ i, level i H = level i L)
    {z : Dual ℝ (State L)} (hz : HitsEnds L z) : HitsEnds H (pullSensor e z) := by
  intro i hi
  have f : lateness H (mark i) = lateness L (mark i) := el i
  rw [last,pulled,f]
  exact hz i (f ▸ hi)

/-- Equality of individual lengths prevents any enlargement in the
same deletion fibre. -/
theorem silent_pulled (k : Depth n H) (h : Depth N L) (u : Depth m U)
    (e : H ≤ L) (f : L ≤ U) (s : Same L U) (el : ∀ i, level i H = level i L)
    (i : ι) {z : Dual ℝ (State L)} (hz : HitsEnds L z) :
    silent U H (pullSensor e z) = L := by
  have hs := silent_depth k u (e.trans f) (pullSensor e z)
  have hl : L ≤ silent U H (pullSensor e z) := by
    intro x hx
    refine ⟨f hx,fun p => ?_⟩
    have hv : L.mkQ (p • x) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (h.1 _ _ hx)
    rw [pulled,hv,map_zero]
  have he := silent_level k u (e.trans f) (pulled_ends e el hz) i
  have ho := le_antisymm (outside_mono i hl)
    ((outside_mono i (silent_below U H (pullSensor e z))).trans (s i).ge)
  exact le_antisymm
    ((coarsening_iff hs h ho hl le_rfl).mpr (he.trans (el i)).symm.le) hl

theorem layer_by_sensors (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (r : ℕ) (L : Family ι) :
    Layer U r L ↔ Full o r U ∧ ∃ z, HitsEnds (base o r U) z ∧ silent U (base o r U) z = L := by
  refine ⟨fun e => ?_,fun ⟨hf,z,hz,he⟩ => he ▸ silent_layer h a hf hz⟩
  have hf := e.full_strings hc h o
  have el (i : ι) := (hf i).trans (e.level h i).symm
  obtain ⟨n,k,_⟩ := e.2.2.2
  obtain ⟨z,hz⟩ := choose_sensor k
  have f := e.contains hc o
  exact ⟨hf,pullSensor f z,pulled_ends f el hz,
    silent_pulled (base_depth h o r) k h f e.1 e.2.1 el o hz⟩

theorem same_sensor (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (e : Layer U r L) :
    ∃ z, silent U (base o r U) z = L ∧
      visibility (base_depth h o r) (base_algebra h a o r) z = relationCount (base o r U) := by
  obtain ⟨_,z,hz,he⟩ := (layer_by_sensors h a hc o r L).mp e
  exact ⟨z,he,visibility_at_ends _ _ hz⟩

end Deletion

end
end HilbertMetric.PolynomialFrame
