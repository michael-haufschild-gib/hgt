import GaloisForLFunctions.HilbertMetric.Kernels.EffectiveActions
import GaloisForLFunctions.HilbertMetric.Kernels.LastVector

/-!
# The maximum rank of one scalar sensor with all multiplications

Read the state after every allowed multiplication using the same scalar
functional. The number of independent readings is at most the dimension
of the effective actions. One functional attaining it for every action
at once can be chosen by testing the ends of the input strings.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

/-- One fixed readout after a variable effective operation. -/
def probe (h : Depth N L) (a : AlgebraMetric (metric N L)) (z : Dual ℝ (State L)) :
    LinearMap.range (operations h a) →ₗ[ℝ] Dual ℝ (State L) where
  toFun F := z.comp F.val
  map_add' F G := by
    apply LinearMap.ext
    intro x
    exact map_add z (F.val x) (G.val x)
  map_smul' r F := by
    apply LinearMap.ext
    intro x
    exact map_smul z r (F.val x)

def visibility (h : Depth N L) (a : AlgebraMetric (metric N L))
    (z : Dual ℝ (State L)) := finrank ℝ (LinearMap.range (probe h a z))

theorem probe_injective (h : Depth N L) (a : AlgebraMetric (metric N L))
    {z : Dual ℝ (State L)} (hz : HitsEnds L z) : Function.Injective (probe h a z) := by
  suffices hp : ∀ F, probe h a z F = 0 → F = 0 by
    intro F G e
    apply sub_eq_zero.mp
    exact hp _ (by rw [map_sub,e,sub_self])
  intro F he
  apply Subtype.ext
  obtain ⟨b,hb⟩ := F.property
  have hf : separate L b.val = 0 := by
    funext i
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    apply detect_string h _ _ (hz i)
    intro q
    have e : z (F.val (L.mkQ (q • mark i))) = 0 := LinearMap.congr_fun he _
    rwa [← hb,operations_mk,isolate_multiple] at e
  change F.val = 0
  rw [← hb,← LinearMap.mem_ker,ineffective]
  exact hf

theorem visibility_bound (h : Depth N L) (a : AlgebraMetric (metric N L))
    (z : Dual ℝ (State L)) : visibility h a z ≤ relationCount L := by
  letI := h.finite
  rw [← operation_size h a]
  exact (probe h a z).finrank_range_le

theorem visibility_at_ends (h : Depth N L) (a : AlgebraMetric (metric N L))
    {z : Dual ℝ (State L)} (hz : HitsEnds L z) : visibility h a z = relationCount L :=
  (LinearMap.finrank_range_of_inj (probe_injective h a hz)).trans (operation_size h a)

theorem best_sensor (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    IsGreatest (Set.range (visibility h a)) (relationCount L) := by
  obtain ⟨z,hz⟩ := choose_sensor h
  refine ⟨⟨z,visibility_at_ends h a hz⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  exact visibility_bound h a u

theorem relation_bound (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    relationCount L ≤ loss L := by
  letI := h.finite
  obtain ⟨z,hz⟩ := choose_sensor h
  rw [← visibility_at_ends h a hz]
  exact (Submodule.finrank_le (LinearMap.range (probe h a z))).trans_eq Subspace.dual_finrank_eq

theorem conductor_bound (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    ∑ i, lateness L (mark i) ≤ 2 * loss L := by
  rw [← state_balance h,two_mul]
  exact add_le_add le_rfl (relation_bound h a)

end Memory

end
end HilbertMetric.PolynomialFrame
