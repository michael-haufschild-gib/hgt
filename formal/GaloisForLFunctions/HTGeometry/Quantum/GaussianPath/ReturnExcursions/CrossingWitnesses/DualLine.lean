import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Linear witnesses for the distance from a circuit line -/

open Metric
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A single complex linear reading attains the distance to a whole
subspace and is bounded by distance to each of its elements. -/
theorem norming_annihilator (S : Submodule ℂ E) (x : E) :
    ∃ L : E →L[ℂ] ℂ, ‖L‖≤1 ∧ (∀ w∈S, L w=0) ∧ ‖L x‖=infDist x S := by
  let Q := S.mkQ.mkContinuous 1 (fun y => by simpa using Submodule.Quotient.norm_mk_le S y)
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℂ (Submodule.Quotient.mk x : E ⧸ S)
  refine ⟨g.comp Q,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖g (Q y)‖ ≤ 1*‖y‖
    exact (g.le_opNorm _).trans (mul_le_mul hg (Submodule.Quotient.norm_mk_le S y)
      (norm_nonneg _) zero_le_one)
  · intro w hw
    change g (Submodule.Quotient.mk w)=0
    rw [(Submodule.Quotient.mk_eq_zero S).mpr hw,map_zero]
  · change ‖g (Submodule.Quotient.mk x)‖=_
    rw [he]
    change ‖((‖(Submodule.Quotient.mk x : E ⧸ S)‖:ℝ):ℂ)‖=_
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact QuotientAddGroup.norm_mk (S:=S.toAddSubgroup) x

/-- For a circuit line the same witness kills every optimizing phase. -/
theorem line_reading (x w : E) {d : ℝ} (hd : ∀ c : ℂ, d≤‖x-c • w‖) :
    ∃ L : E →L[ℂ] ℂ, ‖L‖≤1 ∧ L w=0 ∧ d≤‖L x‖ := by
  let S := Submodule.span ℂ {w}
  obtain ⟨L,hL,hS,hx⟩ := norming_annihilator S x
  refine ⟨L,hL,hS _ (Submodule.mem_span_singleton_self _),?_⟩
  rw [hx]
  apply (le_infDist ⟨0,S.zero_mem⟩).mpr
  intro y hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simpa only [dist_eq_norm] using hd c

#print axioms line_reading
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
