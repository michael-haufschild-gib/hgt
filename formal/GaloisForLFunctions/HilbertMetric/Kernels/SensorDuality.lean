import GaloisForLFunctions.HilbertMetric.Kernels.SensorRank

/-!
# When one scalar reading can distinguish all states

The equality case of the conductor bound detects the existence
of a single functional whose translates by admissible multiplications
separate the entire state space.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem every_dual {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ (Dual ℝ V)) (hb : W.dualCoannihilator = ⊥) : W = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),hb,Submodule.dualAnnihilator_bot]

def Distinguishes (h : Depth N L) (a : AlgebraMetric (metric N L)) (z : Dual ℝ (State L)) :=
  ∀ x : State L, (∀ b : L, z (operations h a b x) = 0) → x = 0

theorem out_iff (h : Depth N L) (a : AlgebraMetric (metric N L)) (z : Dual ℝ (State L)) :
    Distinguishes h a z ↔ visibility h a z = loss L := by
  letI := h.finite
  let W := LinearMap.range (probe h a z)
  constructor
  · intro he
    have hb : W.dualCoannihilator = ⊥ := by
      apply bot_unique
      intro x hx
      apply (Submodule.mem_bot ℝ).mpr
      apply he
      intro b
      let F : LinearMap.range (operations h a) := ⟨operations h a b,b,rfl⟩
      exact (Submodule.mem_dualCoannihilator x).mp hx _ ⟨F,rfl⟩
    have hu := every_dual W hb
    change finrank ℝ W = finrank ℝ (State L)
    rw [hu,finrank_top,Subspace.dual_finrank_eq]
  intro he x hx
  have ht : W = ⊤ := Submodule.eq_top_of_finrank_eq (he.trans Subspace.dual_finrank_eq.symm)
  obtain ⟨F,hF⟩ := show scalar h x ∈ W by rw [ht];exact Submodule.mem_top
  obtain ⟨b,hb⟩ := F.property
  apply (scalar_definite h x).mp
  rw [← hF]
  change z (F.val x) = 0
  rw [← hb]
  exact hx b

theorem all_states (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    (∃ z, Distinguishes h a z) ↔ ∑ i, lateness L (mark i) = 2 * loss L := by
  rw [← state_balance h,two_mul,add_right_inj]
  constructor
  · rintro ⟨z,hz⟩
    exact le_antisymm (relation_bound h a)
      (((out_iff h a z).mp hz).symm.le.trans (visibility_bound h a z))
  intro e
  obtain ⟨z,hz⟩ := choose_sensor h
  exact ⟨z,(out_iff h a z).mpr ((visibility_at_ends h a hz).trans e)⟩

theorem full_duality (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    (∃ z, Distinguishes h a z) ↔ ∃ z, Function.Bijective (probe h a z) := by
  letI := h.finite
  constructor
  · intro e
    obtain ⟨z,hz⟩ := choose_sensor h
    have he := (all_states h a).mp e
    rw [← state_balance h,two_mul,add_right_inj] at he
    exact ⟨z,probe_injective h a hz,LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq ((visibility_at_ends h a hz).trans
        (he.trans Subspace.dual_finrank_eq.symm)))⟩
  rintro ⟨z,_,hs⟩
  refine ⟨z,(out_iff h a z).mpr ?_⟩
  rw [visibility,LinearMap.range_eq_top.mpr hs,finrank_top,Subspace.dual_finrank_eq]
  rfl
end Memory

end
end HilbertMetric.PolynomialFrame
