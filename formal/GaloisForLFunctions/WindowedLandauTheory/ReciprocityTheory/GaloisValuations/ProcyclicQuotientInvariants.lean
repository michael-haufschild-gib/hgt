import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! In a compact group, a closed stabilizer containing the kernel of
a quotient and a lift of a topological generator is the whole group. -/

namespace Representation

theorem invariant_of_procyclic_quotient {G U R M : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (φ : G →* U) (hφ : Continuous φ)
    (g : G) (hgen : φ.range ≤ (Subgroup.zpowers (φ g)).topologicalClosure)
    (x : M) (hc : IsClosed {a : G | ρ a x = x}) (hk : ∀ a ∈ φ.ker, ρ a x = x) :
    x ∈ ρ.invariants ↔ ρ g x = x := by
  rw [mem_invariants]
  refine ⟨fun h => h g, fun hg a => ?_⟩
  let P : Subgroup G :=
    { carrier := {a | ρ a x = x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ρ a x = x at ha
        change ρ b x = x at hb
        change ρ (a * b) x = x
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change ρ a x = x at ha
        change ρ a⁻¹ x = x
        have he := congrArg (ρ a⁻¹) ha
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
        exact he.symm }
  have hP : IsClosed (P.map φ : Set U) := (hc.isCompact.image hφ).isClosed
  have hle : φ.range ≤ P.map φ := hgen.trans (Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr (show φ g ∈ P.map φ from ⟨g, hg, rfl⟩)) hP)
  obtain ⟨b, hb, he⟩ := hle (show φ a ∈ φ.range from ⟨a, rfl⟩)
  have h : b⁻¹ * a ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  have ha : a ∈ P := by simpa only [mul_inv_cancel_left] using P.mul_mem hb (hk _ h)
  exact ha

end Representation

#print axioms Representation.invariant_of_procyclic_quotient
