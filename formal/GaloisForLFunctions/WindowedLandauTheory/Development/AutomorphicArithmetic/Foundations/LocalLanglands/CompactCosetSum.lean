import Mathlib.RepresentationTheory.Invariants
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Analysis.Complex.Basic

/-! For a vector fixed by a finite-index subgroup, summing over left
cosets gives a group-invariant vector. -/

noncomputable section

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

def cosetSum (U : Subgroup G) [Fintype (G ⧸ U)] : V →ₗ[ℂ] V :=
  ∑ q : G ⧸ U, ρ q.out

theorem apply_out_eq_of_fixed {U : Subgroup G} {v : V}
    (hv : ∀ u ∈ U, ρ u v = v) (g : G) : ρ ((g : G ⧸ U).out) v = ρ g v := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
  rw [hu, map_mul, Module.End.mul_apply, hv u u.2]

theorem cosetSum_mem_invariants (U : Subgroup G) [Fintype (G ⧸ U)] {v : V}
    (hv : ∀ u ∈ U, ρ u v = v) : cosetSum ρ U v ∈ ρ.invariants := by
  intro g
  simp only [cosetSum, LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
  conv_rhs => rw [MulAction.toPerm_apply, ← q.out_eq, MulAction.Quotient.smul_mk]
  rw [apply_out_eq_of_fixed ρ hv, smul_eq_mul, map_mul, Module.End.mul_apply]

end Representation
