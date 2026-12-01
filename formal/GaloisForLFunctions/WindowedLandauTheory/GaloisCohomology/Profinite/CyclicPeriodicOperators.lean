import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientCardinality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-! The cyclic generator minus identity and the norm give a two-periodic complex. -/

namespace GroundTheory.Global

open GroundTheory.GroupCoh

section Defs

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

def cycSubOne (ρ : Representation k G V) (σ : G) : V →+ V :=
  (ρ σ - 1 : Module.End k V).toAddMonoidHom

theorem cycSubOne_apply (ρ : Representation k G V) (σ : G) (x : V) :
    cycSubOne ρ σ x = ρ σ x - x :=
  rfl

theorem apply_eq_self_of_generator (ρ : Representation k G V) {σ : G}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {x : V} (hx : ρ σ x = x) (g : G) : ρ g x = x := by
  have := hσ g
  rw [Subgroup.zpowers_eq_closure] at this
  induction this using Subgroup.closure_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy, hx]
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, Module.End.mul_apply, hb, ha]
  | inv a _ ha =>
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem mem_ker_cycSubOne_iff (ρ : Representation k G V) {σ : G}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (x : V) :
    x ∈ (cycSubOne ρ σ).ker ↔ ∀ g, ρ g x = x := by
  rw [AddMonoidHom.mem_ker, cycSubOne_apply, sub_eq_zero]
  exact ⟨fun h => apply_eq_self_of_generator ρ hσ h, fun h => h σ⟩

theorem apply_sub_self_mem_range_cycSubOne (ρ : Representation k G V) {σ : G}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (g : G) (x : V) :
    ρ g x - x ∈ (cycSubOne ρ σ).range := by
  have := hσ g
  rw [Subgroup.zpowers_eq_closure] at this
  induction this using Subgroup.closure_induction generalizing x with
  | mem y hy =>
    rw [Set.mem_singleton_iff.1 hy]
    exact ⟨x, rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : ρ (a * b) x - x = (ρ a (ρ b x) - ρ b x) + (ρ b x - x) := by
      rw [map_mul, Module.End.mul_apply]; abel
    rw [this]
    exact add_mem (ha _) (hb _)
  | inv a _ ha =>
    have : ρ a⁻¹ x - x = -(ρ a (ρ a⁻¹ x) - ρ a⁻¹ x) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      abel
    rw [this]
    exact neg_mem (ha _)

theorem range_cycSubOne_eq_closure (ρ : Representation k G V) {σ : G}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    (cycSubOne ρ σ).range = AddSubgroup.closure {y | ∃ g x, ρ g x - x = y} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact AddSubgroup.subset_closure ⟨σ, x, rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    exact apply_sub_self_mem_range_cycSubOne ρ hσ g x

variable [Fintype G]

def cycNorm (ρ : Representation k G V) : V →+ V :=
  ρ.norm.toAddMonoidHom

theorem cycNorm_apply (ρ : Representation k G V) (x : V) : cycNorm ρ x = ∑ g : G, ρ g x := by
  simp [cycNorm, Representation.norm, LinearMap.sum_apply]

theorem cycSubOne_cycNorm (ρ : Representation k G V) (σ : G) (x : V) :
    cycSubOne ρ σ (cycNorm ρ x) = 0 := by
  rw [cycSubOne_apply, sub_eq_zero]
  exact ρ.self_norm_apply σ x

theorem cycNorm_cycSubOne (ρ : Representation k G V) (σ : G) (x : V) :
    cycNorm ρ (cycSubOne ρ σ x) = 0 := by
  rw [cycSubOne_apply, map_sub, sub_eq_zero]
  exact ρ.norm_self_apply σ x

abbrev CycTateZero (ρ : Representation k G V) (σ : G) : Type _ :=
  KerModRange (cycSubOne ρ σ) (cycNorm ρ)

abbrev CycTateNegOne (ρ : Representation k G V) (σ : G) : Type _ :=
  KerModRange (cycNorm ρ) (cycSubOne ρ σ)

noncomputable def cycHerbrand (ρ : Representation k G V) (σ : G) : ℚ :=
  herbrandQuotient (cycSubOne ρ σ) (cycNorm ρ)

theorem cycHerbrand_eq (ρ : Representation k G V) (σ : G) :
    cycHerbrand ρ σ = (Nat.card (CycTateZero ρ σ) : ℚ) / Nat.card (CycTateNegOne ρ σ) :=
  rfl

end Defs

end GroundTheory.Global

#print axioms GroundTheory.Global.cycHerbrand_eq
