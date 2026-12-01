import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The norm and augmentation maps describe multiplicative Tate cohomology in degrees zero and minus one. -/

namespace GroundTheory.LocalField

open Finset Filter

section Tate

variable (G M : Type*) [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]

def tateNorm : M →* M where
  toFun x := ∏ g : G, g • x
  map_one' := by simp
  map_mul' x y := by simp only [smul_mul', prod_mul_distrib]

theorem tateNorm_apply (x : M) : tateNorm G M x = ∏ g : G, g • x := rfl

def invariants : Subgroup M where
  carrier := {x | ∀ g : G, g • x = x}
  one_mem' g := smul_one g
  mul_mem' {x y} hx hy g := by rw [smul_mul', hx g, hy g]
  inv_mem' {x} hx g := by rw [smul_inv', hx g]

omit [Fintype G] in
theorem mem_invariants {x : M} : x ∈ invariants G M ↔ ∀ g : G, g • x = x := Iff.rfl

def augmentation : Subgroup M :=
  Subgroup.closure {y | ∃ (g : G) (x : M), g • x / x = y}

abbrev TateZero : Type _ :=
  invariants G M ⧸ (tateNorm G M).range.subgroupOf (invariants G M)

abbrev TateNegOne : Type _ :=
  (tateNorm G M).ker ⧸ (augmentation G M).subgroupOf (tateNorm G M).ker

def augMap : (G → M) →* M where
  toFun m := ∏ g : G, g • m g / m g
  map_one' := by simp
  map_mul' m m' := by
    simp only [Pi.mul_apply, smul_mul', ← prod_mul_distrib, div_mul_div_comm]

theorem augMap_apply (m : G → M) : augMap G M m = ∏ g : G, g • m g / m g := rfl

variable {G M}

theorem smul_tateNorm (g : G) (x : M) : g • tateNorm G M x = tateNorm G M x := by
  rw [tateNorm_apply, Finset.smul_prod']
  simp_rw [smul_smul]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

theorem tateNorm_smul (g : G) (x : M) : tateNorm G M (g • x) = tateNorm G M x := by
  simp_rw [tateNorm_apply, smul_smul]
  exact Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

theorem tateNorm_mem_invariants (x : M) : tateNorm G M x ∈ invariants G M :=
  fun g => smul_tateNorm g x

theorem tateNorm_augMap (m : G → M) : tateNorm G M (augMap G M m) = 1 := by
  rw [augMap_apply, map_prod]
  refine prod_eq_one fun g _ => ?_
  rw [map_div, tateNorm_smul, div_self']

theorem augmentation_eq_range : augmentation G M = (augMap G M).range := by
  classical
  apply le_antisymm
  · rw [augmentation, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    refine ⟨Pi.mulSingle g x, ?_⟩
    rw [augMap_apply, Fintype.prod_eq_single g (fun h hh => by simp [Pi.mulSingle_eq_of_ne hh])]
    simp
  · rintro _ ⟨m, rfl⟩
    exact Subgroup.prod_mem _ fun g _ => Subgroup.subset_closure ⟨g, m g, rfl⟩

theorem subsingleton_tateZero_iff :
    Subsingleton (TateZero G M) ↔ ∀ x : M, (∀ g : G, g • x = x) → ∃ y, tateNorm G M y = x := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top]
  exact ⟨fun h x hx => h hx, fun h x hx => h x hx⟩

theorem subsingleton_tateNegOne_iff :
    Subsingleton (TateNegOne G M) ↔ ∀ x : M, tateNorm G M x = 1 → x ∈ augmentation G M := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top]
  exact ⟨fun h x hx => h hx, fun h x hx => h x hx⟩

end Tate

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.subsingleton_tateNegOne_iff
