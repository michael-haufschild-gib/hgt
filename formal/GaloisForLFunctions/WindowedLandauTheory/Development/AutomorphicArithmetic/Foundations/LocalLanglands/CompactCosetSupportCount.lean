import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactOpenRelativeVolume
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Coset.Basic

/-! Cosets in a compact subgroup supported in a product of two
subgroups are counted by the corresponding cosets of their intersections. -/

noncomputable section

namespace Representation

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (A K H : Subgroup G)

/-- Left cosets of the intersection inject into left cosets in the ambient subgroup. -/
def intersectionCosetInclusion :
    (H ⊓ A : Subgroup G) ⧸ (K ⊓ A).subgroupOf (H ⊓ A) → H ⧸ K.subgroupOf H :=
  fun r => QuotientGroup.mk (Subgroup.inclusion (inf_le_left : H ⊓ A ≤ H) r.out)

theorem intersectionCosetInclusion_injective :
    Function.Injective (intersectionCosetInclusion A K H) := by
  intro r r' h
  unfold intersectionCosetInclusion at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  rw [← QuotientGroup.out_eq' r, ← QuotientGroup.out_eq' r', QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · simpa using h
  · exact A.mul_mem (A.inv_mem r.out.2.2) r'.out.2.2

theorem intersection_relIndex_ne_zero (hK : K.relIndex H ≠ 0) :
    (K ⊓ A).relIndex (H ⊓ A) ≠ 0 := by
  letI : (K.subgroupOf H).FiniteIndex := ⟨hK⟩
  letI : Finite ((H ⊓ A : Subgroup G) ⧸ (K ⊓ A).subgroupOf (H ⊓ A)) :=
    Finite.of_injective _ (intersectionCosetInclusion_injective A K H)
  exact Subgroup.index_ne_zero_of_finite

private theorem intersectionCosetInclusion_mk (a : ↥(H ⊓ A : Subgroup G)) :
    intersectionCosetInclusion A K H (QuotientGroup.mk a) =
      QuotientGroup.mk (Subgroup.inclusion (inf_le_left : H ⊓ A ≤ H) a) := by
  unfold intersectionCosetInclusion
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul ((K ⊓ A).subgroupOf (H ⊓ A)) a
  rw [hz, map_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have hzK := (Subgroup.mem_subgroupOf.1 z.2).1
  change ((a.val * z.val.val)⁻¹ * a.val) ∈ K
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using K.inv_mem hzK

theorem intersectionCosetInclusion_range (hKH : K ≤ H) (y : H)
    (hy : ∃ a ∈ A, ∃ k ∈ K, y.val = a * k) :
    (y : H ⧸ K.subgroupOf H) ∈ Set.range (intersectionCosetInclusion A K H) := by
  obtain ⟨a, ha, k, hk, he⟩ := hy
  have haH : a ∈ H := by
    rw [show a = y.val * k⁻¹ by rw [he, mul_inv_cancel_right]]
    exact H.mul_mem y.2 (H.inv_mem (hKH hk))
  let z : ↥(H ⊓ A : Subgroup G) := ⟨a, haH, ha⟩
  refine ⟨QuotientGroup.mk z, ?_⟩
  rw [intersectionCosetInclusion_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change a⁻¹ * y.val ∈ K
  rw [he, inv_mul_cancel_left]
  exact hk

theorem sum_cosets_eq_intersection_index_smul (hKH : K ≤ H)
    [Fintype (H ⧸ K.subgroupOf H)]
    [Fintype ((H ⊓ A : Subgroup G) ⧸ (K ⊓ A).subgroupOf (H ⊓ A))]
    (f : G → W) (hA : ∀ a ∈ A, ∀ x, f (a * x) = f x)
    (hK : ∀ k ∈ K, ∀ x, f (x * k) = f x)
    (hsupp : ∀ y ∈ H, f y ≠ 0 → ∃ a ∈ A, ∃ k ∈ K, y = a * k) :
    (∑ r : H ⧸ K.subgroupOf H, f r.out.val) =
      ((K ⊓ A).relIndex (H ⊓ A) : ℂ) • f 1 := by
  classical
  let j := intersectionCosetInclusion A K H
  have hzero (r : H ⧸ K.subgroupOf H) (hr : r ∉ Set.range j) : f r.out.val = 0 := by
    by_contra hne
    apply hr
    have h := intersectionCosetInclusion_range A K H hKH r.out (hsupp _ r.out.2 hne)
    simpa only [QuotientGroup.out_eq'] using h
  have hval (r : (H ⊓ A : Subgroup G) ⧸ (K ⊓ A).subgroupOf (H ⊓ A)) :
      f (j r).out.val = f 1 := by
    change f ((QuotientGroup.mk (Subgroup.inclusion (inf_le_left : H ⊓ A ≤ H) r.out) :
      H ⧸ K.subgroupOf H).out.val) = f 1
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf H)
      (Subgroup.inclusion (inf_le_left : H ⊓ A ≤ H) r.out)
    rw [hz, Subgroup.coe_mul, Subgroup.coe_inclusion, hK z.val.val z.2]
    simpa only [mul_one] using hA r.out.val r.out.2.2 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j))
    (fun r _ hr => hzero r (by
      rintro ⟨q, rfl⟩
      exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ q)))),
    Finset.sum_image (fun _ _ _ _ h => intersectionCosetInclusion_injective A K H h)]
  change (∑ r : (H ⊓ A : Subgroup G) ⧸ (K ⊓ A).subgroupOf (H ⊓ A), f (j r).out.val) =
    ((K ⊓ A).relIndex (H ⊓ A) : ℂ) • f 1
  simp only [hval, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]

end Representation

#print axioms Representation.sum_cosets_eq_intersection_index_smul
