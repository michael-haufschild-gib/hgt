import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.SelmerSubgroupRestrictionLength
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CohomologyContinuousGroupEquiv
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! Local subgroup intersections commute with restricting through
a chain of subgroups. Consequently the index-two bound applies to
restriction between Selmer groups inside a fixed ambient group. -/

noncomputable section

open WindowedLandauTheory.GaloisCohomology

namespace ReciprocityTheory.Gal

variable {R G M I : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

private theorem length_sha1_nested_subgroups (ρ : Representation R G M)
    (D : I → Subgroup G) {U W : Subgroup G} (h : W ≤ U) :
    let T := W.subgroupOf U
    Module.length R (Sha1 ((ρ.comp U.subtype).comp T.subtype)
        (fun i => (((D i).subgroupOf U).subgroupOf T).subtype)
        (fun _ => continuous_subtype_val)) =
      Module.length R (Sha1 (ρ.comp W.subtype)
        (fun i => ((D i).subgroupOf W).subtype) (fun _ => continuous_subtype_val)) := by
  intro T
  let e := (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm
  exact length_sha1_eq_of_continuousMulEquiv ((ρ.comp U.subtype).comp T.subtype) e
    (fun i => ((D i).subgroupOf U).subgroupOf T)

section Dyadic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem length_sha1_le_add_one_of_relIndex_two (ρ : Representation ℤ_[2] G (QZ 2))
    (D : I → Subgroup G) {U W : Subgroup G} (h : W ≤ U)
    (hρ : ContAction ρ) (hidx : W.relIndex U ∣ 2) :
    Module.length ℤ_[2] (Sha1 (ρ.comp U.subtype)
      (fun i => ((D i).subgroupOf U).subtype) (fun _ => continuous_subtype_val)) ≤
      Module.length ℤ_[2] (Sha1 (ρ.comp W.subtype)
        (fun i => ((D i).subgroupOf W).subtype) (fun _ => continuous_subtype_val)) + 1 := by
  have hρU : ContAction (ρ.comp U.subtype) :=
    hρ.comp (continuous_subtype_val.prodMap continuous_id)
  have hbound := length_sha1_le_add_one_of_index_two (ρ.comp U.subtype) (W.subgroupOf U)
    (fun i => (D i).subgroupOf U) hρU hidx
  exact hbound.trans_eq (congrArg (fun x : ℕ∞ => x + 1) (length_sha1_nested_subgroups ρ D h))

end Dyadic

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.length_sha1_le_add_one_of_relIndex_two
