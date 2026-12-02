import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisCohomologyBaseRestriction

/-! Restriction of automorphisms along a normal algebraic embedding is
continuous for the Krull topologies. -/

namespace GroundTheory.ProfCoh

open IntermediateField

variable (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] [Normal K L]

theorem continuous_restrictNormalHom_of_tower :
    Continuous (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hfin, hE⟩ := (krullTopology_mem_nhds_one_iff K L s).1 hs
  let e := IsScalarTower.toAlgHom K L M
  have hfin' : FiniteDimensional K (E.map e) :=
    (IntermediateField.equivMap E e).toLinearEquiv.finiteDimensional
  rw [Filter.mem_map]
  refine (krullTopology_mem_nhds_one_iff K M _).2 ⟨E.map e, hfin', ?_⟩
  intro σ hσ
  apply hE
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  apply (algebraMap L M).injective
  calc
    algebraMap L M (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L σ x) =
        σ (algebraMap L M x) := AlgEquiv.restrictNormal_commutes σ L x
    _ = algebraMap L M x := hσ (e x) (Set.mem_image_of_mem e hx)

end GroundTheory.ProfCoh
