import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationExactness

/-! Restricting absolute Galois automorphisms along a base extension is continuous and induces restriction on unit cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField

section Restriction

variable (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F' Ω] [Algebra F Ω]
  [IsScalarTower F F' Ω]

theorem continuous_restrictScalarsHom_of_tower :
    Continuous (galRestrictScalars F F' Ω) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨S, hS, hSs⟩ := (krullTopology_mem_nhds_one_iff F Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  let b := Module.finBasis F S
  let T : Set Ω := Set.range fun i => (b i : Ω)
  refine ⟨IntermediateField.adjoin F' T, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact ((IsIntegral.of_finite F (b i)).map S.val).tower_top
  · intro σ hσ
    apply hSs
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    have hT : ∀ i, (galRestrictScalars F F' Ω σ) (b i : Ω) = b i := fun i =>
      hσ _ (IntermediateField.subset_adjoin F' T ⟨i, rfl⟩)
    have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω) := by
      calc x = S.val (∑ i, b.repr ⟨x, hx⟩ i • b i) := by rw [b.sum_repr]; rfl
        _ = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => map_smul S.val _ _
    rw [hx', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT]

variable [IsGalois F Ω] [IsGalois F' Ω]

noncomputable def brauerRes : galoisBrauerGroup F Ω ⟶ galoisBrauerGroup F' Ω :=
  cohomologyMapAlong (galRestrictScalars F F' Ω) (continuous_restrictScalarsHom_of_tower F F' Ω)
    (unitsResScalarsHom F F' Ω) 2

theorem brauerRes_eq : brauerRes F F' Ω = cohomologyMapAlong (galRestrictScalars F F' Ω)
    (continuous_restrictScalarsHom_of_tower F F' Ω) (unitsResScalarsHom F F' Ω) 2 :=
  rfl

end Restriction

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerRes
