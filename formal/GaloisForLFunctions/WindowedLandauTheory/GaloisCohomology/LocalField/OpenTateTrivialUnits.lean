import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalBasisPrincipalUnitGradedPieces
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.TateTrivialityOfCompleteFiltration

/-! Deep normal-basis principal units form an open subgroup with trivial norm and augmentation quotients. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Finset

section Main

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] in
open scoped Pointwise in

theorem normalLattice_eq_smul_span (π : 𝒪[K]) (θ : L) (s : ℕ) :
    normalLattice π θ s = π ^ s • Submodule.span 𝒪[K] (Set.range fun σ : Gal(L/K) => σ θ) := by
  rw [normalLattice, ← Set.smul_set_range, Submodule.span_smul]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in

theorem span_conjugates_eq_top {θ : L} (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) :
    Submodule.span K (Set.range fun σ : Gal(L/K) => σ θ) = ⊤ := by
  have := (basisOfLinearIndependentOfCardEqFinrank hθ
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L))).span_eq
  simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using this

namespace NormalLatticeData

variable (D : NormalLatticeData K L)

theorem isOpen_units (j : ℕ) : IsOpen (D.units j : Set 𝒪[L]ˣ) := by
  have h : (D.units j : Set 𝒪[L]ˣ) =
      (fun u : 𝒪[L]ˣ => unitVal u - 1) ⁻¹' (D.lat (D.k + j) : Set L) := rfl
  rw [h]
  exact (isOpen_normalLattice D.π D.θ D.irreducible D.linearIndependent _).preimage
    ((continuous_subtype_val.comp Units.continuous_val).sub continuous_const)

attribute [local instance] action

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [IsGalois K L] in

theorem subsingleton_tate :
    Subsingleton (TateZero Gal(L/K) (D.units 0)) ∧ Subsingleton (TateNegOne Gal(L/K) (D.units 0)) :=
  subsingleton_tate_of_complete D.filt D.filt_zero D.filt_complete D.filt_separated
    D.subsingleton_tateZero_gr D.subsingleton_tateNegOne_gr

end NormalLatticeData

open scoped Pointwise in

theorem exists_openSubgroup_units_tateTrivial :
    ∃ (π : 𝒪[K]) (θ : L) (k : ℕ), Irreducible π ∧ (LinearIndependent K fun σ : Gal(L/K) => σ θ) ∧
      Submodule.span K (Set.range fun σ : Gal(L/K) => σ θ) = ⊤ ∧
      (∀ σ : Gal(L/K), σ θ ∈ 𝒪[L]) ∧
      ∃ (V : Subgroup 𝒪[L]ˣ)
        (hV : ∀ σ : Gal(L/K), ∀ u ∈ V, ∃ w ∈ V, ((w : 𝒪[L]) : L) = σ ((u : 𝒪[L]) : L)),
        (∀ u : 𝒪[L]ˣ, u ∈ V ↔
          ((u : 𝒪[L]) : L) - 1 ∈ π ^ k • Submodule.span 𝒪[K] (Set.range fun σ : Gal(L/K) => σ θ)) ∧
        IsOpen (V : Set 𝒪[L]ˣ) ∧
        (letI := stableUnitsAction V hV;
          Subsingleton (TateZero Gal(L/K) V) ∧ Subsingleton (TateNegOne Gal(L/K) V)) := by
  obtain ⟨D⟩ := NormalLatticeData.nonempty K L
  refine ⟨D.π, D.θ, D.k, D.irreducible, D.linearIndependent,
    span_conjugates_eq_top D.linearIndependent, D.integer, D.units 0, D.units_zero_stable,
    fun u => ?_, D.isOpen_units 0, D.subsingleton_tate⟩
  rw [← normalLattice_eq_smul_span]
  exact Iff.rfl

end Main

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.exists_openSubgroup_units_tateTrivial
