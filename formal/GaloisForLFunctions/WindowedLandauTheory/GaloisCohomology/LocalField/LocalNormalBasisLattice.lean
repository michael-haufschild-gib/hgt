import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalBasisLattice

/-! A finite local Galois extension has an integral normal-basis generator and its scaled lattices are open. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Finset

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [Algebra K L]

variable [FiniteDimensional K L]

section Existence

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

omit [FiniteDimensional K L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] in

theorem valuation_algebraMap_lt_one {π : 𝒪[K]} (hπ : Irreducible π) :
    valuation L (algebraMap K L (π : K)) < 1 :=
  (Valuation.HasExtension.val_map_lt_one_iff (valuation K) (valuation L) _).mpr
    (valuation_lt_one_of_mem_maximalIdeal ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit))

variable [IsGalois K L]

theorem exists_normalBasis_integer {π : 𝒪[K]} (hπ : Irreducible π) :
    ∃ θ : L, (LinearIndependent K fun σ : Gal(L/K) => σ θ) ∧ ∀ σ : Gal(L/K), σ θ ∈ 𝒪[L] := by
  let θ₀ : L := IsGalois.normalBasis K L 1
  have hθ₀ : LinearIndependent K fun σ : Gal(L/K) => σ θ₀ := by
    have := (IsGalois.normalBasis K L).linearIndependent
    convert this using 1
    funext σ
    rw [IsGalois.normalBasis_apply]
  choose n hn using fun σ : Gal(L/K) =>
    exists_pow_mul_mem_integer_of_lt_one (valuation_algebraMap_lt_one (L := L) hπ) (σ θ₀)
  let c : K := (π : K) ^ univ.sup n
  have hc : c ≠ 0 := pow_ne_zero _ fun h => hπ.ne_zero (Subtype.ext h)
  refine ⟨c • θ₀, ?_, fun σ => ?_⟩
  · rw [Fintype.linearIndependent_iff] at hθ₀ ⊢
    intro g hg σ
    have := hθ₀ (fun τ => g τ * c) (by simpa [map_smul, smul_smul] using hg) σ
    exact (mul_eq_zero.mp this).resolve_right hc
  · rw [map_smul, Algebra.smul_def, map_pow]
    exact hn σ _ (le_sup (mem_univ σ))

end Existence

section Open

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [IsGalois K L]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L] [IsGalois K L]
  [ValuativeExtension K L] in
private theorem t2Space_isNonarchimedeanLocalField_singleBlock : T2Space L := by
  let := IsTopologicalAddGroup.rightUniformSpace L
  have := isUniformAddGroup_of_addCommGroup (G := L)
  infer_instance

variable (π : 𝒪[K]) (θ : L)

theorem isOpen_normalLattice (hπ : Irreducible π) (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ)
    (s : ℕ) : IsOpen (normalLattice π θ s : Set L) := by
  have := t2Space_isNonarchimedeanLocalField_singleBlock (L := L)
  have hπ0 : algebraMap K L (π : K) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    exact fun h => hπ.ne_zero (Subtype.ext h)
  have hcont : Continuous fun c : Gal(L/K) → 𝒪[K] => π ^ s • ∑ σ, c σ • σ θ := by
    simp_rw [integer_smul_eq, Finset.mul_sum]
    refine continuous_finsetSum _ fun σ _ => ?_
    simp_rw [← Algebra.smul_def, smul_smul]
    refine Continuous.smul ?_ continuous_const
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply σ))
  have hcpt : IsCompact (normalLattice π θ s : Set L) := by
    have : (normalLattice π θ s : Set L) = Set.range fun c : Gal(L/K) → 𝒪[K] =>
        π ^ s • ∑ σ, c σ • σ θ := by
      ext x
      exact (mem_normalLattice_iff π θ).trans (by simp)
    rw [this]
    exact isCompact_range hcont
  let A : ℕ → Set L := fun n => (fun y => algebraMap K L (π : K) ^ n * y) ⁻¹' normalLattice π θ s
  have hA : ∀ n, IsClosed (A n) := fun n =>
    hcpt.isClosed.preimage (continuous_const.mul continuous_id)
  have hU : ⋃ n, A n = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_pow_smul_mem_normalLattice π θ hπ hθ y
    have h := pow_smul_mem_normalLattice π θ (u := s) (hn n le_rfl)
    rw [zero_add, ← mul_smul, ← pow_add, add_comm, integer_smul_eq] at h
    exact ⟨n + s, by simpa [A] using h⟩
  obtain ⟨n, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hA hU
  let h : L ≃ₜ L := Homeomorph.mulLeft₀ (algebraMap K L (π : K) ^ n) (pow_ne_zero n hπ0)
  have hsub : h '' interior (A n) ⊆ normalLattice π θ s := by
    rintro _ ⟨y, hy, rfl⟩
    exact (interior_subset hy : y ∈ A n)
  exact AddSubgroup.isOpen_of_mem_nhds (normalLattice π θ s).toAddSubgroup
    (Filter.mem_of_superset ((h.isOpenMap _ isOpen_interior).mem_nhds ⟨y₀, hy₀, rfl⟩) hsub)

end Open

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.isOpen_normalLattice
