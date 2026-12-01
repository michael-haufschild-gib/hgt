import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbsoluteFieldFixingSubgroup
import Mathlib.FieldTheory.KrullTopology

/-! The absolute Galois group over an embedded field is the
corresponding fixing subgroup with its induced Krull topology. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Two

private theorem mem_nhds_one_gal_iff_exists_finset_fixing (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (s : Set Gal(L/K)) :
    s ∈ nhds (1 : Gal(L/K)) ↔ ∃ S : Finset L, {σ : Gal(L/K) | ∀ x ∈ S, σ x = x} ⊆ s := by
  classical
  constructor
  · intro hs
    obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K L s).mp hs
    let b := Module.finBasis K F
    refine ⟨Finset.univ.image (fun i => (b i : L)), fun σ hσ => hFs ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hb : ∀ i, σ (b i : L) = b i := fun i => hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hy' : y = ∑ i, (b.repr ⟨y, hy⟩ i) • (b i : L) := by
      have h := congrArg (fun z : F => (z : L)) (b.sum_repr ⟨y, hy⟩)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
      exact h.symm
    rw [hy', map_sum]
    simp [map_smul, hb]
  · rintro ⟨S, hS⟩
    refine Filter.mem_of_superset ?_ hS
    have : {σ : Gal(L/K) | ∀ x ∈ S, σ x = x} =
        ⋂ x ∈ S, (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)) := by
      ext σ
      simp [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    rw [this]
    exact (isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x).mem_nhds (by simp)

variable (k E Ω : Type) [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω]

def galEmb : G E Ω →* G k Ω := AlgEquiv.restrictScalarsHom k

def galOfMulEquiv : G E Ω ≃* galOf k E Ω where
  toFun σ := ⟨galEmb k E Ω σ, fun x => σ.commutes x⟩
  invFun σ := { σ.val.toRingEquiv with commutes' := σ.property }
  left_inv σ := by ext x; rfl
  right_inv σ := by apply Subtype.ext; ext x; rfl
  map_mul' σ τ := by apply Subtype.ext; ext x; rfl

theorem isEmbedding_restrictScalars_absGalois [IsAlgClosure k Ω] [IsAlgClosure E Ω] :
    Topology.IsEmbedding (galEmb k E Ω) := by
  haveI : Algebra.IsIntegral k Ω := IsAlgClosure.isAlgebraic.isIntegral
  haveI : Algebra.IsIntegral E Ω := IsAlgClosure.isAlgebraic.isIntegral
  refine ⟨?_, fun σ τ h => ?_⟩
  · rw [IsTopologicalGroup.isInducing_iff_nhds_one]
    ext s
    rw [Filter.mem_comap]
    constructor
    · intro hs
      obtain ⟨S, hS⟩ := (mem_nhds_one_gal_iff_exists_finset_fixing E Ω s).mp hs
      exact ⟨{σ : G k Ω | ∀ x ∈ S, σ x = x},
        (mem_nhds_one_gal_iff_exists_finset_fixing k Ω _).mpr ⟨S, subset_rfl⟩,
        fun σ hσ => hS hσ⟩
    · rintro ⟨t, ht, hts⟩
      obtain ⟨S, hS⟩ := (mem_nhds_one_gal_iff_exists_finset_fixing k Ω t).mp ht
      exact (mem_nhds_one_gal_iff_exists_finset_fixing E Ω s).mpr ⟨S, fun σ hσ => hts (hS hσ)⟩
  · ext x
    exact DFunLike.congr_fun h x

def galOfContinuousMulEquiv [CharZero E] [IsAlgClosure k Ω] [IsAlgClosure E Ω] :
    G E Ω ≃ₜ* galOf k E Ω := by
  let e := galOfMulEquiv k E Ω
  have h := isEmbedding_restrictScalars_absGalois k E Ω
  have h₁ : Continuous e := h.continuous.subtype_mk _
  letI : IsGalois E Ω := IsAlgClosure.isGalois E Ω
  exact { toMulEquiv := e
          continuous_toFun := h₁
          continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousClosed h₁ h₁.isClosedMap).continuous_invFun }

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.galOfContinuousMulEquiv
