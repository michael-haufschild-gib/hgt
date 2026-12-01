import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionIntegral
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionFormula
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentCoinvariants

/-! A vector vanishing in the coinvariants is killed by an average over
one compact open subgroup. The average at an evaluation functional
is supported on the corresponding compact orbit. -/

noncomputable section

open scoped Topology

namespace Representation

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})

theorem exists_compactOpen_projection_eq_zero_of_coinvariant_mk_eq_zero
    (cofinal : ∀ C : Set G, IsCompact C → ∃ K : CompactOpenSubgroup G, C ⊆ K.val)
    (v : V) (hv : Coinvariants.mk ρ v = 0) :
    ∃ K : CompactOpenSubgroup G, compactFixedProjection ρ hρ K.val.toSubgroup K.2 v = 0 := by
  have hG (S : Finset G) : ∃ K : Subgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ S, g ∈ K := by
    obtain ⟨K, hK⟩ := cofinal S S.finite_toSet.isCompact
    exact ⟨K.val.toSubgroup, K.2, fun _ hg => hK hg⟩
  have hvk : v ∈ Coinvariants.ker ρ := by rwa [Coinvariants.mk_eq_zero] at hv
  obtain ⟨L, hLc, hker⟩ := exists_compact_coinvariant_relation ρ hG hvk
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  have hproj : compactFixedProjection ρ hρ L hLc v = 0 := by
    apply (Submodule.projection_apply_eq_zero_iff
      (invariants_isCompl_coinvariantKer_of_compact (ρ.comp L.subtype)
        (fun w => (hρ w).preimage continuous_subtype_val))).mpr hker
  obtain ⟨K, hK⟩ := cofinal L hLc
  refine ⟨K, ?_⟩
  rw [← compactFixedProjection_larger_apply ρ hρ L K.val.toSubgroup hLc K.2 hK v, hproj, map_zero]

theorem compactFixedProjection_evaluation_eq_of_orbit
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (e : V →ₗ[ℂ] W)
    (v : V) (hv : ∀ k : K, e (ρ k.val v) = e v) :
    e (compactFixedProjection ρ hρ K hK v) = e v := by
  let r : Representation ℂ K V := ρ.comp K.subtype
  let U := r.vectorStabilizer v
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen (U : Set K) := (hρ v).preimage continuous_subtype_val
  letI : Finite (K ⧸ U) := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (K ⧸ U)
  rw [compactFixedProjection_eq_cosetAverage ρ hρ K hK U v (fun _ hu => hu),
    cosetSum, map_smul, LinearMap.sum_apply, map_sum]
  change _ • ∑ q : K ⧸ U, e (ρ q.out.val v) = e v
  have hc : (Fintype.card (K ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem compactFixedProjection_evaluation_eq_zero_of_orbit
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (e : V →ₗ[ℂ] W)
    (v : V) (hv : ∀ k : K, e (ρ k.val v) = 0) :
    e (compactFixedProjection ρ hρ K hK v) = 0 := by
  have he : e v = 0 := by simpa using hv 1
  rw [compactFixedProjection_evaluation_eq_of_orbit ρ hρ K hK e v (fun k => (hv k).trans he.symm), he]

end Representation

#print axioms Representation.exists_compactOpen_projection_eq_zero_of_coinvariant_mk_eq_zero
