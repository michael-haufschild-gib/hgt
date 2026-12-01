import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjection
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactCosetSum
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothSubrepresentation

/-! Compact fixed projection has a finite-coset formula at any level
fixing the vector. Compact projections for nested subgroups absorb
one another in the order needed for averaging over a larger subgroup. -/

noncomputable section

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})

theorem compactFixedProjection_eq_cosetAverage (K : Subgroup G) (hK : IsCompact (K : Set G))
    (U : Subgroup K) [Fintype (K ⧸ U)] (v : V)
    (hv : ∀ u ∈ U, ρ u.val v = v) :
    compactFixedProjection ρ hρ K hK v =
      (Fintype.card (K ⧸ U) : ℂ)⁻¹ • cosetSum (ρ.comp K.subtype) U v := by
  let P := compactFixedProjection ρ hρ K hK
  let r : Representation ℂ K V := ρ.comp K.subtype
  have hfix := cosetSum_mem_invariants r U hv
  have he : P (cosetSum r U v) = cosetSum r U v :=
    compactFixedProjection_eq_self ρ hρ K hK hfix
  have hs : P (cosetSum r U v) = (Fintype.card (K ⧸ U) : ℂ) • P v := by
    rw [cosetSum, LinearMap.sum_apply, map_sum]
    change ∑ q : K ⧸ U, P (ρ q.out.val v) = _
    simp only [P, compactFixedProjection_act, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  rw [← he, hs, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem compactFixedProjection_larger_apply (K H : Subgroup G)
    (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G))
    (hKH : K ≤ H) (v : V) :
    compactFixedProjection ρ hρ H hH (compactFixedProjection ρ hρ K hK v) =
      compactFixedProjection ρ hρ H hH v := by
  classical
  let r : Representation ℂ K V := ρ.comp K.subtype
  let U := r.vectorStabilizer v
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen (U : Set K) := (hρ v).preimage continuous_subtype_val
  letI : Finite (K ⧸ U) := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (K ⧸ U)
  have hv (u : K) (hu : u ∈ U) : ρ u.val v = v := hu
  rw [compactFixedProjection_eq_cosetAverage ρ hρ K hK U v hv, map_smul, cosetSum,
    LinearMap.sum_apply, map_sum]
  have hs : ∀ q : K ⧸ U, compactFixedProjection ρ hρ H hH ((ρ.comp K.subtype) q.out v) =
      compactFixedProjection ρ hρ H hH v := fun q =>
    compactFixedProjection_act ρ hρ H hH ⟨q.out.val, hKH q.out.2⟩ v
  have hc : (Fintype.card (K ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hs, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

end Representation

#print axioms Representation.compactFixedProjection_eq_cosetAverage
#print axioms Representation.compactFixedProjection_larger_apply
