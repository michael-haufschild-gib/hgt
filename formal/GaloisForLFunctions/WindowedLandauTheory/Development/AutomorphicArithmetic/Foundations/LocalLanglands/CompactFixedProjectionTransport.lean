import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionFormula

/-! Compact averaging commutes with linear intertwiners when the
acting compact subgroup is transported by a surjective homomorphism. -/

noncomputable section

namespace Representation

variable {G H V W : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})
    (hσ : ∀ w : W, IsOpen {g : H | σ g w = w})
    (K : Subgroup G) (L : Subgroup H)
    (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set H))

theorem compactFixedProjection_transport (a : K →* L) (ha : Function.Surjective a)
    (F : V →ₗ[ℂ] W) (hF : ∀ (k : K) v, F (ρ k.val v) = σ (a k).val (F v)) (v : V) :
    F (compactFixedProjection ρ hρ K hK v) = compactFixedProjection σ hσ L hL (F v) := by
  let A := compactFixedProjection ρ hρ K hK
  let B := compactFixedProjection σ hσ L hL
  have hfix : F (A v) ∈ invariants (σ.comp L.subtype) := by
    rintro l
    obtain ⟨k, rfl⟩ := ha l
    change σ (a k).val (F (A v)) = F (A v)
    rw [← hF, show ρ k.val (A v) = A v from compactFixedProjection_fixed ρ hρ K hK v k]
  rw [← compactFixedProjection_eq_self σ hσ L hL hfix]
  change B (F (A v)) = B (F v)
  let ρK : Representation ℂ K V := ρ.comp K.subtype
  let U := ρK.vectorStabilizer v
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen (U : Set K) := (hρ v).preimage continuous_subtype_val
  letI : Finite (K ⧸ U) := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (K ⧸ U)
  rw [show A v = _ from compactFixedProjection_eq_cosetAverage ρ hρ K hK U v (fun _ hk => hk)]
  simp only [map_smul, cosetSum, LinearMap.sum_apply, map_sum]
  change _ • ∑ q : K ⧸ U, B (F (ρ q.out.val v)) = B (F v)
  have he (q : K ⧸ U) : B (F (ρ q.out.val v)) = B (F v) := by
    rw [hF]
    exact compactFixedProjection_act σ hσ L hL (a q.out) (F v)
  have hc : (Fintype.card (K ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

end Representation

#print axioms Representation.compactFixedProjection_transport
