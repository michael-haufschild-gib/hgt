import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionFormula
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactCosetSupportCount

/-! If an averaged orbit evaluation is supported in a product of
subgroups, its larger compact average is given by the intersection count. -/

noncomputable section

namespace Representation

variable {G V E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]

theorem compactFixedProjection_evaluation_larger
    (τ : Representation ℂ G V) (hτ : ∀ u : V, IsOpen {g : G | τ g u = u})
    (A K H : Subgroup G) (hKH : K ≤ H) (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G))
    (hidx : K.relIndex H ≠ 0) (u : V) (ell : V →ₗ[ℂ] E)
    (f : G → E) (hf : ∀ g, f g = ell (τ g (compactFixedProjection τ hτ K hK u)))
    (hA : ∀ a ∈ A, ∀ x, f (a * x) = f x)
    (hsupp : ∀ y ∈ H, f y ≠ 0 → ∃ a ∈ A, ∃ k ∈ K, y = a * k) :
    ell (compactFixedProjection τ hτ H hH u) =
      ((K.relIndex H : ℂ)⁻¹ * ((K ⊓ A).relIndex (H ⊓ A) : ℂ)) • f 1 := by
  let u₀ := compactFixedProjection τ hτ K hK u
  have hfix (k : K) : τ k.val u₀ = u₀ := compactFixedProjection_fixed τ hτ K hK u k
  have hright (k : G) (hk : k ∈ K) (x : G) : f (x * k) = f x := by
    rw [hf, hf, map_mul, Module.End.mul_apply]
    exact congrArg (fun z => ell (τ x z)) (hfix ⟨k, hk⟩)
  let U := K.subgroupOf H
  letI : U.FiniteIndex := ⟨hidx⟩
  letI := Fintype.ofFinite (H ⧸ U)
  letI : ((K ⊓ A).subgroupOf (H ⊓ A)).FiniteIndex :=
    ⟨intersection_relIndex_ne_zero A K H hidx⟩
  letI := Fintype.ofFinite ((H ⊓ A : Subgroup G) ⧸ (K ⊓ A).subgroupOf (H ⊓ A))
  have hu₀ (k : H) (hk : k ∈ U) : τ k.val u₀ = u₀ := hfix ⟨k.val, hk⟩
  have hsame := compactFixedProjection_larger_apply τ hτ K H hK hH hKH u
  have hsum : ell (compactFixedProjection τ hτ H hH u₀) =
      (Fintype.card (H ⧸ U) : ℂ)⁻¹ • ∑ q : H ⧸ U, f q.out.val := by
    rw [compactFixedProjection_eq_cosetAverage τ hτ H hH U u₀ hu₀, map_smul,
      cosetSum, LinearMap.sum_apply, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => (hf q.out.val).symm
  have hcount := sum_cosets_eq_intersection_index_smul A K H hKH f hA hright hsupp
  have hcard : Fintype.card (H ⧸ U) = K.relIndex H := Nat.card_eq_fintype_card.symm
  rw [← hsame, hsum, hcount, hcard, smul_smul]

end Representation

#print axioms Representation.compactFixedProjection_evaluation_larger
