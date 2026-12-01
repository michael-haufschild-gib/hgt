import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionFormula

/-! Compact averaging commutes with intertwining maps and acts as
the identity on coinvariants. -/

noncomputable section

namespace Representation

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})
    (hσ : ∀ w : W, IsOpen {g : G | σ g w = w})
    (K : Subgroup G) (hK : IsCompact (K : Set G))

theorem compactFixedProjection_map (f : ρ.IntertwiningMap σ) (v : V) :
    f (compactFixedProjection ρ hρ K hK v) = compactFixedProjection σ hσ K hK (f v) := by
  let r : Representation ℂ K V := ρ.comp K.subtype
  let U := r.vectorStabilizer v
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen (U : Set K) := (hρ v).preimage continuous_subtype_val
  letI : Finite (K ⧸ U) := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (K ⧸ U)
  have hv (k : K) (hk : k ∈ U) : ρ k.val v = v := hk
  have hfv (k : K) (hk : k ∈ U) : σ k.val (f v) = f v := by
    rw [← IntertwiningMap.isIntertwining ρ σ f, hv k hk]
  rw [compactFixedProjection_eq_cosetAverage ρ hρ K hK U v hv,
    compactFixedProjection_eq_cosetAverage σ hσ K hK U (f v) hfv, map_smul]
  congr 1
  simp only [cosetSum, LinearMap.sum_apply]
  change f (∑ q : K ⧸ U, ρ q.out.val v) = ∑ q : K ⧸ U, σ q.out.val (f v)
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => IntertwiningMap.isIntertwining ρ σ f q.out.val v

theorem compactFixedProjection_mk (v : V) :
    Coinvariants.mk ρ (compactFixedProjection ρ hρ K hK v) = Coinvariants.mk ρ v := by
  let r : Representation ℂ K V := ρ.comp K.subtype
  let U := r.vectorStabilizer v
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen (U : Set K) := (hρ v).preimage continuous_subtype_val
  letI : Finite (K ⧸ U) := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (K ⧸ U)
  rw [compactFixedProjection_eq_cosetAverage ρ hρ K hK U v (fun _ hk => hk),
    map_smul, cosetSum, LinearMap.sum_apply]
  change _ • Coinvariants.mk ρ (∑ q : K ⧸ U, ρ q.out.val v) = _
  rw [map_sum]
  have hc : (Fintype.card (K ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem compactFixedProjection_eq_zero_of_mem_ker {v : V}
    (hv : v ∈ Coinvariants.ker (ρ.comp K.subtype)) :
    compactFixedProjection ρ hρ K hK v = 0 := by
  apply (show Coinvariants.ker (ρ.comp K.subtype) ≤ LinearMap.ker
    (compactFixedProjection ρ hρ K hK) from ?_) hv
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, v⟩, rfl⟩
  change compactFixedProjection ρ hρ K hK (ρ g.val v - v) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (compactFixedProjection_act ρ hρ K hK g v)

end Representation

#print axioms Representation.compactFixedProjection_map
#print axioms Representation.compactFixedProjection_mk
