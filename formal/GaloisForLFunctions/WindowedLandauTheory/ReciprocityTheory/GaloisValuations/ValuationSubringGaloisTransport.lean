import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global

/-! Pullback along a field isomorphism preserves the valuation
conditions defining decomposition and inertia. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace ReciprocityTheory.Gal

theorem valuation_comap_lt_one {Ω Ω' : Type*} [Field Ω] [Field Ω'] {σ : Ω ≃+* Ω'} {A : ValuationSubring Ω}
    {A' : ValuationSubring Ω'} (hA : ∀ x, x ∈ A ↔ σ x ∈ A') (x : Ω) :
    A.valuation x < 1 ↔ A'.valuation (σ x) < 1 := by
  rw [valuation_lt_one_iff' (Ω := Ω), valuation_lt_one_iff' (Ω := Ω'), ← hA, ← map_inv₀, ← hA,
    map_eq_zero_iff _ σ.injective]

variable {F F' Ω Ω' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']
    [Field Ω] [Field Ω'] [Algebra F Ω] [Algebra F' Ω']

theorem valuationSubring_galois_transport
    (σ : Ω ≃+* Ω') (φ : G F' Ω' →* G F Ω) (hφ : ∀ g x, σ (φ g x) = g (σ x))
    (A : ValuationSubring Ω) (A' : ValuationSubring Ω') (hA : ∀ x, x ∈ A ↔ σ x ∈ A') :
    (∀ g, φ g ∈ Dec (F := F) A ↔ g ∈ Dec (F := F') A') ∧
      (∀ g, φ g ∈ Ine (F := F) A ↔ g ∈ Ine (F := F') A') := by
  have hD : ∀ g, φ g ∈ Dec (F := F) A ↔ g ∈ Dec (F := F') A' := by
    intro g
    constructor
    · intro hg
      rw [mem_Dec]
      ext y
      obtain ⟨x, rfl⟩ := σ.surjective y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, ← hφ, ← hA, ← hA, map_inv]
      exact apply_mem_iff_of_mem_Dec ((Dec (F := F) A).inv_mem hg) _
    · intro hg
      rw [mem_Dec]
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, AlgEquiv.smul_def, hA, hA, hφ]
      exact apply_mem_iff_of_mem_Dec ((Dec (F := F') A').inv_mem hg) _
  refine ⟨hD, ?_⟩
  · intro g
    constructor
    · intro hg
      refine ⟨(hD g).1 hg.1, fun y hy => ?_⟩
      obtain ⟨x, rfl⟩ := σ.surjective y
      rw [← hφ, ← map_sub, ← valuation_comap_lt_one hA]
      exact hg.2 _ ((A.valuation_le_one_iff _).2 ((hA x).2 ((A'.valuation_le_one_iff _).1 hy)))
    · intro hg
      refine ⟨(hD g).2 hg.1, fun x hx => ?_⟩
      rw [valuation_comap_lt_one hA, map_sub, hφ]
      exact hg.2 _ ((A'.valuation_le_one_iff _).2 ((hA x).1 ((A.valuation_le_one_iff _).1 hx)))

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.valuationSubring_galois_transport
