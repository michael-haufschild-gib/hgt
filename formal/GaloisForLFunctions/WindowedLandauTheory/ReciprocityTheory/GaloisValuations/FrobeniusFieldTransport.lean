import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ValuationSubringGaloisTransport

/-! An isomorphism of valued algebraic closures carries arithmetic Frobenius elements to arithmetic Frobenius elements. -/

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace ReciprocityTheory.Gal

variable {F F' Ω Ω' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']
    [Field Ω] [Field Ω'] [Algebra F Ω] [Algebra F' Ω']

theorem isFrob_iff_of_galois_transport
    (σ : Ω ≃+* Ω') (φ : G F' Ω' →* G F Ω) (hφ : ∀ g x, σ (φ g x) = g (σ x))
    (A : ValuationSubring Ω) (A' : ValuationSubring Ω') (hA : ∀ x, x ∈ A ↔ σ x ∈ A')
    (g : G F' Ω') (q : ℕ) : IsFrob A q (φ g) ↔ IsFrob A' q g := by
  have hdec := (valuationSubring_galois_transport σ φ hφ A A' hA).1 g
  constructor
  · intro hg
    refine ⟨hdec.mp hg.1, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := σ.surjective y
    have hx := (A.valuation_le_one_iff x).2 ((hA x).mpr ((A'.valuation_le_one_iff _).1 hy))
    rw [← hφ, ← map_pow, ← map_sub, ← valuation_comap_lt_one hA]
    exact hg.2 x hx
  · intro hg
    refine ⟨hdec.mpr hg.1, fun x hx => ?_⟩
    have hy := (A'.valuation_le_one_iff _).2 ((hA x).mp ((A.valuation_le_one_iff x).1 hx))
    rw [valuation_comap_lt_one hA, map_sub, hφ, map_pow]
    exact hg.2 _ hy

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.isFrob_iff_of_galois_transport
