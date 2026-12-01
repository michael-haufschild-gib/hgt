import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.FrobeniusFieldTransport

/-! The local conditions in Poitou–Tate duality are preserved by transport of number fields and their algebraic closures. -/

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace PositivityTheory.PTN

def LocHyp : Prop :=
  ∀ (F Ω F' Ω' : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    [Field F'] [NumberField F'] [Field Ω'] [Algebra F' Ω'] [IsAlgClosure F' Ω']
    (e : F ≃+* F') (E : Ω ≃+* Ω'),
    (∀ x : F, E (algebraMap F Ω x) = algebraMap F' Ω' (e x)) →
    ∀ (Φ : G F Ω ≃ₜ* G F' Ω'), (∀ (σ : G F Ω) (x : Ω), Φ σ (E x) = E (σ x)) →
    ∀ (A : ValuationSubring Ω) (A' : ValuationSubring Ω'), (∀ x, E x ∈ A' ↔ x ∈ A) →
    ∀ σ : G F Ω, (σ ∈ Dec (F := F) A ↔ Φ σ ∈ Dec (F := F') A') ∧
      (σ ∈ Ine (F := F) A ↔ Φ σ ∈ Ine (F := F') A') ∧
      ∀ q : ℕ, IsFrob (F := F) A q σ ↔ IsFrob (F := F') A' q (Φ σ)

theorem locHyp_holds : LocHyp := by
  intro F Ω F' Ω' _ _ _ _ _ _ _ _ _ _ _ E _ Φ hΦ A A' hA σ
  let φ : G F' Ω' →* G F Ω := Φ.symm.toMulEquiv.toMonoidHom
  have hφ : ∀ (g : G F' Ω') (x : Ω), E (φ g x) = g (E x) := by
    intro g x
    change E (Φ.symm g x) = g (E x)
    rw [← hΦ, Φ.apply_symm_apply]
  have hσ : φ (Φ σ) = σ := Φ.symm_apply_apply σ
  obtain ⟨hd, hi⟩ := valuationSubring_galois_transport E φ hφ A A' fun x => (hA x).symm
  refine ⟨?_, ?_, fun q => ?_⟩
  · simpa only [hσ] using hd (Φ σ)
  · simpa only [hσ] using hi (Φ σ)
  · simpa only [hσ] using
      isFrob_iff_of_galois_transport E φ hφ A A' (fun x => (hA x).symm) (Φ σ) q

end PositivityTheory.PTN

#print axioms PositivityTheory.PTN.locHyp_holds
