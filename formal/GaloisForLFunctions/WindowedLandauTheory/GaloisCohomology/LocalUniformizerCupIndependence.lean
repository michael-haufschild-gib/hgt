import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalKummerUniformizerCoboundary

/-! The local uniformizer cup class is independent of the uniformizer, its Kummer root, and the normalized character model. -/

noncomputable section

open NumberField IsDedekindDomain Representation ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual GlobalTheory.Published GlobalTheory.Published.PoitouTate

namespace GlobalTheory.CompanionTheory.KapChi

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

/-- Any two uniformizer models for the normalized cup give the same local class. -/
theorem cup_class_eq (l : ℕ) [Fact l.Prime] (r : ℕ) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ r))
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v)
    {ϖ ϖ' : 𝓞 F} {y y' : Ω} {κ χ κ' χ' : Dec (F := F) A → ZMod (l ^ r)}
    {z z' : Z2 (muLoc F l r A)}
    (h1 : ϖ ∈ v.asIdeal) (h2 : ϖ ∉ v.asIdeal ^ 2)
    (hy : y ^ l ^ r = algebraMap F Ω (ϖ : F))
    (hκ : ∀ g : Dec (F := F) A, (g : G F Ω) y = ζ ^ (κ g).val * y)
    (ha : ∀ g h, χ (g * h) = χ g + χ h)
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0)
    (hF : ∀ g : Dec (F := F) A, IsFrob A (normV v) (g : G F Ω) → χ g = 1)
    (hz : ∀ g h, z.1 (g, h) = κ g * χ h)
    (h1' : ϖ' ∈ v.asIdeal) (h2' : ϖ' ∉ v.asIdeal ^ 2)
    (hy' : y' ^ l ^ r = algebraMap F Ω (ϖ' : F))
    (hκ' : ∀ g : Dec (F := F) A, (g : G F Ω) y' = ζ ^ (κ' g).val * y')
    (ha' : ∀ g h, χ' (g * h) = χ' g + χ' h)
    (hI' : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ' g = 0)
    (hF' : ∀ g : Dec (F := F) A, IsFrob A (normV v) (g : G F Ω) → χ' g = 1)
    (hz' : ∀ g h, z'.1 (g, h) = κ' g * χ' h) :
    (Submodule.Quotient.mk z : H2 (muLoc F l r A)) = Submodule.Quotient.mk z' := by
  have hN : 0 < l ^ r := pow_pos (Fact.out : l.Prime).pos r
  letI : NeZero (l ^ r) := ⟨hN.ne'⟩
  obtain rfl : χ = χ' := chi_unique hA hN ha hI hF ha' hI' hF'
  have hϖ0 : algebraMap F Ω (ϖ : F) ≠ 0 := by
    intro h
    have h0 : (ϖ : F) = 0 := (map_eq_zero _).1 h
    have h0' : ϖ = 0 := by exact_mod_cast h0
    exact h2 (h0' ▸ Ideal.zero_mem _)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hy
    exact hϖ0 hy.symm
  have ht : (y' / y) ^ l ^ r * algebraMap F Ω (ϖ : F) = algebraMap F Ω (ϖ' : F) := by
    rw [div_pow, hy, hy', div_mul_cancel₀ _ hϖ0]
  have hκt : ∀ g : Dec (F := F) A, (g : G F Ω) (y' / y) = ζ ^ (κ' g - κ g).val * (y' / y) := fun g => by
    have e : ζ ^ (κ' g).val = ζ ^ (κ' g - κ g).val * ζ ^ (κ g).val := by
      conv_lhs => rw [← sub_add_cancel (κ' g) (κ g), ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]
    have hζg : ζ ^ (κ g).val ≠ 0 := pow_ne_zero _ (hζ.ne_zero hN.ne')
    rw [map_div₀, hκ, hκ', e]
    field_simp
  obtain ⟨c, hc, hc2⟩ := exists_cochain_cup l r hζ hA h1 h2 h1' h2' ht hκt ha hI hF
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  refine (separated_dvr_second_cohomology_mem _ _).2 ⟨c, hc, funext fun p => ?_⟩
  obtain ⟨g, h⟩ := p
  have e := hc2 g h
  rw [sub_mul] at e
  show _ = z'.1 (g, h) - z.1 (g, h)
  rw [hz, hz', ← e]
  rfl

end GlobalTheory.CompanionTheory.KapChi

end

#print axioms GlobalTheory.CompanionTheory.KapChi.cup_class_eq
