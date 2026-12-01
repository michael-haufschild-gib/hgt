import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalFrobeniusCharacterTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.KummerNormCoboundary
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedCharacterUnitNorms
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionUniformizerRatio
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionAbsoluteGaloisEquivalence

/-! The Kummer cup product attached to a ratio of uniformizers is a coboundary. -/

noncomputable section

open NumberField IsDedekindDomain Representation ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual GlobalTheory.Published GlobalTheory.Published.PoitouTate
open scoped ValuativeRel GlobalTheory.CompanionTheory.LocalField

namespace GlobalTheory.CompanionTheory.KapChi

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem exists_cochain_cup (l : ℕ) [Fact l.Prime] (r : ℕ) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (l ^ r)) {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) {ϖ ϖ' : 𝓞 F} (h1 : ϖ ∈ v.asIdeal) (h2 : ϖ ∉ v.asIdeal ^ 2)
    (h1' : ϖ' ∈ v.asIdeal) (h2' : ϖ' ∉ v.asIdeal ^ 2) {t : Ω}
    (ht : t ^ l ^ r * algebraMap F Ω (ϖ : F) = algebraMap F Ω (ϖ' : F))
    {κt χ : Dec (F := F) A → ZMod (l ^ r)}
    (hκ : ∀ g : Dec (F := F) A, (g : G F Ω) t = ζ ^ (κt g).val * t)
    (ha : ∀ g h, χ (g * h) = χ g + χ h)
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0)
    (hF : ∀ g : Dec (F := F) A, IsFrob A (normV v) (g : G F Ω) → χ g = 1) :
    ∃ c : Dec (F := F) A → ZMod (l ^ r), Continuous c ∧ ∀ g h : Dec (F := F) A,
      (cycMod F Ω l r (g : G F Ω) : ZMod (l ^ r)) * c h - c (g * h) + c g = κt g * χ h := by
  let N := l ^ r
  letI : NeZero N := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  let K := v.adicCompletion F
  let Kb := AlgebraicClosure K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  letI : IsGalois K Kb := IsAlgClosure.isGalois K Kb
  obtain ⟨ι, θ, hθ, _, hlift⟩ := GlobalTheory.LocDec.exists_completion_galois_equiv A v hA
  have hlift' (g : Gal(Kb/K)) (x : Ω) : g (ι x) = ι ((θ.symm g : G F Ω) x) := by
    simpa only [θ.apply_symm_apply] using hlift (θ.symm g) x
  have hq := GlobalTheory.WeilDeligne.one_lt_normV v
  have hqN : 1 < normV v ^ N := one_lt_pow₀ hq (NeZero.ne N)
  letI : NeZero (normV v ^ N - 1) := ⟨by omega⟩
  letI : NeZero ((normV v ^ N - 1 : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (normV v ^ N - 1)
  let ψ : Gal(Kb/K) →* Multiplicative (ZMod N) := (addHom χ ha).comp θ.symm.toMonoidHom
  obtain ⟨hopen, hsurj, hlc, hfix⟩ := transported_unramifiedCharacter hA hξ ι.toRingHom θ hlift χ ha hI hF
  have hξv : IsPrimitiveRoot (ι ξ) (Nat.card 𝓀[K] ^ N - 1) := by
    rw [LocalField.completion_residue_card v]
    exact hξ.map_of_injective ι.injective
  obtain ⟨u, hu⟩ := LocalField.exists_integerUnit_ratio v h1 h2 h1' h2'
  let U : Kˣ := Units.map (algebraMap 𝒪[K] K).toMonoidHom u
  obtain ⟨b, hb⟩ := KummerNorm.exists_norm_of_fixes_primitiveRoot hξv ψ hopen hsurj hfix u
  have hϖ : algebraMap F K (ϖ : F) ≠ 0 := by
    intro he
    have h0 : (ϖ : F) = 0 := (map_eq_zero _).1 he
    have h0' : ϖ = 0 := by exact_mod_cast h0
    exact h2 (h0' ▸ Ideal.zero_mem _)
  have hcomm (a : F) : ι (algebraMap F Ω a) = algebraMap K Kb (algebraMap F K a) := by
    rw [ι.commutes, ← IsScalarTower.algebraMap_apply]
  have ht' : ι t ^ N = algebraMap K Kb (U : K) := by
    have h := congrArg ι ht
    rw [map_mul, map_pow, hcomm, hcomm, ← hu, map_mul] at h
    exact mul_right_cancel₀ ((map_ne_zero _).2 hϖ) h
  let c₀ : Gal(Kb/K) → ZMod N := fun g => cycMod F Ω l r (θ.symm g : G F Ω)
  have hc₀ (g : Gal(Kb/K)) : g (ι ζ) = ι ζ ^ (c₀ g).val := by
    have hz : (θ.symm g : G F Ω) ζ = ζ ^ (c₀ g).val :=
      cyclotomicCharacter.spec l
        (MulSemiringAction.toRingAut (G F Ω) Ω (θ.symm g : G F Ω)) ζ hζ.pow_eq_one
    rw [hlift', hz, map_pow]
  have hκ' (g : Gal(Kb/K)) : g (ι t) = ι ζ ^ (κt (θ.symm g)).val * ι t := by
    rw [hlift', hκ, map_mul, map_pow]
  obtain ⟨c, hc, he⟩ := KummerNorm.kummerCup_eq_coboundary_of_surjective
    (hζ.map_of_injective ι.injective) c₀ hc₀ ψ hopen hsurj hlc U b hb
    (fun g => κt (θ.symm g)) ht' hκ'
  refine ⟨fun g => c (θ g), hc.continuous.comp hθ, fun g h => ?_⟩
  have hψ (g : Dec (F := F) A) : Multiplicative.toAdd (ψ (θ g)) = χ g := by
    change χ (θ.symm (θ g)) = χ g
    rw [θ.symm_apply_apply]
  simpa only [c₀, θ.symm_apply_apply, ← map_mul, hψ] using he (θ g) (θ h)

end GlobalTheory.CompanionTheory.KapChi

end

#print axioms GlobalTheory.CompanionTheory.KapChi.exists_cochain_cup
