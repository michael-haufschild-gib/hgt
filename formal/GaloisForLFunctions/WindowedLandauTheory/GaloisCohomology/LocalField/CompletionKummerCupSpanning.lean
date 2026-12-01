import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCyclotomicH2Coordinates
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.FiniteUnramifiedCharacterDescent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionUniformizerOrder
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionAbsoluteGaloisEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionResidueCardinality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalFrobeniusCharacterTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousH2GroupTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateFiniteComplex

/-! The Frobenius-normalized cup with a uniformizer generates the local roots-of-unity cohomology. -/

noncomputable section

open NumberField IsDedekindDomain Representation ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual GlobalTheory.Published GlobalTheory.Published.PoitouTate
open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel CategoryTheory

open scoped GlobalTheory.CompanionTheory.LocalField

namespace GlobalTheory.CompanionTheory.KummerCup

theorem span_class_eq_top : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (r : ℕ), 0 < r → ∀ ζ : Ω, IsPrimitiveRoot ζ (l ^ r) → ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver A v → ∀ (ϖ : 𝓞 F) (y : Ω) (κ χ : Dec (F := F) A → ZMod (l ^ r)) (z : Z2 (muLoc F l r A)), ϖ ∈ v.asIdeal → ϖ ∉ v.asIdeal ^ 2 → y ^ (l ^ r) = algebraMap F Ω (ϖ : F) → (∀ g : Dec (F := F) A, (g : G F Ω) y = ζ ^ (κ g).val * y) → (∀ g h, χ (g * h) = χ g + χ h) → (∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0) → (∀ g : Dec (F := F) A, IsFrob (F := F) A (normV v) (g : G F Ω) → χ g = 1) → (∀ g h, z.1 (g, h) = κ g * χ h) → Submodule.span (ZMod (l ^ r)) {(Submodule.Quotient.mk z : H2 (muLoc F l r A))} = ⊤ := by
  intro F Ω _ _ _ _ _ l _ r hr ζ hζ A v hA ϖ y κ χ z h1 h2 h3 h4 h5 h6 h7 h8
  have hl0 : l ^ r ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  haveI : NeZero (l ^ r) := ⟨hl0⟩
  obtain ⟨ι, θ, hθc, hθs, hθ⟩ := GlobalTheory.LocDec.exists_completion_galois_equiv A v hA
  let K := v.adicCompletion F
  letI : ValuativeRel K := GlobalTheory.CompanionTheory.LocalField.completionValuativeRel v
  letI : IsNonarchimedeanLocalField K :=
    GlobalTheory.CompanionTheory.LocalField.completionIsNonarchimedeanLocalField v
  let Ω' := AlgebraicClosure K
  let e : Gal(Ω'/K) ≃ₜ* Dec (F := F) A :=
    { θ.symm with continuous_toFun := hθs, continuous_invFun := hθc }
  have hl (g : Gal(Ω'/K)) (x : Ω) : ι (((e g : Dec (F := F) A) : G F Ω) x) = g (ι x) := by
    simpa only [show θ (e g) = g from θ.apply_symm_apply g] using (hθ (e g) x).symm
  haveI : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  haveI : IsSepClosure (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) :=
    ⟨inferInstance, inferInstance⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hϖ0 : (ϖ : F) ≠ 0 := by
    intro h
    have : ϖ = 0 := by exact_mod_cast h
    exact h2 (this ▸ Ideal.zero_mem _)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl0] at h3
    exact hϖ0 ((map_eq_zero_iff _ (algebraMap F Ω).injective).1 h3.symm)
  have hιζ : IsPrimitiveRoot (ι ζ) (l ^ r) := hζ.map_of_injective ι.injective
  have hιy : ι y ≠ 0 := (map_ne_zero_iff _ ι.injective).2 hy0
  have ha0 : algebraMap F (v.adicCompletion F) (ϖ : F) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (v.adicCompletion F)).injective).2 hϖ0
  letI := algebraicValuativeRel K Ω'
  letI := algebraicTopology K Ω'
  haveI := algebraicValuativeRel_valuativeExtension K Ω'
  haveI := algebraicTopology_isValuativeTopology K Ω'
  have hq : 1 < normV v := by
    rw [← GlobalTheory.CompanionTheory.LocalField.completion_residue_card v]
    exact one_lt_card_residueField (v.adicCompletion F)
  have hm0 : normV v ^ (l ^ r) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hl0 hq)
  letI : NeZero (normV v ^ (l ^ r) - 1) := ⟨hm0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (normV v ^ (l ^ r) - 1)
  let ψ := (KapChi.addHom χ h5).comp θ.symm.toMonoidHom
  obtain ⟨-, hψ, -, hfix⟩ := KapChi.transported_unramifiedCharacter hA hξ
    ι.toRingHom θ hθ χ h5 h6 h7
  let m : ℕ+ := ⟨l ^ r, pow_pos (Fact.out : l.Prime).pos _⟩
  have hξ' : IsPrimitiveRoot (ι ξ) (Nat.card 𝓀[K] ^ (m : ℕ) - 1) := by
    rw [GlobalTheory.CompanionTheory.LocalField.completion_residue_card v]
    exact hξ.map_of_injective ι.injective
  obtain ⟨χE, hχE, hχ⟩ := exists_unramifiedLevel_character K Ω' m hξ' ψ hψ hfix
  let c := ((cycMod F Ω l r).comp (Dec (F := F) A).subtype)
  let c' := c.comp e.toMonoidHom
  let T := ReciprocityTheory.Neutral.Bridge.equivH2OfIso e (charRep c) (charRep c') (fun _ _ => rfl)
  let z' := ReciprocityTheory.Gal.compatiblePairCocycles2 (charRep c) (charRep c')
    e.toMonoidHom e.continuous LinearMap.id continuous_id (fun _ _ => rfl) z
  let a : Kˣ := Units.mk0 _ ha0
  let y' : Ω'ˣ := Units.mk0 (ι y) hιy
  let ζ' : Ω'ˣ := Units.mk0 (ι ζ) (hιζ.ne_zero hl0)
  have hc (g : Gal(Ω'/K)) : g (ζ' : Ω') = (ζ' : Ω') ^ ((c' g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)).val := by
    change g (ι ζ) = (ι ζ) ^ _
    rw [← hl, cyc_apply F Ω l r ζ hζ.pow_eq_one, map_pow]
    rfl
  have hy : (y' : Ω') ^ (l ^ r) = algebraMap K Ω' (a : K) := by
    change (ι y) ^ (l ^ r) = _
    rw [← map_pow, h3, ι.commutes]
    exact IsScalarTower.algebraMap_apply F K Ω' _
  have hκ (g : Gal(Ω'/K)) : g (y' : Ω') = (ζ' : Ω') ^ (κ (e g)).val * (y' : Ω') := by
    change g (ι y) = (ι ζ) ^ _ * ι y
    rw [← hl]
    exact (congrArg ι (h4 (e g))).trans (by rw [map_mul, map_pow])
  have hz (g h : Gal(Ω'/K)) : z'.1 (g, h) = κ (e g) *
      χE (Additive.ofMul (AlgEquiv.restrictNormalHom (unramifiedLevel K Ω' m) h)) := by
    change z.1 (e g, e h) = _
    rw [h8, hχ]
    rfl
  have hs := localCyclotomicH2_uniformizer_spans K Ω' (l ^ r)
    (Nat.cast_ne_zero.2 hl0) c' ζ' (IsPrimitiveRoot.coe_units_iff.1 hιζ) hc
    m χE hχE a (Completion.ord_algebraMap_eq_one v ϖ h1 h2)
    y' hy (fun g => κ (e g)) hκ z' hz
  rw [Submodule.eq_top_iff']
  intro x
  have hx : T x ∈ Submodule.span (ZMod (l ^ r)) {(Submodule.Quotient.mk z' : H2 (charRep c'))} := by
    rw [hs]
    trivial
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx
  have e' : x = b • (Submodule.Quotient.mk z : H2 (muLoc F l r A)) := by
    apply T.injective
    rw [← hb, map_smul]
    rfl
  rw [e']
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end GlobalTheory.CompanionTheory.KummerCup

end

#print axioms GlobalTheory.CompanionTheory.KummerCup.span_class_eq_top
