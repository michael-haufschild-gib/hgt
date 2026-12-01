import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCyclotomicH2Coordinates
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionAbsoluteGaloisEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionResidueCardinality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousH2GroupTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateFiniteComplex

/-! Completion transport identifies the local cyclotomic cohomology group with its cyclic Kummer coordinates. -/

open scoped GlobalTheory.CompanionTheory.LocalField

namespace GlobalTheory.CompanionTheory.KummerCup

open NumberField IsDedekindDomain Representation ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual GlobalTheory.Published.PoitouTate
open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem nonempty_completion_mu_H2_equiv (l : ℕ) [Fact l.Prime] (r : ℕ)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ r)) {A : ValuationSubring Ω}
    {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v) :
    Nonempty (H2 (muLoc F l r A) ≃ₗ[ZMod (l ^ r)] ZMod (l ^ r)) := by
  let K := v.adicCompletion F
  letI : ValuativeRel K := GlobalTheory.CompanionTheory.LocalField.completionValuativeRel v
  letI : IsNonarchimedeanLocalField K :=
    GlobalTheory.CompanionTheory.LocalField.completionIsNonarchimedeanLocalField v
  let Ω' := AlgebraicClosure K
  haveI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : IsSepClosure K Ω' := ⟨inferInstance, inferInstance⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  letI := algebraicValuativeRel K Ω'
  letI := algebraicTopology K Ω'
  haveI := algebraicValuativeRel_valuativeExtension K Ω'
  haveI := algebraicTopology_isValuativeTopology K Ω'
  obtain ⟨ι, θ, hθc, hθs, hθ⟩ := GlobalTheory.LocDec.exists_completion_galois_equiv A v hA
  let e : Gal(Ω'/K) ≃ₜ* Dec (F := F) A :=
    { θ.symm with continuous_toFun := hθs, continuous_invFun := hθc }
  have hz := hζ.map_of_injective ι.injective
  let ζ' : Ω'ˣ := Units.mk0 (ι ζ) (hz.ne_zero (NeZero.ne _))
  let c := ((cycMod F Ω l r).comp (Dec (F := F) A).subtype)
  let c' := c.comp e.toMonoidHom
  have hc (g : Gal(Ω'/K)) :
      g (ζ' : Ω') = (ζ' : Ω') ^ ((c' g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)).val := by
    change g (ι ζ) = (ι ζ) ^ _
    have hg : g (ι ζ) = ι (((e g : Dec (F := F) A) : G F Ω) ζ) := by
      simpa only [show θ (e g) = g from θ.apply_symm_apply g] using hθ (e g) ζ
    rw [hg, cyc_apply F Ω l r ζ hζ.pow_eq_one, map_pow]
    rfl
  obtain ⟨T, -⟩ := exists_localCyclotomicH2Coordinates K Ω' (l ^ r)
    (Nat.cast_ne_zero.2 (NeZero.ne _)) c' ζ' (IsPrimitiveRoot.coe_units_iff.1 hz) hc
  exact ⟨(ReciprocityTheory.Neutral.Bridge.equivH2OfIso e (charRep c) (charRep c') (fun _ _ => rfl)).trans T⟩

end GlobalTheory.CompanionTheory.KummerCup

#print axioms GlobalTheory.CompanionTheory.KummerCup.nonempty_completion_mu_H2_equiv
