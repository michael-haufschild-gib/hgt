import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicCoinvariantIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.MinusSelmerClassCardinality
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CMKummerConjugation
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.OrdinaryArtinFrobenius
import GaloisForLFunctions.RHTower.Artin.IdealsArePrincipalUpToADescentSetOfPrimes

/-! An unramified character fixed by complex conjugation has an odd
minus Kummer radical. The fibres of the radical's ideal class are
bounded by the image of the roots of unity. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal GlobalTheory.Reciprocity
open GaloisForLFunctions GlobalTheory.Kummer
open UpperTheory.V.Kum ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.FW

theorem cmReflection_index_of_inclusion {F Ω : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] [IsAbelianGalois F K]
    [NumberField K] [IsCMField K] [IsAlgClosure K Ω]
    (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ l)
    (τ : Gal(K/F)) (hτ : τ.toRingEquiv = (IsCMField.complexConj K).toRingEquiv)
    (hgen : ∀ σ : Gal(K/F), σ ∈ Subgroup.zpowers τ) :
    (powR (Cl K) l ⊔ difR (clMap (IsCMField.complexConj K).toRingEquiv)).index ≤
      l * Nat.card (minK (clMap (IsCMField.complexConj K).toRingEquiv) ⊓ torK (Cl K) l :
        Subgroup (Cl K)) := by
  letI : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  letI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hodd : Odd l := (Fact.out : l.Prime).odd_of_ne_two hl
  letI : HasEnoughRootsOfUnity K l := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K l⟩
  let D := powR (Cl K) l ⊔ difR (clMap τ.toRingEquiv)
  let q := QuotientGroup.mk' D
  let X := (Cl K ⧸ D →* Multiplicative (ZMod l))
  obtain ⟨a, ha, hm⟩ := exists_open_quotient_global_idelic_artin K Ω
  obtain ⟨c, hcopen, hc⟩ := exists_ordinaryClassArtinFactor K Ω a ha hm
  obtain ⟨hb, hbo, hbi⟩ := ordinaryClassArtinFactor_properties K Ω a ha hm c hcopen hc
  let b := c.comp (toMaxAb K Ω)
  let φ (χ : X) (g : Gal(Ω/K)) := Multiplicative.toAdd (χ (q (b g)))
  have hadd (χ : X) (g s : Gal(Ω/K)) : φ χ (g * s) = φ χ g + φ χ s := by
    simp only [φ, b.map_mul, q.map_mul, χ.map_mul, toAdd_mul]
  have hzero (χ : X) {g : Gal(Ω/K)} (hg : b g = 1) : φ χ g = 0 := by
    change Multiplicative.toAdd (χ (q (b g))) = 0
    rw [hg, map_one, map_one]
    rfl
  have hlc (χ : X) : IsLocallyConstant (φ χ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (b.ker : Set Gal(Ω/K))) :=
      hbo.preimage (continuous_const.mul continuous_id)
    have hg : g ∈ (fun x => g⁻¹ * x) ⁻¹' (b.ker : Set Gal(Ω/K)) := by
      change g⁻¹ * g ∈ b.ker
      rw [inv_mul_cancel]
      exact b.ker.one_mem
    filter_upwards [ho.mem_nhds hg] with y hy
    have he := hadd χ g (g⁻¹ * y)
    rw [mul_inv_cancel_left, hzero χ (show b (g⁻¹ * y) = 1 from hy), add_zero] at he
    exact he
  obtain ⟨t, ht⟩ := (AlgEquiv.restrictNormalHom_surjective Ω :
    Function.Surjective (AlgEquiv.restrictNormalHom K : Gal(Ω/F) →* Gal(K/F))) τ
  have hconj (χ : X) (g : Gal(Ω/K)) : φ χ (relativeAutConj F K Ω t.symm g) = φ χ g := by
    have h := ordinaryClassArtin_conjugate F Ω K a ha hm c hcopen hc t.symm g
    change b (relativeAutConj F K Ω t.symm g) =
      clMap (AlgEquiv.restrictNormalHom K t.symm).toRingEquiv (b g) at h
    change Multiplicative.toAdd (χ (q (b (relativeAutConj F K Ω t.symm g)))) =
      Multiplicative.toAdd (χ (q (b g)))
    rw [h]
    exact congrArg (fun u => Multiplicative.toAdd (χ u))
      (cyclic_class_quotient_fixed l τ hgen (AlgEquiv.restrictNormalHom K t.symm) (b g))
  let z := algebraMap K Ω ζ
  have hz : IsPrimitiveRoot z l := hζ.map_of_injective (algebraMap K Ω).injective
  have hη (g : Gal(Ω/K)) : g z = z ^ ((1 : ZMod l).val) := by
    change g (algebraMap K Ω ζ) = z ^ ((1 : ZMod l).val)
    rw [g.commutes, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_one]
  have hr (χ : X) : ∃ (β : Ω) (u : idealPowerSelmer K l),
      β ^ l = algebraMap K Ω (u.val : K) ∧
        (∀ g : Gal(Ω/K), g β = z ^ (φ χ g).val * β) ∧
        u.val * cmConjUnit K u.val ∈ (powMonoidHom l : Kˣ →* Kˣ).range := by
    obtain ⟨β, y, hβ, hg⟩ := radExists K Ω l z (fun _ => 1) (φ χ) hz hη (hlc χ)
      (fun g s => by rw [one_mul, hadd])
    have hy : y ∈ idealPowerSelmer K l := by
      show ∃ I : IdealUnits K, I ^ l = toPrincipalIdeal (𝓞 K) K y
      apply (exists_idealPow_eq_iff K _).mpr
      intro v
      rw [count_toPrincipalIdeal]
      obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
      exact dvd_ordAt_of_fixed_inertia l A v hA hβ (fun g hI => by
        rw [hg, hzero χ (hbi A v hA g hI), ZMod.val_zero, pow_zero, one_mul])
    refine ⟨β, ⟨y, hy⟩, hβ, hg, ?_⟩
    exact cm_radical_mul_conj_mem_powers K Ω hζ t
      ((congrArg AlgEquiv.toRingEquiv ht).trans hτ) (φ χ) (hconj χ) β y hβ hg
  choose β y hβ hg hy using hr
  have hinj : Function.Injective (fun χ : X => ((y χ).val : PowerClasses K l)) := by
    intro χ χ' h
    obtain ⟨u, hu⟩ := exists_scalar_mul_of_same_class h (hβ χ) (hβ χ')
    have hne := radical_root_ne_zero (hβ χ)
    apply MonoidHom.ext
    intro v
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective D v
    obtain ⟨g, rfl⟩ := hb w
    apply Multiplicative.toAdd.injective
    change φ χ g = φ χ' g
    apply ZMod.val_injective l
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    apply mul_right_cancel₀ hne
    rw [← hg χ g]
    conv_lhs => rw [hu]
    rw [map_mul, g.commutes, hg χ' g, hu]
    exact mul_left_comm _ _ _
  rw [← hτ]
  rw [← card_prime_dual_of_power_quotient l (D := D) le_sup_left]
  simpa only [hτ] using card_of_minus_selmer_radicals K hodd y hinj hy

private theorem conj_transport {K L : Type} [Field K] [NumberField K] [IsCMField K]
    [Field L] [NumberField L] [IsCMField L] (e : K ≃+* L) :
    (IsCMField.complexConj K).toRingEquiv.trans e =
      e.trans (IsCMField.complexConj L).toRingEquiv := by
  let φ : L →+* ℂ := Classical.choice inferInstance
  ext x
  apply φ.injective
  change (φ.comp e.toRingHom) (IsCMField.complexConj K x) =
    φ (IsCMField.complexConj L (e x))
  rw [IsCMField.complexEmbedding_complexConj, IsCMField.complexEmbedding_complexConj]
  rfl

private theorem card_minus_torsion_transport {C D : Type} [CommGroup C] [CommGroup D]
    (e : C ≃* D) (l : ℕ) (a : C →* C) (b : D →* D) (h : ∀ x, e (a x) = b (e x)) :
    Nat.card (minK a ⊓ torK C l : Subgroup C) = Nat.card (minK b ⊓ torK D l : Subgroup D) := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change (a x * x = 1 ∧ x ^ l = 1) ↔ (b (e x) * e x = 1 ∧ (e x) ^ l = 1)
  rw [← h, ← map_mul, ← map_pow, ← map_one e, e.injective.eq_iff, e.injective.eq_iff]

theorem reflOdd (K : Type) [Field K] [NumberField K] [IsCMField K] (l : ℕ) [Fact l.Prime]
    (ζ : K) (hl : l ≠ 2) (hζ : IsPrimitiveRoot ζ l) :
    (powR (Cl K) l ⊔ difR (clMap (IsCMField.complexConj K).toRingEquiv)).index ≤
      l * Nat.card (minK (clMap (IsCMField.complexConj K).toRingEquiv) ⊓ torK (Cl K) l :
        Subgroup (Cl K)) := by
  let F := maximalRealSubfield K
  let Ω := AlgebraicClosure F
  let j : K →ₐ[F] Ω := IsAlgClosed.lift
  let E := j.fieldRange
  let e : K ≃ₐ[F] E := j.equivFieldRange
  letI : FiniteDimensional F E := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : NumberField E := NumberField.of_module_finite F E
  letI : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := F) E
  letI : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  letI : Algebra K E := e.toAlgHom.toRingHom.toAlgebra
  letI : IsTotallyComplex E := isTotallyComplex_of_algebra K E
  have hdim := Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl F) e.toRingEquiv
    (RingHom.ext fun x => (e.commutes x).symm)
  letI : Algebra.IsQuadraticExtension F E :=
    ⟨hdim.symm.trans (Algebra.IsQuadraticExtension.finrank_eq_two F K)⟩
  letI : IsCMField E := IsCMField.ofCMExtension F E
  letI : IsGalois F E := IsGalois.of_algEquiv e
  let τ : Gal(E/F) := e.autCongr (IsCMField.complexConj K)
  have hτ : τ.toRingEquiv = (IsCMField.complexConj E).toRingEquiv := by
    apply RingEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    have h := congrArg (fun f : K ≃+* E => f y) (conj_transport e.toRingEquiv)
    change e (IsCMField.complexConj K (e.symm (e y))) = IsCMField.complexConj E (e y)
    rw [AlgEquiv.symm_apply_apply]
    exact h
  have hgen (σ : Gal(E/F)) : σ ∈ Subgroup.zpowers τ := by
    have h : (e.autCongr).symm σ ∈ Subgroup.zpowers (IsCMField.complexConj K) := by
      rw [IsCMField.zpowers_complexConj_eq_top]
      exact Subgroup.mem_top _
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp h
    exact Subgroup.mem_zpowers_iff.mpr ⟨a, by
      rw [show τ = e.autCongr (IsCMField.complexConj K) from rfl, ← map_zpow, ha,
        MulEquiv.apply_symm_apply]⟩
  letI : IsCyclic Gal(E/F) := ⟨⟨τ, hgen⟩⟩
  letI : IsAbelianGalois F E := { toIsGalois := inferInstance, toIsMulCommutative := inferInstance }
  let μ := ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  let b := clMap (IsCMField.complexConj K).toRingEquiv
  let b' := clMap (IsCMField.complexConj E).toRingEquiv
  have hcomm (x : Cl K) : μ (b x) = b' (μ x) := by
    change clMap e.toRingEquiv (clMap (IsCMField.complexConj K).toRingEquiv x) =
      clMap (IsCMField.complexConj E).toRingEquiv (clMap e.toRingEquiv x)
    rw [← UpperTheory.V.Stick.clMap_trans, ← UpperTheory.V.Stick.clMap_trans, conj_transport]
  have hr := cmReflection_index_of_inclusion E l hl (hζ.map_of_injective e.injective) τ hτ hgen
  rw [coinvariant_index_transport μ l b b' hcomm, card_minus_torsion_transport μ l b b' hcomm]
  exact hr

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.cmReflection_index_of_inclusion

#print axioms UpperTheory.V.FW.reflOdd
