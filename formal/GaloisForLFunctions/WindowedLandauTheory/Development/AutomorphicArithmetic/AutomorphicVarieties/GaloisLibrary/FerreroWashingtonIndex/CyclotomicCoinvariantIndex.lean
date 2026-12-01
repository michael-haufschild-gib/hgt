import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.UnramifiedCyclicCharacterBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicInertiaAwayFromConductor
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.FiniteUnramifiedCharacters
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.OrdinaryArtinFrobenius

/-! Cyclotomic class-group coinvariants of prime exponent are bounded
uniformly by the characters of the base field unramified away from that prime. -/

noncomputable section

open NumberField IsDedekindDomain GlobalTheory.Reciprocity
open UpperTheory.V.Kum UpperTheory.V.Stick
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open scoped Topology

namespace UpperTheory.V.FW

theorem cyclic_class_quotient_fixed {F K : Type} [Field F] [Field K] [NumberField K]
    [Algebra F K] (l : ℕ) (τ : Gal(K/F))
    (hτ : ∀ σ : Gal(K/F), σ ∈ Subgroup.zpowers τ)
    (σ : Gal(K/F)) (c : Cl K) :
    let D := powR (Cl K) l ⊔ difR (clMap τ.toRingEquiv)
    QuotientGroup.mk' D (clMap σ.toRingEquiv c) = QuotientGroup.mk' D c := by
  let D := powR (Cl K) l ⊔ difR (clMap τ.toRingEquiv)
  let q := QuotientGroup.mk' D
  have hfix (x : Cl K) : q (clMap τ.toRingEquiv x) = q x := by
    apply QuotientGroup.eq.mpr
    have h : x / clMap τ.toRingEquiv x ∈ D :=
      le_sup_right (a := powR (Cl K) l) ⟨x, rfl⟩
    rwa [div_eq_mul_inv, mul_comm] at h
  have hmul (a b : Gal(K/F)) (x : Cl K) :
      clMap (a * b).toRingEquiv x = clMap a.toRingEquiv (clMap b.toRingEquiv x) :=
    clMap_trans b.toRingEquiv a.toRingEquiv x
  have hone (x : Cl K) : clMap (1 : Gal(K/F)).toRingEquiv x = x := by
    change clMap (RingEquiv.refl K) x = x
    exact clMap_refl K x
  have hinv (x : Cl K) : q (clMap τ⁻¹.toRingEquiv x) = q x := by
    rw [← hfix (clMap τ⁻¹.toRingEquiv x), ← hmul, mul_inv_cancel, hone]
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hτ σ)
  change q (clMap (τ ^ j).toRingEquiv c) = q c
  induction j using Int.induction_on generalizing c with
  | zero => rw [zpow_zero, hone]
  | succ j ih => rw [zpow_add_one, hmul, ih, hfix]
  | pred j ih => rw [zpow_sub_one, hmul, ih, hinv]

theorem card_prime_dual_of_power_quotient {C : Type} [CommGroup C] [Finite C]
    (l : ℕ) [Fact l.Prime] {D : Subgroup C} (hD : powR C l ≤ D) :
    Nat.card (C ⧸ D →* Multiplicative (ZMod l)) = D.index := by
  have he : powR (C ⧸ D) l = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    rw [Subgroup.mem_bot]
    change (QuotientGroup.mk c : C ⧸ D) ^ l = 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hD ⟨c, rfl⟩
  rw [card_prime_dual_eq_powerIndex, he, Subgroup.index_bot]
  rfl

theorem cyclotomic_coinvariant_index_le {F Ω : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    {ζ : F} (hζ : IsPrimitiveRoot ζ l)
    (n : ℕ) (K : IntermediateField F Ω) [FiniteDimensional F K]
    [NumberField K] [IsAlgClosure K Ω] [IsCyclotomicExtension {l ^ n} F K]
    (τ : Gal(K/F)) (hτ : ∀ σ : Gal(K/F), σ ∈ Subgroup.zpowers τ) :
    (powR (Cl K) l ⊔ difR (clMap τ.toRingEquiv)).index ≤
      {φ : Gal(Ω/F) → ZMod l | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
        ∀ (v : HeightOneSpectrum (𝓞 F)), (l : 𝓞 F) ∉ v.asIdeal →
        ∀ (A : ValuationSubring Ω), IsPlaceOver A v → ∀ g ∈ Ine (F := F) A, φ g = 0}.ncard := by
  letI : IsAbelianGalois F K := IsCyclotomicExtension.isAbelianGalois {l ^ n} F K
  letI : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  letI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ (NeZero.ne l)⟩
  let D := powR (Cl K) l ⊔ difR (clMap τ.toRingEquiv)
  let q := QuotientGroup.mk' D
  let U := K.fixingSubgroup
  letI : U.Normal := inferInstanceAs K.fixingSubgroup.Normal
  haveI : IsCyclic Gal(K/F) := ⟨⟨τ, hτ⟩⟩
  let r : Gal(Ω/F) →* Gal(K/F) := AlgEquiv.restrictNormalHom K
  let e : Gal(Ω/F) ⧸ U ≃* Gal(K/F) :=
    (QuotientGroup.quotientMulEquivOfEq K.restrictNormalHom_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective r (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) (E := Ω)))
  have he : IsCyclic (Gal(Ω/F) ⧸ U) := isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨a, ha, hm⟩ := exists_open_quotient_global_idelic_artin K Ω
  obtain ⟨c, hcopen, hc⟩ := exists_ordinaryClassArtinFactor K Ω a ha hm
  let b := c.comp (toMaxAb K Ω)
  obtain ⟨hb, hbo, hbi⟩ := ordinaryClassArtinFactor_properties K Ω a ha hm c hcopen hc
  let f : U →* Cl K ⧸ D := q.comp (b.comp K.fixingSubgroupEquiv.toMonoidHom)
  have hfs : Function.Surjective f :=
    (QuotientGroup.mk'_surjective D).comp (hb.comp K.fixingSubgroupEquiv.surjective)
  obtain ⟨L, hL, hLb⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp (hbo.mem_nhds b.ker.one_mem)
  letI : FiniteDimensional K L := hL
  let L' := L.restrictScalars F
  letI : FiniteDimensional F L' := FiniteDimensional.trans F K L
  have hfo : IsOpen (f.ker : Set U) := by
    apply Subgroup.isOpen_mono (H₁ := L'.fixingSubgroup.comap U.subtype) ?_
      (L'.fixingSubgroup_isOpen.preimage continuous_subtype_val)
    intro u hu
    have hu' : K.fixingSubgroupEquiv u ∈ L.fixingSubgroup :=
      (L.mem_fixingSubgroup_iff _).mpr fun x hx =>
        (L'.mem_fixingSubgroup_iff _).mp hu x hx
    change q (b (K.fixingSubgroupEquiv u)) = 1
    rw [show b (K.fixingSubgroupEquiv u) = 1 from hLb hu', map_one]
  have hfc (g : Gal(Ω/F)) (u : U) :
      f ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ = f u := by
    have hh : K.fixingSubgroupEquiv ⟨g * u.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ u.2 g⟩ =
        relativeAutConj F K Ω g (K.fixingSubgroupEquiv u) := AlgEquiv.ext fun _ => rfl
    change q (b (K.fixingSubgroupEquiv ⟨g * u.val * g⁻¹, _⟩)) = q (b (K.fixingSubgroupEquiv u))
    rw [hh]
    have ht := ordinaryClassArtin_conjugate F Ω K a ha hm c hcopen hc g (K.fixingSubgroupEquiv u)
    change b (relativeAutConj F K Ω g (K.fixingSubgroupEquiv u)) =
      clMap (r g).toRingEquiv (b (K.fixingSubgroupEquiv u)) at ht
    rw [ht]
    exact cyclic_class_quotient_fixed l τ hτ (r g) _
  let I := {g : Gal(Ω/F) | ∃ (v : HeightOneSpectrum (𝓞 F)), (l : 𝓞 F) ∉ v.asIdeal ∧
    ∃ A : ValuationSubring Ω, IsPlaceOver A v ∧ g ∈ Ine (F := F) A}
  have hI (g : Gal(Ω/F)) (hg : g ∈ I) : ∃ u : U, u.val = g ∧ f u = 1 := by
    obtain ⟨v, hv, A, hA, hi⟩ := hg
    let j := K.val
    have hn := not_valuation_lt_one_of_isPlaceOver hv hA n
    have hu : g ∈ U := (K.mem_fixingSubgroup_iff g).mpr fun x hx =>
      inertia_fixes_cyclotomic j A hn hi ⟨x, hx⟩
    let u : U := ⟨g, hu⟩
    let w := finitePlaceAtAbsoluteValuation (L := K) A hA
    have hw : IsPlaceOver A w := finitePlaceAtAbsoluteValuation_isPlaceOver (L := K) A hA
    have hi' : K.fixingSubgroupEquiv u ∈ Ine (F := K) A := hi
    refine ⟨u, rfl, ?_⟩
    change q (b (K.fixingSubgroupEquiv u)) = 1
    rw [hbi A w hw _ hi', map_one]
  have hset : {φ : Gal(Ω/F) → ZMod l | IsLocallyConstant φ ∧
      (∀ a b, φ (a * b) = φ a + φ b) ∧ ∀ g ∈ I, φ g = 0} =
      {φ : Gal(Ω/F) → ZMod l | IsLocallyConstant φ ∧
        (∀ a b, φ (a * b) = φ a + φ b) ∧ ∀ (v : HeightOneSpectrum (𝓞 F)),
        (l : 𝓞 F) ∉ v.asIdeal → ∀ (A : ValuationSubring Ω), IsPlaceOver A v →
          ∀ g ∈ Ine (F := F) A, φ g = 0} := by
    ext φ
    exact ⟨fun ⟨hl, hm, hi⟩ => ⟨hl, hm, fun v hv A hA g hg => hi g ⟨v, hv, A, hA, hg⟩⟩,
      fun ⟨hl, hm, hi⟩ => ⟨hl, hm, fun g ⟨v, hv, A, hA, hg⟩ => hi v hv A hA g hg⟩⟩
  have hfin := finite_characters_unramified_outside F Ω l l hζ
  have hbound := card_characters_of_open_cyclic_quotient l U K.fixingSubgroup_isOpen
    he f hfs hfo hfc I hI (hset.symm ▸ hfin)
  rw [hset, card_prime_dual_of_power_quotient l (D := D) le_sup_left] at hbound
  exact hbound

theorem coinvariant_index_transport {C D : Type} [CommGroup C] [CommGroup D]
    (e : C ≃* D) (l : ℕ) (a : C →* C) (b : D →* D) (h : ∀ x, e (a x) = b (e x)) :
    (powR C l ⊔ difR a).index = (powR D l ⊔ difR b).index := by
  have hp : (powR C l).map e.toMonoidHom = powR D l := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (map_pow e x l).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x ^ l, ⟨x, rfl⟩, map_pow e x l⟩
  have hd : (difR a).map e.toMonoidHom = difR b := by
    have he (x : C) : e (x / a x) = e x / b (e x) := by rw [map_div, h]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (he x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x / a x, ⟨x, rfl⟩, he x⟩
  rw [← Subgroup.index_map_equiv (powR C l ⊔ difR a) e, Subgroup.map_sup]
  change ((powR C l).map e.toMonoidHom ⊔ (difR a).map e.toMonoidHom).index = _
  rw [hp, hd]

theorem amb (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (ζ : F)
    (hζ : IsPrimitiveRoot ζ l) :
    ∃ B : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] [Algebra F K]
      [IsCyclotomicExtension {l ^ n} F K] (τ : Gal(K/F)), IsTotallyComplex K →
      (∀ σ : Gal(K/F), σ ∈ Subgroup.zpowers τ) →
      (powR (Cl K) l ⊔ difR (clMap τ.toRingEquiv)).index ≤ B := by
  let Ω := AlgebraicClosure F
  refine ⟨{φ : Gal(Ω/F) → ZMod l | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)), (l : 𝓞 F) ∉ v.asIdeal →
      ∀ (A : ValuationSubring Ω), IsPlaceOver A v → ∀ g ∈ Ine (F := F) A, φ g = 0}.ncard, ?_⟩
  intro n K _ _ _ _ τ _ hτ
  letI : FiniteDimensional F K := IsCyclotomicExtension.finiteDimensional {l ^ n} F K
  let j : K →ₐ[F] Ω := IsAlgClosed.lift
  let E := j.fieldRange
  let e : K ≃ₐ[F] E := j.equivFieldRange
  letI : FiniteDimensional F E := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : NumberField E := NumberField.of_module_finite F E
  letI : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := F) E
  letI : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  letI : IsCyclotomicExtension {l ^ n} F E :=
    IsCyclotomicExtension.equiv {l ^ n} F K e
  let η := e.autCongr
  have hgen (σ : Gal(E/F)) : σ ∈ Subgroup.zpowers (η τ) := by
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hτ (η.symm σ))
    exact Subgroup.mem_zpowers_iff.mpr ⟨a, by rw [← map_zpow, ha, MulEquiv.apply_symm_apply]⟩
  let μ := ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  have hcomm (x : Cl K) : μ (clMap τ.toRingEquiv x) = clMap (η τ).toRingEquiv (μ x) := by
    change clMap e.toRingEquiv (clMap τ.toRingEquiv x) =
      clMap (η τ).toRingEquiv (clMap e.toRingEquiv x)
    rw [← clMap_trans, ← clMap_trans]
    apply congrArg (fun f : K ≃+* E => clMap f x)
    apply RingEquiv.ext
    intro y
    change e (τ y) = e (τ (e.symm (e y)))
    rw [AlgEquiv.symm_apply_apply]
  rw [coinvariant_index_transport μ l _ _ hcomm]
  exact cyclotomic_coinvariant_index_le l hζ n E (η τ) hgen

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.cyclotomic_coinvariant_index_le

#print axioms UpperTheory.V.FW.amb
