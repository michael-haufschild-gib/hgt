import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CanonicalBrauerInvariantScaling
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalFrobeniusTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCharacterUnitSymbol
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerCharacterUnitCup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicGaloisQZCharacter
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FaithfulRationalCharacterImage

/-! A closure isomorphism preserves the local Brauer invariant.
Unramified carries generate the Brauer group, and the induced
isomorphism on each unramified level preserves arithmetic Frobenius. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel

variable (F Ω Ω' : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
  [Field Ω'] [Algebra F Ω'] [IsSepClosure F Ω'] [ValuativeRel Ω'] [TopologicalSpace Ω']
  [IsValuativeTopology Ω'] [ValuativeExtension F Ω']

private def unramifiedLevelClosureEquiv (a : Ω ≃ₐ[F] Ω') (n : ℕ+) :
    unramifiedLevel F Ω n ≃ₐ[F] unramifiedLevel F Ω' n := by
  let U := unramifiedLevel F Ω n
  let V := unramifiedLevel F Ω' n
  have hle : U.map a.toAlgHom ≤ V := by
    change (unramifiedLevel F Ω n).map a.toAlgHom ≤ V
    rw [unramifiedLevel_eq, adjoin_map F, Set.image_singleton, adjoin_simple_le_iff]
    let m := Nat.card 𝓀[F] ^ (n : ℕ) - 1
    haveI : NeZero m := ⟨by
      have h := Nat.one_lt_pow n.ne_zero (one_lt_card_residueField F)
      omega⟩
    have h : a (unramifiedRoot F Ω n) ^ m = 1 := by
      rw [← map_pow, (isPrimitiveRoot_unramifiedRoot F Ω n).pow_eq_one, map_one]
    obtain ⟨i, _, hi⟩ := (isPrimitiveRoot_unramifiedRoot F Ω' n).eq_pow_of_pow_eq_one h
    change a (unramifiedRoot F Ω n) ∈ V
    rw [← hi]
    apply pow_mem
    change unramifiedRoot F Ω' n ∈ unramifiedLevel F Ω' n
    rw [unramifiedLevel_eq]
    exact mem_adjoin_simple_self F _
  let q : U →ₐ[F] V :=
    { toFun u := ⟨a u.val, hle ⟨u.val, u.prop, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero a)
      map_one' := Subtype.ext (map_one a)
      map_add' x y := Subtype.ext (map_add a x.val y.val)
      map_mul' x y := Subtype.ext (map_mul a x.val y.val)
      commutes' x := Subtype.ext (a.commutes x) }
  have hq : Function.Injective q := q.injective
  have hdim : Module.finrank F U = Module.finrank F V :=
    (finrank_unramifiedLevel F Ω n).trans (finrank_unramifiedLevel F Ω' n).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := q.toLinearMap) hdim).1 hq
  exact AlgEquiv.ofBijective q ⟨hq, hsurj⟩

private theorem unramifiedLevelClosureEquiv_apply (a : Ω ≃ₐ[F] Ω') (n : ℕ+)
    (u : unramifiedLevel F Ω n) :
    ((unramifiedLevelClosureEquiv F Ω Ω' a n u : unramifiedLevel F Ω' n) : Ω') = a (u : Ω) :=
  rfl

private theorem exists_inflated_unramified_carry_eq (z : galoisBrauerGroup F Ω) :
    ∃ (n : ℕ+) (χ : Additive Gal(unramifiedLevel F Ω n/F) →+ QZ) (a : Fˣ),
      inflatedCharacterUnitCup (unramifiedLevel F Ω n) χ (Additive.ofMul a) = z := by
  obtain ⟨n, y, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω z
  let U := unramifiedLevel F Ω n
  let he := unramifiedLevel_ramification F Ω n
  letI : IsCyclic Gal(U/F) := (isUnramifiedSubextension_unramifiedLevel F Ω n).isCyclic
  letI : CommGroup Gal(U/F) := IsCyclic.commGroup
  let χ₀ := cyclicGaloisQZCharacter F U
  let q := unramifiedLevelInv F Ω n y
  have hq : Module.finrank F U • q = 0 :=
    (mem_range_unramifiedInv_iff F U he q).1 ⟨h2GalUnitsAddEquiv F U y, rfl⟩
  have hcard : Nat.card (Additive Gal(U/F)) = Module.finrank F U :=
    (Nat.card_congr Additive.toMul).trans (IsGalois.card_aut_eq_finrank F U)
  obtain ⟨g, hg⟩ := QZ.exists_preimage_of_card_nsmul_eq_zero χ₀
    (cyclicGaloisQZCharacter_injective F U) (hcard.symm ▸ hq)
  have hpow : g.toMul ∈ Subgroup.zpowers (frobenius F U he) := by
    rw [zpowers_frobenius F U he]
    exact Subgroup.mem_top _
  obtain ⟨j, hj⟩ := hpow
  let χ : Additive Gal(U/F) →+ QZ := j • χ₀
  have hχ : χ (Additive.ofMul (frobenius F U he)) = q := by
    change frobenius F U he ^ j = g.toMul at hj
    change j • χ₀ (Additive.ofMul (frobenius F U he)) = q
    rw [← map_zsmul, ← ofMul_zpow, hj]
    exact hg
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let a := uniformizerUnit hπ
  refine ⟨n, χ, a, brauerInv_injective F Ω ?_⟩
  change localCharacterUnitSymbol F Ω U χ (Additive.ofMul a) =
    brauerInv F Ω ((brauerInflation U).hom y)
  rw [localCharacterUnitSymbol_unramifiedLevel, brauerInv_brauerInflation]
  show ord (π : F) • χ (Additive.ofMul (frobenius F U he)) = q
  rw [ord_uniformizer hπ, one_zsmul, hχ]

theorem brauerInv_brauerMapAlong_algEquiv (a : Ω ≃ₐ[F] Ω') (z : galoisBrauerGroup F Ω) :
    brauerInv F Ω' ((brauerMapAlong F F Ω Ω' a.toAlgHom).hom z) = brauerInv F Ω z := by
  obtain ⟨n, χ, b, rfl⟩ := exists_inflated_unramified_carry_eq F Ω z
  let U := unramifiedLevel F Ω n
  let V := unramifiedLevel F Ω' n
  let e := unramifiedLevelClosureEquiv F Ω Ω' a n
  have he (x : U) : (e x : Ω') = a (x : Ω) :=
    unramifiedLevelClosureEquiv_apply F Ω Ω' a n x
  rw [brauerMapAlong_inflatedCharacterUnitCup U V a.toAlgHom e.toAlgHom he χ b]
  let r := galRestrictAlong F F U V e.toAlgHom
  change localCharacterUnitSymbol F Ω' V (χ.comp r.toAdditive) (Additive.ofMul b) =
    localCharacterUnitSymbol F Ω U χ (Additive.ofMul b)
  rw [localCharacterUnitSymbol_unramifiedLevel, localCharacterUnitSymbol_unramifiedLevel]
  have hr : r (frobenius F V (unramifiedLevel_ramification F Ω' n)) =
      frobenius F U (unramifiedLevel_ramification F Ω n) := by
    apply AlgEquiv.ext
    intro x
    apply e.injective
    have h := galRestrictAlong_commutes F F U V e.toAlgHom
      (frobenius F V (unramifiedLevel_ramification F Ω' n)) x
    have hf := DFunLike.congr_fun
      (AlgEquiv.autCongr_frobenius e (unramifiedLevel_ramification F Ω n)
        (unramifiedLevel_ramification F Ω' n)) (e x)
    change e (frobenius F U _ (e.symm (e x))) = _ at hf
    rw [e.symm_apply_apply] at hf
    exact h.trans hf.symm
  exact congrArg (fun g => ord (b : F) • χ (Additive.ofMul g)) hr

section Canonical

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
  [ValuativeRel Ω'] [TopologicalSpace Ω'] [IsValuativeTopology Ω'] [ValuativeExtension F Ω'] in
theorem brauerInvOfIsSepClosure_brauerMapAlong_algEquiv (a : Ω ≃ₐ[F] Ω')
    (z : galoisBrauerGroup F Ω) :
    brauerInvOfIsSepClosure F Ω' ((brauerMapAlong F F Ω Ω' a.toAlgHom).hom z) =
      brauerInvOfIsSepClosure F Ω z := by
  letI := algebraicValuativeRel F Ω
  letI := algebraicTopology F Ω
  haveI := algebraicTopology_isValuativeTopology F Ω
  haveI := algebraicValuativeRel_valuativeExtension F Ω
  letI := algebraicValuativeRel F Ω'
  letI := algebraicTopology F Ω'
  haveI := algebraicTopology_isValuativeTopology F Ω'
  haveI := algebraicValuativeRel_valuativeExtension F Ω'
  exact brauerInv_brauerMapAlong_algEquiv F Ω Ω' a z

end Canonical

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInv_brauerMapAlong_algEquiv
#print axioms GroundTheory.ProfCoh.brauerInvOfIsSepClosure_brauerMapAlong_algEquiv
