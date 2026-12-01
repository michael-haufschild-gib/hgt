import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.OrdinaryClassGroupReciprocity
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.GlobalArtinEquivariance
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.FiniteDegreeOneFrobenius
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicClassGroupAction

/-! At a finite stage detecting the ordinary class quotient, arithmetic
Frobenius maps to the class of its unramified prime. -/

noncomputable section

open NumberField IsDedekindDomain GlobalTheory.Reciprocity.IdeleGroup IntermediateField FractionalIdeal WithZero
open GaloisForLFunctions GaloisForLFunctions.HeckeLFunctions UpperTheory.V.Kum
open scoped nonZeroDivisors Pointwise IsMulCommutative

namespace GlobalTheory.Reciprocity

variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

private theorem exists_uniformizer_idele (v : HeightOneSpectrum (𝓞 K)) :
    ∃ x : (v.adicCompletion K)ˣ, -log (Valued.v (x : v.adicCompletion K)) = 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hne : ((π : K) : v.adicCompletion K) ≠ 0 := by
    intro h
    have h' := congrArg Valued.v h
    rw [v.valuedAdicCompletion_eq_valuation', hπ, map_zero] at h'
    exact exp_ne_zero h'
  refine ⟨Units.mk0 _ hne, ?_⟩
  rw [Units.val_mk0, v.valuedAdicCompletion_eq_valuation', hπ, log_exp, neg_neg]

private theorem ordinaryClass_frobenius
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (ha : MatchesFiniteIdelicArtin K Ω a) (T : finiteAbelianExtensions K Ω)
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (hc : c.comp (a.comp (ideleClassToCompact K)) = ideleClassToOrdinary K)
    (ψ : Gal((T : IntermediateField K Ω)/K) →* ClassGroup (𝓞 K))
    (hψ : ∀ s, ψ (restrictAbPi K Ω s T) = c s)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : let L := (T : IntermediateField K Ω)
      letI := T.2.1
      letI := T.2.2
      letI : NumberField L := NumberField.of_module_finite K L
      IsUnramifiedPrime K L Gal(L/K) v) :
    let L := (T : IntermediateField K Ω)
    letI := T.2.1
    letI := T.2.2
    letI : NumberField L := NumberField.of_module_finite K L
    letI : Fintype Gal(L/K) := Fintype.ofFinite _
    ψ (frobeniusElement K L Gal(L/K) v) =
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by
  dsimp only
  let L := (T : IntermediateField K Ω)
  letI : FiniteDimensional K L := T.2.1
  letI : IsAbelianGalois K L := T.2.2
  letI : NumberField L := NumberField.of_module_finite K L
  obtain ⟨x, hx⟩ := exists_uniformizer_idele K v
  have hArt := finiteIdelicArtin_finiteEmbedding_of_unramified (finiteStageArtin K Ω a T)
    (finiteStageArtin_isFiniteIdelicArtin K Ω a ha T) v hv x
  rw [hx, zpow_one] at hArt
  rw [← hArt]
  change ψ (restrictAbPi K Ω (a (toCompactIdeleClassQuotient K (finiteEmbedding v x))) T) = _
  rw [hψ]
  have hx' : ord v (finiteEmbedding v x) = 1 := (ord_finiteEmbedding_self v x).trans hx
  change (c.comp (a.comp (ideleClassToCompact K))) (IdeleClassGroup.mk K (finiteEmbedding v x)) = _
  rw [hc, ideleClassToOrdinary_mk]
  change ClassGroup.mk K (toFractionalIdeal (finiteEmbedding v x)) = _
  rw [toFractionalIdeal_finiteEmbedding, hx', zpow_one]
  exact ClassGroup.mk_mk0 K _

private theorem exists_ordinaryArtin_detectingStage
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (ha : IsOpenQuotientMap a)
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (hcopen : IsOpen (c.ker : Set Gal(maximalAbelianExtension K Ω/K))) :
    ∃ S : finiteAbelianExtensions K Ω, ∀ s t,
      restrictAbPi K Ω s S = restrictAbPi K Ω t S → c s = c t := by
  let N := c.ker.comap a
  have hN : IsOpen (N : Set (CompactIdeleClassQuotient K)) := hcopen.preimage ha.continuous
  have hker : a.ker ≤ N := fun x hx => by
    change c (a x) = 1
    rw [show a x = 1 from hx, map_one]
  obtain ⟨S, hS⟩ := exists_finite_restriction_kernel_le K Ω a ha.continuous N hN hker
  let R : IntermediateField K Ω := S.val
  letI : IsAbelianGalois K R := S.2.2
  let r := restrictAb R (le_maximalAbelianExtension R)
  refine ⟨S, fun s t h => ?_⟩
  obtain ⟨x, hx⟩ := ha.surjective (s / t)
  have hr : r s = r t := h
  have hxr : r (a x) = 1 := by rw [hx, map_div, hr, div_self']
  have hc := hS x hxr
  change c (a x) = 1 at hc
  rw [hx, map_div, div_eq_one] at hc
  exact hc

private theorem exists_ordinaryClassArtin_lift_at_stage
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (S : finiteAbelianExtensions K Ω) (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hSL : S.val ≤ L)
    (hS : ∀ s t, restrictAbPi K Ω s S = restrictAbPi K Ω t S → c s = c t) :
    ∃ ψ : Gal(L/K) →* ClassGroup (𝓞 K),
      ∀ y, ψ (restrictAb L (le_maximalAbelianExtension L) y) = c y := by
  let T : finiteAbelianExtensions K Ω := ⟨L, inferInstance, inferInstance⟩
  let p := restrictAb L (le_maximalAbelianExtension L)
  have hp : Function.Surjective p := restrictAb_surjective L _
  have hpc : p.ker ≤ c.ker := by
    intro y hy
    have he : p y = p 1 := (show p y = 1 from hy).trans (map_one p).symm
    have hS' := restrictAbPi_eq_of_le K Ω (L := S) (L' := T) hSL he
    exact (hS y 1 hS').trans (map_one c)
  let e := p.liftOfRightInverse (Function.surjInv hp) (Function.rightInverse_surjInv hp)
    (G₃ := ClassGroup (𝓞 K))
  let ψ := e ⟨c, hpc⟩
  have hψ : ψ.comp p = c := MonoidHom.liftOfRightInverse_comp _ _ _ _
  exact ⟨ψ, fun y => DFunLike.congr_fun hψ y⟩

section Conjugation

attribute [local instance] primeMulAction

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (K : IntermediateField F Ω) [FiniteDimensional F K] [IsAbelianGalois F K]
  [NumberField K] [IsAlgClosure K Ω]

private theorem ordinaryClassArtin_conjugate_of_normal_stage
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (hm : MatchesFiniteIdelicArtin K Ω a)
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (hc : c.comp (a.comp (ideleClassToCompact K)) = ideleClassToOrdinary K)
    (t : Gal(Ω/F)) (s : Gal(Ω/K)) (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [Algebra F L] [IsScalarTower F K L] [IsScalarTower F L Ω] [IsGalois F L]
    (ψ : Gal(L/K) →* ClassGroup (𝓞 K))
    (hψ : ∀ y, ψ (restrictAb L (le_maximalAbelianExtension L) y) = c y) :
    c (toMaxAb K Ω (relativeAutConj F K Ω t s)) =
      clMap (AlgEquiv.restrictNormalHom K t).toRingEquiv (c (toMaxAb K Ω s)) := by
  letI : NumberField L := NumberField.of_module_finite K L
  let T : finiteAbelianExtensions K Ω := ⟨L, inferInstance, inferInstance⟩
  letI : CommGroup Gal(K/F) := { (inferInstance : Group Gal(K/F)) with mul_comm := IsMulCommutative.is_comm.comm }
  letI : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := IsMulCommutative.is_comm.comm }
  letI : Fintype Gal(L/K) := Fintype.ofFinite _
  let r : Gal(K/F) := AlgEquiv.restrictNormalHom K t
  let t' : Gal(L/F) := AlgEquiv.restrictNormalHom L t
  let s' : Gal(L/K) := AlgEquiv.restrictNormalHom L s
  have hrt : AlgEquiv.restrictNormalHom K t' = r :=
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply K L t).symm
  let B := {v : HeightOneSpectrum (𝓞 K) | ¬ IsUnramifiedPrime K L Gal(L/K) v}
  have hB : B.Finite := finite_not_isUnramifiedPrime (K := K) (L := L) (G := Gal(L/K))
  have hB' : ((fun v : HeightOneSpectrum (𝓞 K) => r • v) ⁻¹' B).Finite :=
    hB.preimage (MulAction.injective r).injOn
  obtain ⟨v, hv, -, P, hP, hPv, hF⟩ :=
    GlobalTheory.DegreeOneFrobenius.exists_arithmeticFrobenius_away K L s' _ (hB.union hB')
  letI := hP
  letI := hPv
  have hu : IsUnramifiedPrime K L Gal(L/K) v := not_not.mp fun h => hv (Or.inl h)
  have hu' : IsUnramifiedPrime K L Gal(L/K) (r • v) := not_not.mp fun h => hv (Or.inr h)
  have hs' : s' = frobeniusElement K L Gal(L/K) v := by
    have he := hF.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) P)
    rw [hu P inferInstance inferInstance, Subgroup.mem_bot, arithFrobAt_eq_frobeniusElement hu P] at he
    exact mul_inv_eq_one.mp he
  have htrans : AlgEquiv.restrictNormalHom L (relativeAutConj F K Ω t s) =
      frobeniusElement K L Gal(L/K) (r • v) := by
    rw [← relativeAutConj_restrictNormalHom F Ω K (P := L) t s]
    change relativeAutConj F K L t' s' = _
    have hf := frobeniusElement_smul_eq_relativeAutConj F K L t' hu (hrt.symm ▸ hu')
    rw [hs', ← hf, hrt]
  have hclass (w : HeightOneSpectrum (𝓞 K)) (hw : IsUnramifiedPrime K L Gal(L/K) w) :
      ψ (frobeniusElement K L Gal(L/K) w) =
        ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ :=
    ordinaryClass_frobenius K Ω a hm T c hc ψ hψ w hw
  have hrψ (y : Gal(Ω/K)) : ψ (AlgEquiv.restrictNormalHom L y) = c (toMaxAb K Ω y) := by
    exact (congrArg ψ (restrictAbPi_toMaxAb K Ω T y).symm).trans (hψ _)
  rw [← hrψ, ← hrψ, htrans]
  change _ = clMap r.toRingEquiv (ψ s')
  rw [hs', hclass v hu, hclass (r • v) hu', class_map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact asIdeal_prime_smul K Gal(K/F) r v

theorem ordinaryClassArtin_conjugate
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (ha : IsOpenQuotientMap a) (hm : MatchesFiniteIdelicArtin K Ω a)
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (hcopen : IsOpen (c.ker : Set Gal(maximalAbelianExtension K Ω/K)))
    (hc : c.comp (a.comp (ideleClassToCompact K)) = ideleClassToOrdinary K)
    (t : Gal(Ω/F)) (s : Gal(Ω/K)) :
    c (toMaxAb K Ω (relativeAutConj F K Ω t s)) =
      clMap (AlgEquiv.restrictNormalHom K t).toRingEquiv (c (toMaxAb K Ω s)) := by
  obtain ⟨S, hS⟩ := exists_ordinaryArtin_detectingStage K Ω a ha c hcopen
  let R : IntermediateField K Ω := S.val
  letI : FiniteDimensional K R := S.2.1
  letI : IsAbelianGalois K R := S.2.2
  obtain ⟨L, hSL, hLF, hLA, hLG⟩ := exists_finiteAbelianStage_normalOver F Ω K R
  letI : FiniteDimensional K L := hLF
  letI : IsAbelianGalois K L := hLA
  letI : NumberField L := NumberField.of_module_finite K L
  letI : Algebra F L := (inferInstance : Algebra F (L.restrictScalars F))
  letI : IsGalois F L := hLG
  letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F L Ω := (inferInstance : IsScalarTower F (L.restrictScalars F) Ω)
  obtain ⟨ψ, hψ⟩ := exists_ordinaryClassArtin_lift_at_stage K Ω c S L hSL hS
  exact ordinaryClassArtin_conjugate_of_normal_stage F Ω K a hm c hc t s L ψ hψ


end Conjugation

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.ordinaryClassArtin_conjugate
