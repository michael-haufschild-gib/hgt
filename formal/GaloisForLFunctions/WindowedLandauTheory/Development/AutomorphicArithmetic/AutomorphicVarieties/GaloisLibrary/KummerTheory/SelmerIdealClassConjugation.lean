import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CMUnitPowerClasses
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicClassGroupAction

/-! The ideal class of a minus Kummer radical is minus. The product of its
ideal root and the conjugate root is principal by uniqueness of ideal roots. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace UpperTheory.V.Kum

private theorem canonicalEquiv_eq_ringEquivOfRingEquiv
    {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra R L] [IsFractionRing R L] :
    canonicalEquiv R⁰ K L = ringEquivOfRingEquiv K L (RingEquiv.refl R) := by
  ext I x
  rw [mem_canonicalEquiv_apply]
  change _ ↔ x ∈ (ringEquivOfRingEquiv K L (RingEquiv.refl R) I).val
  rw [ringEquivOfRingEquiv_apply_val, Submodule.mem_map]
  rfl

private theorem classGroup_mulEquiv_mk_fractional
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R ≃+* R) (I : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk K I) =
      ClassGroup.mk K (Units.map (ringEquivOfRingEquiv K K f).toMonoidHom I) := by
  let L := FractionRing R
  let e := ClassGroup.equiv (R := R) L
  apply e.injective
  dsimp only [ClassGroup.mulEquiv, MulEquiv.trans_apply]
  change e (e.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  simp only [e, ClassGroup.equiv_mk, QuotientGroup.congr_mk']
  apply congrArg (QuotientGroup.mk' (toPrincipalIdeal R L).range)
  apply Units.ext
  change ringEquivOfRingEquiv L L f (canonicalEquiv R⁰ K L I.val) =
    canonicalEquiv R⁰ K L (ringEquivOfRingEquiv K K f I.val)
  rw [canonicalEquiv_eq_ringEquivOfRingEquiv, ← ringEquivOfRingEquiv_trans_apply,
    ← ringEquivOfRingEquiv_trans_apply]
  exact congrArg (fun g => ringEquivOfRingEquiv K L g I.val) (RingEquiv.ext fun _ => rfl)

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

private theorem fractional_cmConj_principal (a : Kˣ) :
    Units.map (ringEquivOfRingEquiv K K
      (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv)).toMonoidHom
      (toPrincipalIdeal (𝓞 K) K a) = toPrincipalIdeal (𝓞 K) K (cmConjUnit K a) := by
  let f := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  have hf : IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) f =
      (IsCMField.complexConj K).toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro x
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  apply Units.ext
  simp only [Units.coe_map, coe_toPrincipalIdeal]
  change ringEquivOfRingEquiv K K f (spanSingleton (𝓞 K)⁰ (a : K)) =
    spanSingleton (𝓞 K)⁰ (IsCMField.complexConj K (a : K))
  rw [ringEquivOfRingEquiv_spanSingleton, hf]
  rfl

theorem selmerIdealClass_mul_conj_eq_one {n : ℕ} (hn : n ≠ 0) (a : idealPowerSelmer K n)
    (ha : a.val * cmConjUnit K a.val ∈ (powMonoidHom n : Kˣ →* Kˣ).range) :
    selmerIdealClass K hn a * clMap (IsCMField.complexConj K).toRingEquiv
      (selmerIdealClass K hn a) = 1 := by
  obtain ⟨b, hb⟩ := ha
  let f := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  let g := Units.map (ringEquivOfRingEquiv K K f).toMonoidHom
  let A := selmerIdealRoot K hn a
  have hA : (A * g A) ^ n = (toPrincipalIdeal (𝓞 K) K b) ^ n := by
    rw [mul_pow, ← map_pow g, show A ^ n = toPrincipalIdeal (𝓞 K) K a.val from selmerIdealRoot_pow K hn a,
      show g (toPrincipalIdeal (𝓞 K) K a.val) = toPrincipalIdeal (𝓞 K) K (cmConjUnit K a.val)
        from fractional_cmConj_principal K a.val, ← map_mul, ← map_pow]
    exact congrArg (toPrincipalIdeal (𝓞 K) K) hb.symm
  have hJ : A * g A = toPrincipalIdeal (𝓞 K) K b := idealPow_injective K hn hA
  change ClassGroup.mk K A * ClassGroup.mulEquiv f (ClassGroup.mk K A) = 1
  rw [classGroup_mulEquiv_mk_fractional, ← map_mul, show A * g A = _ from hJ]
  exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨_, by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.selmerIdealClass_mul_conj_eq_one
