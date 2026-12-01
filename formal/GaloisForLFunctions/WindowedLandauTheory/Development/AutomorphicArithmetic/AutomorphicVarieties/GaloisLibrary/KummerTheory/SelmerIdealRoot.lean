import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleDivisor

/-! A principal fractional ideal whose exponents are divisible by a
positive integer has a unique ideal root. Its class is torsion. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open GaloisForLFunctions.HeckeLFunctions GlobalTheory.Reciprocity
open scoped nonZeroDivisors

namespace UpperTheory.V.Kum

variable (K : Type*) [Field K] [NumberField K]

abbrev IdealUnits := (FractionalIdeal (𝓞 K)⁰ K)ˣ

theorem idealPow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun I : IdealUnits K => I ^ n) := by
  intro I J h
  refine fractionalIdealUnits_eq_iff.mpr fun v => ?_
  have he := congrArg (fun A : IdealUnits K => count K v A.val) h
  simp only [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow] at he
  exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn) he

/-- Fractional ideals that admit an `n`-th root are characterized by
divisibility at every finite prime. -/
theorem exists_idealPow_eq_iff {n : ℕ} (J : IdealUnits K) :
    (∃ I : IdealUnits K, I ^ n = J) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), (n : ℤ) ∣ count K v J.val := by
  constructor
  · rintro ⟨I, rfl⟩ v
    rw [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]
    exact dvd_mul_right _ _
  · intro h
    let d (v : HeightOneSpectrum (𝓞 K)) := count K v J.val / (n : ℤ)
    have hd : ∀ᶠ v in Filter.cofinite, d v = 0 :=
      (FractionalIdeal.finite_factors J.val).mono fun v hv => by simp [d, hv]
    refine ⟨∏ᶠ v, idealUnit v.ne_bot ^ d v, fractionalIdealUnits_eq_iff.mpr fun v => ?_⟩
    rw [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, count_finprod_primeIdealUnit_zpow _ hd]
    exact Int.mul_ediv_cancel' (h v)

def idealPowerSelmer (n : ℕ) : Subgroup Kˣ :=
  ((powMonoidHom n : IdealUnits K →* IdealUnits K).range).comap (toPrincipalIdeal (𝓞 K) K)

private theorem exists_selmerIdealRoot {n : ℕ} (a : idealPowerSelmer K n) :
    ∃ I : IdealUnits K, I ^ n = toPrincipalIdeal (𝓞 K) K a.val :=
  a.property

private def idealRoot {n : ℕ} (a : idealPowerSelmer K n) : IdealUnits K :=
  (exists_selmerIdealRoot K a).choose

private theorem idealRoot_pow {n : ℕ} (a : idealPowerSelmer K n) :
    (idealRoot K a) ^ n = toPrincipalIdeal (𝓞 K) K a.val :=
  (exists_selmerIdealRoot K a).choose_spec

def selmerIdealRoot {n : ℕ} (hn : n ≠ 0) : idealPowerSelmer K n →* IdealUnits K where
  toFun := idealRoot K
  map_one' := by
    apply idealPow_injective K hn
    change idealRoot K (1 : idealPowerSelmer K n) ^ n = (1 : IdealUnits K) ^ n
    rw [idealRoot_pow, one_pow, Subgroup.coe_one, map_one]
  map_mul' a b := by
    apply idealPow_injective K hn
    change idealRoot K (a * b) ^ n = (idealRoot K a * idealRoot K b) ^ n
    rw [idealRoot_pow, mul_pow, idealRoot_pow, idealRoot_pow, Subgroup.coe_mul, map_mul]

theorem selmerIdealRoot_pow {n : ℕ} (hn : n ≠ 0) (a : idealPowerSelmer K n) :
    (selmerIdealRoot K hn a) ^ n = toPrincipalIdeal (𝓞 K) K a.val :=
  idealRoot_pow K a

def selmerIdealClass {n : ℕ} (hn : n ≠ 0) : idealPowerSelmer K n →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp (selmerIdealRoot K hn)

theorem selmerIdealClass_pow_eq_one {n : ℕ} (hn : n ≠ 0) (a : idealPowerSelmer K n) :
    selmerIdealClass K hn a ^ n = 1 := by
  change ClassGroup.mk K (selmerIdealRoot K hn a) ^ n = 1
  rw [← map_pow, selmerIdealRoot_pow]
  exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨_, by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

theorem selmerIdealClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (a : idealPowerSelmer K n) :
    selmerIdealClass K hn a = 1 ↔
      ∃ b : Kˣ, a.val / b ^ n ∈ (toPrincipalIdeal (𝓞 K) K).ker := by
  let f := toPrincipalIdeal (𝓞 K) K
  have hroot : (selmerIdealRoot K hn a) ^ n = f a.val := selmerIdealRoot_pow K hn a
  constructor
  · intro ha
    change ClassGroup.mk K (selmerIdealRoot K hn a) = 1 at ha
    have hq := congrArg (ClassGroup.equiv K) ha
    rw [ClassGroup.equiv_mk, map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
    obtain ⟨b, hb⟩ := hq
    have hb' : f b = selmerIdealRoot K hn a := by
      apply Units.ext
      simpa only [canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl, Units.coe_mapEquiv,
        MulEquiv.refl_apply] using congrArg Units.val hb
    change ∃ b : Kˣ, f (a.val / b ^ n) = 1
    refine ⟨b, ?_⟩
    rw [map_div, map_pow, hb', ← hroot, div_self']
  · rintro ⟨b, hb⟩
    have he : f a.val = f b ^ n := by
      change f (a.val / b ^ n) = 1 at hb
      rwa [map_div, map_pow, div_eq_one] at hb
    have hI : selmerIdealRoot K hn a = f b := idealPow_injective K hn (hroot.trans he)
    change ClassGroup.mk K (selmerIdealRoot K hn a) = 1
    rw [hI]
    exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨_, by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_idealPow_eq_iff
#print axioms UpperTheory.V.Kum.selmerIdealClass_eq_one_iff
