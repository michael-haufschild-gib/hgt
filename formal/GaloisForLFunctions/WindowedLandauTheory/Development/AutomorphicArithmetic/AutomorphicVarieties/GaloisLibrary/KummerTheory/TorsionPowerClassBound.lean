import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CMUnitPowerClasses
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.KummerRadicalField

/-! The image of roots of unity in power classes is cyclic of order
at most the exponent. Field torsion lifts to torsion in the integer units. -/

noncomputable section

open NumberField FractionalIdeal
open GlobalTheory.Kummer
open scoped nonZeroDivisors

namespace UpperTheory.V.Kum

variable (K : Type) [Field K] [NumberField K]

private theorem exists_integerUnit_torsion {a : Kˣ} (ha : a ∈ CommGroup.torsion Kˣ) :
    ∃ u : NumberField.Units.torsion K,
      Units.map (algebraMap (𝓞 K) K).toMonoidHom u.val = a := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp ha)
  have hJ : (toPrincipalIdeal (𝓞 K) K a) ^ n = (1 : IdealUnits K) ^ n := by
    rw [← map_pow, hpow, map_one, one_pow]
  obtain ⟨u, hu⟩ := exists_integerUnit_of_principal_eq_one K a (idealPow_injective K hn.ne' hJ)
  let f := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hfu : Function.Injective f :=
    Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have htor : u ∈ NumberField.Units.torsion K := by
    apply (CommGroup.mem_torsion _).mpr
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hfu ?_⟩
    rw [map_pow, map_one, show f u = a from hu, hpow]
  exact ⟨⟨u, htor⟩, hu⟩

def torsionPowerClasses (n : ℕ) : Subgroup (PowerClasses K n) :=
  (NumberField.Units.torsion K).map
    ((QuotientGroup.mk' _).comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom))

theorem powerClass_mem_torsionImage_of_mem_sup {n : ℕ} {a : Kˣ}
    (ha : a ∈ CommGroup.torsion Kˣ ⊔ (powMonoidHom n : Kˣ →* Kˣ).range) :
    (a : PowerClasses K n) ∈ torsionPowerClasses K n := by
  obtain ⟨t, ht, x, hx, rfl⟩ := Subgroup.mem_sup.mp ha
  obtain ⟨u, hu⟩ := exists_integerUnit_torsion K ht
  let q := QuotientGroup.mk' ((powMonoidHom n : Kˣ →* Kˣ).range)
  refine ⟨u.val, u.2, ?_⟩
  change q (Units.map (algebraMap (𝓞 K) K).toMonoidHom u.val) = q (t * x)
  rw [hu]
  apply QuotientGroup.eq.mpr
  change t⁻¹ * (t * x) ∈ (powMonoidHom n : Kˣ →* Kˣ).range
  rwa [inv_mul_cancel_left]

private def torsionPowerClassMap (n : ℕ) :
    NumberField.Units.torsion K →* torsionPowerClasses K n :=
  let q := QuotientGroup.mk' ((powMonoidHom n : Kˣ →* Kˣ).range)
  let f := q.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
  (f.comp (NumberField.Units.torsion K).subtype).codRestrict _ fun x => ⟨x.val, x.2, rfl⟩

omit [NumberField K] in
private theorem torsionPowerClassMap_surjective (n : ℕ) :
    Function.Surjective (torsionPowerClassMap K n) := by
  rintro ⟨a, ⟨u, hu, rfl⟩⟩
  exact ⟨⟨u, hu⟩, rfl⟩

instance (n : ℕ) : Finite (torsionPowerClasses K n) :=
  Finite.of_surjective _ (torsionPowerClassMap_surjective K n)

theorem card_torsionPowerClasses_le {n : ℕ} (hn : n ≠ 0) :
    Nat.card (torsionPowerClasses K n) ≤ n := by
  letI : IsCyclic (torsionPowerClasses K n) := isCyclic_of_surjective (torsionPowerClassMap K n) (torsionPowerClassMap_surjective K n)
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := torsionPowerClasses K n)
  have heq : Subgroup.zpowers y = ⊤ := eq_top_iff.mpr fun x _ => hy x
  have hypow : y ^ n = 1 := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ y.val
    change y.val ^ n = 1
    rw [← ha, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have hd : orderOf y ∣ n := orderOf_dvd_of_pow_eq_one hypow
  calc
    Nat.card (torsionPowerClasses K n) = Nat.card (Subgroup.zpowers y) := by
      rw [heq]
      exact Nat.card_congr Subgroup.topEquiv.symm.toEquiv
    _ = orderOf y := Nat.card_zpowers y
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.card_torsionPowerClasses_le
