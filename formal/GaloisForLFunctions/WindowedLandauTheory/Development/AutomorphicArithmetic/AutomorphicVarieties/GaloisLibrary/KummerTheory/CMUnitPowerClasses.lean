import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.SelmerIdealRoot
import Mathlib.NumberTheory.NumberField.CMField

/-! In a CM field a unit divided by its conjugate has finite order.
For an odd power exponent this controls the kernel of the minus-part map
from Selmer classes to ideal classes. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal GaloisForLFunctions.HeckeLFunctions
open scoped nonZeroDivisors

namespace UpperTheory.V.Kum

variable (K : Type*) [Field K] [NumberField K]

theorem exists_integerUnit_of_principal_eq_one (a : Kˣ) (ha : toPrincipalIdeal (𝓞 K) K a = 1) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom u = a := by
  have hval (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (a : K) = 1 := by
    apply (count_spanSingleton_eq_zero_iff v a).mp
    rw [← coe_toPrincipalIdeal, ha, Units.val_one, count_one]
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (a : K)
    (fun v => (hval v).le)
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((a⁻¹ : Kˣ) : K)
    (fun v => by rw [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one])
  have hxy : x * y = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, hx, hy, map_one, Units.mul_inv]
  exact ⟨Units.mkOfMulEqOne x y hxy, Units.ext hx⟩

section CM

variable [IsCMField K]

abbrev cmConjUnit : Kˣ →* Kˣ :=
  Units.map (IsCMField.complexConj K).toRingEquiv.toMonoidHom

theorem unit_div_cmConj_mem_torsion (a : Kˣ) (ha : toPrincipalIdeal (𝓞 K) K a = 1) :
    a / cmConjUnit K a ∈ CommGroup.torsion Kˣ := by
  obtain ⟨u, hu⟩ := exists_integerUnit_of_principal_eq_one K a ha
  let f := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hcu : f (IsCMField.unitsComplexConj K u) = cmConjUnit K a := by
    rw [← hu]
    exact Units.ext rfl
  have het := f.isOfFinOrder ((IsCMField.unitsMulComplexConjInv K u).2)
  change IsOfFinOrder (f (u * (IsCMField.unitsComplexConj K u)⁻¹)) at het
  rw [map_mul, map_inv, hu, hcu] at het
  exact (CommGroup.mem_torsion _).2 (by simpa only [div_eq_mul_inv] using het)

theorem mem_torsion_sup_powers_of_unit (a : Kˣ) (ha : toPrincipalIdeal (𝓞 K) K a = 1)
    {n : ℕ} (hn : Odd n) (hc : a * cmConjUnit K a ∈ (powMonoidHom n : Kˣ →* Kˣ).range) :
    a ∈ CommGroup.torsion Kˣ ⊔ (powMonoidHom n : Kˣ →* Kˣ).range := by
  have htor := unit_div_cmConj_mem_torsion K a ha
  have ha₂ : a ^ 2 ∈ CommGroup.torsion Kˣ ⊔ (powMonoidHom n : Kˣ →* Kˣ).range := by
    have e : a ^ 2 = (a / cmConjUnit K a) * (a * cmConjUnit K a) := by
      rw [div_eq_mul_inv, mul_mul_mul_comm, inv_mul_cancel, mul_one, pow_two]
    rw [e]
    exact Subgroup.mul_mem_sup htor hc
  obtain ⟨k, rfl⟩ := hn
  have hpow : a ^ (2 * k + 1) ∈
      CommGroup.torsion Kˣ ⊔ (powMonoidHom (2 * k + 1) : Kˣ →* Kˣ).range :=
    Subgroup.mem_sup_right ⟨a, rfl⟩
  rw [pow_succ, pow_mul] at hpow
  exact (Subgroup.mul_mem_cancel_left _ (Subgroup.pow_mem _ ha₂ k)).mp hpow

theorem selmer_minus_kernel_torsion {n : ℕ} (hn : Odd n) (a : idealPowerSelmer K n)
    (ha : selmerIdealClass K hn.pos.ne' a = 1)
    (hc : a.val * cmConjUnit K a.val ∈ (powMonoidHom n : Kˣ →* Kˣ).range) :
    a.val ∈ CommGroup.torsion Kˣ ⊔ (powMonoidHom n : Kˣ →* Kˣ).range := by
  obtain ⟨b, hb⟩ := (selmerIdealClass_eq_one_iff K hn.pos.ne' a).mp ha
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  let u := a.val / b ^ n
  have hnorm : u * cmConjUnit K u ∈ P := by
    dsimp only [u]
    rw [map_div, map_pow, div_mul_div_comm, ← mul_pow]
    exact P.div_mem hc ⟨_, rfl⟩
  have hu := mem_torsion_sup_powers_of_unit K u hb hn hnorm
  have h := (CommGroup.torsion Kˣ ⊔ P).mul_mem hu (Subgroup.mem_sup_right ⟨b, rfl⟩)
  simpa only [u, powMonoidHom_apply, div_mul_cancel] using h

end CM
end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.selmer_minus_kernel_torsion
