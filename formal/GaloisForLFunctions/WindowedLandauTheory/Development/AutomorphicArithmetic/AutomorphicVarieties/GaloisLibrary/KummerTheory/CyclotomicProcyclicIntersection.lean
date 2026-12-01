import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicImageGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.AbsoluteCharacterExtension

/-! In the closure of the powers of a cyclotomic generator, the
kernel of the cyclotomic character has no characters of ℓ-primary
torsion. An open kernel gives a finite quotient in which this
intersection has order prime to ℓ. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.FW UpperTheory.V.PropA

namespace UpperTheory.V.Kum

theorem character_vanishes_on_cyclotomic_generator_intersection
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] {c : ℕ} {g : G F Ω} (hg : IsLevel l (cycZ F Ω l g : ℤ_[l]) c)
    {M : Type} [AddCommGroup M] (χ : Additive (cycZ F Ω l).ker →+ M)
    (hχ : IsLocallyConstant fun x => χ (Additive.ofMul x))
    (hM : ∀ z : M, ∃ n : ℕ, l ^ n • z = 0) :
    ∀ x : (cycZ F Ω l).ker, x.val ∈ (Subgroup.zpowers g).topologicalClosure →
      χ (Additive.ofMul x) = 0 := by
  let H := (cycZ F Ω l).ker
  intro x hx
  let f : H → M := fun u => χ (Additive.ofMul u)
  have h1 : f 1 = 0 := χ.map_zero
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp (hχ.isOpen_fiber 0)
  have hW1 : (1 : G F Ω) ∈ W := by
    have h : (1 : H) ∈ Subtype.val ⁻¹' W := by rw [hWeq]; exact h1
    exact h
  obtain ⟨E, hfin, hnormal, hEW⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F Ω W).mp (hW.mem_nhds hW1)
  letI := hfin
  letI := hnormal
  let N := E.fixingSubgroup
  letI : N.Normal := by change E.fixingSubgroup.Normal; rw [← IntermediateField.restrictNormalHom_ker]; infer_instance
  have hNo : IsOpen (N : Set (G F Ω)) := IntermediateField.fixingSubgroup_isOpen E
  have hN (u : H) (hu : u.val ∈ N) : f u = 0 := by
    have h : u ∈ Subtype.val ⁻¹' W := hEW hu
    rwa [hWeq] at h
  let q := QuotientGroup.mk' N
  let d := orderOf (q g)
  have hd : 0 < d := by
    letI : Finite (G F Ω ⧸ N) := Subgroup.quotient_finite_of_isOpen _ hNo
    exact orderOf_pos (q g)
  have hp : l.Prime := Fact.out
  obtain ⟨a, d', hd', hdecomp⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' l hp.ne_one
  let J := cyclotomicFixingSubgroup F Ω l (c + a)
  have hJo : IsOpen (J : Set (G F Ω)) := IntermediateField.fixingSubgroup_isOpen _
  let S := (fun y : G F Ω => x.val⁻¹ * y) ⁻¹' ((N : Set (G F Ω)) ∩ (J : Set (G F Ω)))
  have hS : IsOpen S := (hNo.inter hJo).preimage (continuous_const.mul continuous_id)
  have hxS : x.val ∈ S := by
    change x.val⁻¹ * x.val ∈ (N : Set (G F Ω)) ∩ (J : Set (G F Ω))
    rw [inv_mul_cancel]
    exact ⟨N.one_mem, J.one_mem⟩
  have hx' : x.val ∈ closure ((Subgroup.zpowers g : Subgroup (G F Ω)) : Set (G F Ω)) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact hx
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff.mp hx' S hS hxS
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyz
  obtain ⟨hNm, hJm⟩ := hy
  have hq : q x.val = q (g ^ m) := by
    have he := (QuotientGroup.eq_one_iff _).mpr hNm
    change q (x.val⁻¹ * g ^ m) = 1 at he
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he
  have hc : (redU l (c + a) (cycZ F Ω l g)) ^ m = 1 := by
    change x.val⁻¹ * g ^ m ∈ cyclotomicFixingSubgroup F Ω l (c + a) at hJm
    rw [cyclotomicFixingSubgroup_eq_ker_cycMod, MonoidHom.mem_ker] at hJm
    change redU l (c + a) (cycZ F Ω l (x.val⁻¹ * g ^ m)) = 1 at hJm
    rwa [map_mul, map_inv, MonoidHom.mem_ker.mp x.property, inv_one, one_mul, map_zpow, map_zpow] at hJm
  have hord : orderOf (redU l (c + a) (cycZ F Ω l g)) = l ^ a := by
    rw [← Nat.card_zpowers, ← finite_congruence_eq_zpowers hg]
    exact natCard_unitsMap_primePower_ker l hg.2.1 a
  have hma : (l : ℤ) ^ a ∣ m := by
    have := orderOf_dvd_iff_zpow_eq_one.mpr hc
    rw [hord, Nat.cast_pow] at this
    exact this
  obtain ⟨i, hi⟩ := hma
  have hqd : q (x ^ d').val = 1 := by
    change q (x.val ^ d') = 1
    rw [map_pow, hq, map_zpow, ← zpow_natCast, ← zpow_mul,
      show m * (d' : ℤ) = (d : ℤ) * i by rw [hi, hdecomp]; push_cast; ring,
      zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hkill : d' • f x = 0 := by
    have hxN : (x ^ d').val ∈ N := (QuotientGroup.eq_one_iff _).mp hqd
    have he := hN (x ^ d') hxN
    change χ (d' • Additive.ofMul x) = 0 at he
    rwa [map_nsmul] at he
  obtain ⟨n, hn⟩ := hM (f x)
  have hcop : Nat.Coprime d' (l ^ n) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd'))
  have ho := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hkill)
    (addOrderOf_dvd_of_nsmul_eq_zero hn)
  rw [hcop.gcd_eq_one] at ho
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho)

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.character_vanishes_on_cyclotomic_generator_intersection
