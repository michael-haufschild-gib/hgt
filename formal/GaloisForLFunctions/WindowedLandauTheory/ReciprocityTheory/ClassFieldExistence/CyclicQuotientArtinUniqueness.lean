import Mathlib.GroupTheory.SpecificGroups.Cyclic
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleDoubleDual

/-! Two reciprocity maps whose values generate the same cyclic subgroups
are determined by their common projection onto a cyclic quotient of full exponent. -/

namespace GlobalTheory.Reciprocity

theorem monoidHom_eq_of_cyclic_quotient {A D H : Type*} [Group A] [Group D] [Group H]
    [Finite D] [Finite H] [IsCyclic H]
    (f g : A →* D) (q : D →* H) (hq : Function.Surjective (q.comp f))
    (hord : ∀ d : D, orderOf d ∣ Nat.card H)
    (hcompat : q.comp f = q.comp g) (hpow : ∀ a, g a ∈ Subgroup.zpowers (f a)) :
    f = g := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := H)
  have huord : orderOf u = Nat.card H := orderOf_eq_card_of_forall_mem_zpowers hu
  obtain ⟨a₀, ha₀⟩ := hq u
  change q (f a₀) = u at ha₀
  have hcomp (a : A) : q (f a) = q (g a) := DFunLike.congr_fun hcompat a
  -- In the generator coset, the quotient determines the exponent of each value.
  have hagree (a : A) (ha : q (f a) = u) : f a = g a := by
    have h := hpow a
    change g a ∈ (Subgroup.zpowers (f a) : Set D) at h
    rw [← powers_eq_zpowers] at h
    obtain ⟨j, hj⟩ := h
    change f a ^ j = g a at hj
    have he : u ^ j = u ^ 1 := by
      rw [pow_one, ← ha, ← map_pow, hj, hcomp]
    have hd : orderOf (f a) ∣ orderOf u := by rw [huord]; exact hord (f a)
    have hm : j ≡ 1 [MOD orderOf (f a)] := Nat.ModEq.of_dvd hd (pow_eq_pow_iff_modEq.mp he)
    calc
      f a = (f a) ^ 1 := (pow_one _).symm
      _ = (f a) ^ j := pow_eq_pow_iff_modEq.mpr hm.symm
      _ = g a := hj
  have ha₀' := hagree a₀ ha₀
  apply MonoidHom.ext
  intro a
  have h := hu (q (f a))
  change q (f a) ∈ (Subgroup.zpowers u : Set H) at h
  rw [← powers_eq_zpowers] at h
  obtain ⟨k, hk⟩ := h
  change u ^ k = q (f a) at hk
  let b := a * (a₀ ^ k)⁻¹ * a₀
  have hb : q (f b) = u := by
    simp only [b, map_mul, map_inv, map_pow, ha₀, ← hk, mul_inv_cancel, one_mul]
  have he := hagree b hb
  simp only [b, map_mul, map_inv, map_pow, ← ha₀'] at he
  exact mul_right_cancel (mul_right_cancel he)

theorem monoidHom_eq_of_cyclic_quotient_of_characters
    {A D H : Type*} [Group A] [CommGroup D] [Group H] [Finite D] [Finite H] [IsCyclic H]
    (f g : A →* D) (q : D →* H) (hq : Function.Surjective (q.comp f))
    (hord : ∀ d : D, orderOf d ∣ Nat.card H) (hcompat : q.comp f = q.comp g)
    (hchar : ∀ (χ : Additive D →+ QZ) (a : A),
      χ (Additive.ofMul (f a)) = 0 → χ (Additive.ofMul (g a)) = 0) :
    f = g := by
  apply monoidHom_eq_of_cyclic_quotient f g q hq hord hcompat
  intro a
  have h := (QZ.mem_iff_character_vanishes
    (AddSubgroup.zmultiples (Additive.ofMul (f a))) (Additive.ofMul (g a))).2 (fun χ hχ => by
      apply hchar χ a
      exact hχ (AddSubgroup.mem_zmultiples_iff.2 ⟨1, one_zsmul _⟩))
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  exact Subgroup.mem_zpowers_iff.2 ⟨k, congrArg Additive.toMul hk⟩

end GlobalTheory.Reciprocity
