import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.ClassGroupEquivIdeal
import Mathlib.NumberTheory.NumberField.Basic

/-! Equal products with the conjugate ideal give equal classes
modulo the image of one minus conjugation. Each prime factor
can be matched in the other ideal or in its conjugate. -/

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace UpperTheory.V.FW

private theorem quotient_mem_of_norm_eq_involution
    {M C : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M] [Subsingleton Mˣ]
    [CommGroup C] (σ : M ≃* M) (hσ : ∀ x, σ (σ x) = x) (H : Subgroup C) (f : M → C)
    (hf : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a * f b)
    (hH : ∀ a, a ≠ 0 → f a / f (σ a) ∈ H) (I : M) :
    I ≠ 0 → ∀ J : M, J ≠ 0 → I * σ I = J * σ J → f I / f J ∈ H := by
  have h0 : σ 0 = 0 := by
    have h := map_mul σ 0 (σ.symm 0)
    rwa [zero_mul, MulEquiv.apply_symm_apply, mul_zero] at h
  have hne (x : M) (hx : x ≠ 0) : σ x ≠ 0 := fun he => hx (σ.injective (he.trans h0.symm))
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun I =>
    I ≠ 0 → ∀ J : M, J ≠ 0 → I * σ I = J * σ J → f I / f J ∈ H) I ?_ ?_ ?_
  · intro h
    exact (h rfl).elim
  · intro x hx _ J _ hxJ
    obtain rfl := isUnit_iff_eq_one.mp hx
    rw [map_one, mul_one] at hxJ
    obtain rfl := isUnit_iff_eq_one.mp (Units.mkOfMulEqOne J (σ J) hxJ.symm).isUnit
    rw [div_self']
    exact H.one_mem
  · intro a p ha hp ih _ J hJ hE
    have hp₀ := hp.ne_zero
    have hsp₀ := hne p hp₀
    have hd : p ∣ J * σ J := hE ▸ dvd_mul_of_dvd_left (dvd_mul_right p a) _
    rw [map_mul] at hE
    rcases hp.dvd_or_dvd hd with ⟨J₀, rfl⟩ | ⟨K₀, hK⟩
    · have hJ₀ : J₀ ≠ 0 := right_ne_zero_of_mul hJ
      rw [map_mul] at hE
      have h : (p * σ p) * (a * σ a) = (p * σ p) * (J₀ * σ J₀) := by
        simpa only [mul_comm, mul_assoc, mul_left_comm] using hE
      rw [hf p a hp₀ ha, hf p J₀ hp₀ hJ₀, mul_div_mul_left_eq_div]
      exact ih ha J₀ hJ₀ (mul_left_cancel₀ (mul_ne_zero hp₀ hsp₀) h)
    · have hsJ := hne J hJ
      rw [hK] at hsJ
      have hK₀ : K₀ ≠ 0 := right_ne_zero_of_mul hsJ
      have hJ' : J = σ p * σ K₀ := by rw [← hσ J, hK, map_mul]
      rw [hK, hJ'] at hE
      have h : (p * σ p) * (a * σ a) = (p * σ p) * (K₀ * σ K₀) := by
        simpa only [mul_comm, mul_assoc, mul_left_comm] using hE
      have key := H.mul_mem (hH p hp₀)
        (H.mul_mem (ih ha K₀ hK₀ (mul_left_cancel₀ (mul_ne_zero hp₀ hsp₀) h)) (hH K₀ hK₀))
      rw [div_mul_div_cancel, div_mul_div_comm] at key
      rw [hJ', hf p a hp₀ ha, hf (σ p) (σ K₀) hsp₀ (hne K₀ hK₀)]
      exact key

theorem classGroup_div_mem_of_mul_conj_eq {K : Type*} [Field K] [NumberField K]
    (τ : K ≃+* K) (I J : (Ideal (𝓞 K))⁰) (hτ : ∀ x, τ (τ x) = x)
    (hIJ : I * ClassGroup.mapNonzeroIdeal (RingOfIntegers.mapRingEquiv τ) I =
      J * ClassGroup.mapNonzeroIdeal (RingOfIntegers.mapRingEquiv τ) J) :
    ClassGroup.mk0 I / ClassGroup.mk0 J ∈
      (MonoidHom.id _ / (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv τ)).toMonoidHom).range := by
  classical
  let u := RingOfIntegers.mapRingEquiv τ
  have hu : (u.toRingHom.comp u.toRingHom) = RingHom.id (𝓞 K) :=
    RingHom.ext fun x => RingOfIntegers.ext (hτ x)
  have hmap (a : Ideal (𝓞 K)) : Ideal.map u (Ideal.map u a) = a := by
    change Ideal.map u.toRingHom (Ideal.map u.toRingHom a) = a
    rw [Ideal.map_map, hu, Ideal.map_id]
  let σ : Ideal (𝓞 K) ≃* Ideal (𝓞 K) :=
    { toFun := Ideal.map u
      invFun := Ideal.map u
      left_inv := hmap
      right_inv := hmap
      map_mul' := Ideal.map_mul u }
  let f (a : Ideal (𝓞 K)) :=
    if h : a ∈ (Ideal (𝓞 K))⁰ then ClassGroup.mk0 ⟨a, h⟩ else 1
  have hfa (a : Ideal (𝓞 K)) (h : a ∈ (Ideal (𝓞 K))⁰) : f a = ClassGroup.mk0 ⟨a, h⟩ := dif_pos h
  have hf (a b : Ideal (𝓞 K)) (ha : a ≠ 0) (hb : b ≠ 0) : f (a * b) = f a * f b := by
    have ha' := mem_nonZeroDivisors_of_ne_zero ha
    have hb' := mem_nonZeroDivisors_of_ne_zero hb
    rw [hfa a ha', hfa b hb', hfa (a * b) (Submonoid.mul_mem _ ha' hb'), ← map_mul]
    rfl
  let H := (MonoidHom.id _ / (ClassGroup.mulEquiv u).toMonoidHom).range
  have hh (a : Ideal (𝓞 K)) (ha : a ≠ 0) : f a / f (σ a) ∈ H := by
    let b : (Ideal (𝓞 K))⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
    let c := ClassGroup.mapNonzeroIdeal u b
    rw [hfa a b.2, hfa (σ a) c.2]
    refine ⟨ClassGroup.mk0 b, ?_⟩
    change ClassGroup.mk0 b / ClassGroup.mulEquiv u (ClassGroup.mk0 b) = _
    rw [ClassGroup.mulEquiv_mk0]
    rfl
  have he := quotient_mem_of_norm_eq_involution σ hmap H f hf hh I.val
    (nonZeroDivisors.coe_ne_zero I) J.val (nonZeroDivisors.coe_ne_zero J) (congrArg Subtype.val hIJ)
  simpa only [hfa _ I.2, hfa _ J.2] using he

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.classGroup_div_mem_of_mul_conj_eq
