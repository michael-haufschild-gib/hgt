import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateTwists
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Polynomial relations for a complex primitive root transfer through its
cyclotomic minimal polynomial to roots in any coefficient ring. -/

noncomputable section

open Polynomial

namespace GlobalTheory.EtC

variable {q : ℕ} [NeZero q] {A : Type} [CommRing A]

private def complexPrimitive (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

private theorem complexPrimitive_isPrimitive (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (complexPrimitive q) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

private theorem aeval_cyclotomic {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (cyclotomic n ℤ) = eval x (cyclotomic n R) := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]

private theorem Prim.transfer (z : Prim q A) (P : ℤ[X])
    (hP : aeval (complexPrimitive q) P = 0) : aeval z.val P = 0 := by
  have h := complexPrimitive_isPrimitive q
  have hmin := cyclotomic_eq_minpoly h (NeZero.pos q)
  have hd : cyclotomic q ℤ ∣ P :=
    hmin ▸ minpoly.isIntegrallyClosed_dvd (h.isIntegral (NeZero.pos q)) hP
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, z.prop.2, zero_mul]

theorem Prim.pow_eq_one (z : Prim q A) : z.val ^ q = 1 := by
  have he := z.transfer (X ^ q - 1) (by
    rw [map_sub, aeval_X_pow, map_one, (complexPrimitive_isPrimitive q).pow_eq_one, sub_self])
  rw [map_sub, aeval_X_pow, map_one, sub_eq_zero] at he
  exact he

def Prim.powDivisor {r : ℕ} (h : r ∣ q) (z : Prim q A) : Prim r A :=
  ⟨z.val ^ (q / r), by
    have hr : r ≠ 0 := fun e => NeZero.ne q (Nat.eq_zero_of_zero_dvd (e ▸ h))
    have hk : q / r ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) h) (Nat.pos_of_ne_zero hr)).ne'
    constructor
    · obtain ⟨a, ha⟩ := h
      have hu : IsUnit ((r : A) * a) := by rw [← Nat.cast_mul, ← ha]; exact z.prop.1
      exact isUnit_of_mul_isUnit_left hu
    · rw [← aeval_X_pow (R := ℤ), ← aeval_comp]
      apply z.transfer
      rw [aeval_comp, aeval_X_pow, aeval_cyclotomic]
      have hp := (complexPrimitive_isPrimitive q).pow_of_dvd hk (Nat.div_dvd_of_dvd h)
      rw [Nat.div_div_self h (NeZero.ne q)] at hp
      exact hp.isRoot_cyclotomic (Nat.pos_of_ne_zero hr)⟩

theorem Prim.powDivisor_map {B : Type} [CommRing B] {r : ℕ}
    (h : r ∣ q) (z : Prim q A) (f : A →+* B) :
    (z.powDivisor h).map f = (z.map f).powDivisor h :=
  Subtype.ext (map_pow f _ _)

private lemma transfer2 {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (F : (ℤ[X])[X])
    (hF : F.map (aeval (complexPrimitive q)).toRingHom = 0) : F.map (aeval ζ.1).toRingHom = 0 := by
  ext k
  rw [coeff_map, coeff_zero]
  apply ζ.transfer
  have := congrArg (fun G => coeff G k) hF
  simpa [coeff_map] using this

private lemma primRoots_eq (q : ℕ) [NeZero q] :
    primitiveRoots q ℂ = ((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => complexPrimitive q ^ a) := by
  have hμ := complexPrimitive_isPrimitive q
  ext z
  rw [mem_primitiveRoots (NeZero.pos q), Finset.mem_image]
  constructor
  · intro hz
    obtain ⟨i, hi, rfl⟩ := hμ.eq_pow_of_pow_eq_one hz.pow_eq_one
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, (hμ.pow_iff_coprime (NeZero.pos q) i).1 hz⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact hμ.pow_of_coprime a (Finset.mem_filter.1 ha).2

lemma injOn (q : ℕ) [NeZero q] (s : Finset ℕ) (hs : s ⊆ Finset.range q) :
    Set.InjOn (fun a => complexPrimitive q ^ a) s := by
  intro i hi j hj h
  exact (complexPrimitive_isPrimitive q).pow_inj (Finset.mem_range.1 (hs hi)) (Finset.mem_range.1 (hs hj)) h

private lemma C_prod_coprime (q : ℕ) [NeZero q] :
    ∏ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (X - C (complexPrimitive q ^ a)) = cyclotomic q ℂ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (complexPrimitive_isPrimitive q), primRoots_eq,
    Finset.prod_image (injOn q _ (Finset.filter_subset _ _))]

theorem Prim.cyclotomic_eq_prod_powers (ζ : Prim q A) :
    ∏ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (X - C (ζ.1 ^ a)) = cyclotomic q A := by
  have h := transfer2 ζ (∏ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (X - C X ^ a)
      - cyclotomic q (ℤ[X])) (by
    simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_pow, map_X, map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X, Polynomial.map_one, map_cyclotomic]
    simp only [← C_pow]; rw [C_prod_coprime, sub_self])
  simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_pow, map_X, map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X, Polynomial.map_one, map_cyclotomic] at h
  simpa only [← C_pow, sub_eq_zero] using h

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.Prim.powDivisor
