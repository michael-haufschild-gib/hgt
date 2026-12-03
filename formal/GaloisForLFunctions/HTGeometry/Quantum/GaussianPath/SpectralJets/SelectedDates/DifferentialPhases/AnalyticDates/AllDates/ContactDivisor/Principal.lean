import GaloisForLFunctions.HTGeometry.PolynomialGaussAscent
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # The unique phase equation at a point of algebraic corank one -/

open MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
noncomputable section

private theorem split_read {K J L : Type*} [Field K] [Field L] [Algebra K L]
    (z : Option J → L) :
    (Polynomial.eval₂RingHom (aeval (fun j => z (some j))).toRingHom (z none)).comp
      (optionEquivLeft K J).toRingHom = (aeval z).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change Polynomial.eval₂ _ _ (optionEquivLeft K J (C r))=aeval z (C r)
    rw [optionEquivLeft_C,Polynomial.eval₂_C,aeval_C]
    exact aeval_C _ _
  · rintro (_|j)
    · change Polynomial.eval₂ _ _ (optionEquivLeft K J (X none))=aeval z (X none)
      rw [optionEquivLeft_X_none,Polynomial.eval₂_X,aeval_X]
    · change Polynomial.eval₂ _ _ (optionEquivLeft K J (X (some j)))=aeval z (X (some j))
      rw [optionEquivLeft_X_some,Polynomial.eval₂_C,aeval_X]
      exact aeval_X _ _

private theorem positive_degree {A L : Type*} [CommRing A] [Field L] (g : A →+* L)
    (hg : Function.Injective g) (y : L) {p : Polynomial A} (hp : p≠0)
    (hz : p.eval₂ g y=0) : 0<p.natDegree := by
  by_contra! h
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hv : g (p.coeff 0)=0 := by rwa [hc,Polynomial.eval₂_C] at hz
  exact hp (hc.trans (by rw [show p.coeff 0=0 from hg (hv.trans (map_zero g).symm),map_zero]))

private theorem univariate_dvd {A L : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field L] (g : A →+* L) (hg : Function.Injective g)
    (y : L) {p q : Polynomial A} (hp : Irreducible p)
    (h₀ : p.eval₂ g y=0) (h₁ : q.eval₂ g y=0) : p ∣ q := by
  classical
  let F := FractionRing A
  let inc := algebraMap A F
  let emb : F →+* L := IsFractionRing.lift hg
  have hemb : emb.comp inc=g := RingHom.ext fun _ => IsFractionRing.lift_algebraMap hg _
  let read := Polynomial.eval₂RingHom emb y
  have zero (a : Polynomial A) (ha : a.eval₂ g y=0) : read (a.map inc)=0 := by
    change Polynomial.eval₂ emb y (a.map inc)=0
    rw [Polynomial.eval₂_map,hemb,ha]
  letI : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  have hprim := isPrimitive_of_irreducible hp (positive_degree g hg y hp.ne_zero h₀)
  have irr := GaloisForLFunctions.Polynomial.IsPrimitive.irreducible_fraction_map (K:=F) hprim hp
  apply GaloisForLFunctions.Polynomial.IsPrimitive.dvd_of_fraction_map_dvd hprim hp.ne_zero (K:=F)
  apply irr.dvd_iff_not_isCoprime.mpr
  rintro ⟨u,v,h⟩
  have hh := congrArg read h
  rw [map_add,map_mul,map_mul,zero p h₀,zero q h₁,mul_zero,mul_zero,add_zero,map_one] at hh
  exact zero_ne_one hh

/-- Over independent coordinates, any irreducible relation involving the
remaining coordinate divides every equation through the point. -/
theorem relation_dvd {K J L : Type*} [Field K] [Field L] [Algebra K L] (z : Option J → L)
    (hi : AlgebraicIndependent K (fun j => z (some j)))
    {p q : MvPolynomial (Option J) K} (hp : Irreducible p)
    (h₀ : aeval z p=0) (h₁ : aeval z q=0) : p ∣ q := by
  classical
  let e := optionEquivLeft K J
  let g := (aeval (fun j => z (some j)) : MvPolynomial J K →ₐ[K] L).toRingHom
  have read (a : MvPolynomial (Option J) K) : (e a).eval₂ g (z none)=aeval z a :=
    RingHom.congr_fun (split_read z) a
  have hirr : Irreducible (e p) := hp.map e
  obtain ⟨r,hr⟩ := univariate_dvd g hi (z none) hirr ((read p).trans h₀) ((read q).trans h₁)
  exact ⟨e.symm r,e.injective (by simpa only [map_mul,AlgEquiv.apply_symm_apply] using hr)⟩

end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
