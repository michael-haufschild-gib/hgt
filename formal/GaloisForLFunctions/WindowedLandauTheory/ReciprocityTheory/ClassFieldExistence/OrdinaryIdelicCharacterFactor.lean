import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.OrdinaryClassGroupReciprocity
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FixedFieldIdelicKernel

/-! A finite Artin character of a totally complex field that kills
finite local units descends to the ordinary ideal class group.
At the modulus primes, a finite product of local units makes an
idele congruent to one. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal GaloisForLFunctions.HeckeLFunctions
open scoped NumberField

namespace GlobalTheory.Reciprocity

open IdeleGroup IdeleRay

variable {K L D : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] [CommGroup D]
    (f : IdeleGroup K →* Gal(L/K)) (hf : IsFiniteIdelicArtin f) (β : Gal(L/K) →* D)
    (hunit : ∀ (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ),
      u ∈ unitsLevel v 0 → β (f (finiteEmbedding v u)) = 1)

include hf hunit in
private theorem finiteArtinCharacter_eq_one_of_ord_zero (x : IdeleGroup K)
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), ord v x = 0) : β (f x) = 1 := by
  classical
  obtain ⟨m, _, hm⟩ := hf
  let S := (finite_primes_dvd m).toFinset
  let u (v : HeightOneSpectrum (𝓞 K)) := finiteEmbedding v (finiteProj v x)
  let y := ∏ v ∈ S, u v
  have hdiv_u (v : HeightOneSpectrum (𝓞 K)) : toFractionalIdeal (u v) = 1 := by
    apply toFractionalIdeal_eq_iff.mpr
    intro w
    simp only [Units.val_one, count_one]
    by_cases hw : w = v
    · subst w
      rw [show u v = finiteEmbedding v (finiteProj v x) from rfl, ord_finiteEmbedding_self]
      change ord v x = 0
      exact hx v
    · exact ord_finiteEmbedding_of_ne hw (finiteProj v x)
  have hdiv_y : toFractionalIdeal y = 1 := by
    simp only [y, map_prod, hdiv_u, Finset.prod_const_one]
  have hdiv_x : toFractionalIdeal x = 1 := by
    apply toFractionalIdeal_eq_iff.mpr
    intro v
    simpa only [Units.val_one, count_one] using hx v
  have hy : (β.comp f) y = 1 := by
    rw [show y = _ from rfl, map_prod]
    apply Finset.prod_eq_one
    intro v _
    apply hunit
    rw [unitsLevel_zero, Submonoid.mem_units_iff, ← map_inv, coe_finiteProj, coe_finiteProj]
    exact (ord_eq_zero_iff v x).mp (hx v)
  have hray : y⁻¹ * x ∈ idelesOneMod m := by
    apply (mem_idelesOneMod m).mpr
    refine ⟨?_, fun w _ => (InfinitePlace.not_isReal_iff_isComplex.mpr
        (IsTotallyComplex.isComplex w.val) w.2).elim⟩
    intro v hv
    have hvS : v ∈ S := (finite_primes_dvd m).mem_toFinset.mpr hv
    have he : finiteProj v y = finiteProj v x := by
      unfold y
      rw [map_prod, Finset.prod_eq_single v]
      · exact finiteProj_finiteEmbedding v (finiteProj v x)
      · exact fun w _ h => finiteProj_finiteEmbedding_of_ne h.symm (finiteProj w x)
      · exact fun h => (h hvS).elim
    rw [map_mul, map_inv, he, inv_mul_cancel]
    exact one_mem _
  have hdiv : toFractionalIdeal (y⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, hdiv_y, hdiv_x, inv_one, one_mul]
  have h := congrArg β (hm ⟨y⁻¹ * x, hray⟩)
  change (β.comp f) (y⁻¹ * x) = _ at h
  rw [map_mul, map_inv, hy, inv_one, one_mul] at h
  rw [hdiv, map_one, map_one] at h
  exact h

include hf hunit in
theorem exists_classGroupFactor_of_trivial_local_units
    (hd : ∀ x : Kˣ, f (diagonal K x) = 1) :
    ∃ τ : ClassGroup (𝓞 K) →* D, τ.comp (toOrdinaryClassGroup K) = β.comp f := by
  have hk : (toOrdinaryClassGroup K).ker ≤ (β.comp f).ker := by
    intro y hy
    have hy' : toOrdinaryClassGroup K y = 1 := hy
    obtain ⟨x, hx⟩ := (toOrdinaryClassGroup_eq_one_iff K).mp hy'
    have hOrd (v : HeightOneSpectrum (𝓞 K)) : ord v ((diagonal K x)⁻¹ * y) = 0 := by
      have he : toFractionalIdeal ((diagonal K x)⁻¹ * y) = 1 := by
        rw [map_mul, map_inv, toFractionalIdeal_diagonal, hx, inv_mul_cancel]
      rw [← count_toFractionalIdeal, he, Units.val_one, count_one]
    have h := finiteArtinCharacter_eq_one_of_ord_zero f hf β hunit _ hOrd
    rw [map_mul, map_inv, hd, inv_one, one_mul] at h
    exact h
  let p := toOrdinaryClassGroup K
  let hsurj := toOrdinaryClassGroup_surjective K
  exact ⟨p.liftOfSurjective hsurj ⟨β.comp f, hk⟩,
    p.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hsurj) ⟨β.comp f, hk⟩⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_classGroupFactor_of_trivial_local_units
