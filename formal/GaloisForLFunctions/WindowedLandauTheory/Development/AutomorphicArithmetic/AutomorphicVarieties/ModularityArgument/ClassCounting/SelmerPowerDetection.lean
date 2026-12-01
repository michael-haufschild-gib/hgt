import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerPowerDetectionStatements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.FrobeniusPowerResidue
import Mathlib.FieldTheory.Normal.Closure

/-! Degree-one Frobenius detects whether locally represented powers have a root in the base field. -/

noncomputable section

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open IntermediateField LateralTheory.Q.SDetectCut UpperTheory.V.ZK

theorem UpperTheory.V.ZK.sDetect : SDetect := by
  intro L F _ _ _ _ _ l ν hl ζ hζ β b hb H
  have hq0 : l ^ ν ≠ 0 := pow_ne_zero _ hl.ne_zero
  generalize l ^ ν = q at *
  let Ω := AlgebraicClosure F
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (β : F)) (Nat.pos_of_ne_zero hq0)
  have hS : {v : HeightOneSpectrum (𝓞 F) | b * (q : 𝓞 F) ∈ v.asIdeal}.Finite := by
    simp_rw [← Ideal.dvd_span_singleton]
    exact Ideal.finite_factors (by simp [hb, hq0])
  have : IsGalois F Ω := {}
  let A := F⟮x⟯
  letI : FiniteDimensional F A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let E := normalClosure F A Ω
  letI : FiniteDimensional F E := normalClosure.is_finiteDimensional F A Ω
  letI : IsGalois F E := IsGalois.normalClosure F A Ω
  have hxE : x ∈ E := IntermediateField.le_normalClosure A
    (IntermediateField.mem_adjoin_simple_self F x)
  have hfix : ∀ g : Ω ≃ₐ[F] Ω, g x = x := by
    intro g
    obtain ⟨v, hv, hp₀, B, hB, σ, hσ, hcoset⟩ :=
      GlobalTheory.DegreeOneFrobenius.exists_frobenius_in_coset F Ω E g _ hS
    have hgx : g x ∈ E := by
      have heq : ((g.restrictNormal E ⟨x, hxE⟩ : E) : Ω) = g x :=
        AlgEquiv.restrictNormal_commutes g E ⟨x, hxE⟩
      rw [← heq]
      exact (g.restrictNormal E ⟨x, hxE⟩).2
    have he := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hcoset (g x) hgx
    have hσV : σ x = g x := by
      change σ (g.symm (g x)) = g x at he
      rwa [AlgEquiv.symm_apply_apply] at he
    have hp : (Nat.card (𝓞 F ⧸ v.asIdeal)).Prime := by
      simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hp₀
    have := v.isMaximal
    obtain ⟨s, a, b', hb', hab, hr⟩ := H v (fun h => hv (Ideal.mul_mem_right _ _ h)) (surj_of_prime _ hp)
    let := Ideal.Quotient.field v.asIdeal
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : 𝓞 F ⧸ v.asIdeal)
    rw [← hσV]
    refine frob_fix hB hp.ne_zero hσ hq0 (fun h => hv (Ideal.mul_mem_left _ _ h))
      (IsPrimitiveRoot.coe_units_iff.2 hζ) hx (a := a) (b := b') (t := t)
      (fun h => hb' (Ideal.Quotient.eq_zero_iff_mem.2 h))
      (fun h => s.ne_zero (ht ▸ Ideal.Quotient.eq_zero_iff_mem.2 h)) hab ?_
    rw [← Ideal.Quotient.eq, map_mul, map_pow, ht, hr, Units.val_pow_eq_pow_val]
  obtain ⟨δ, hδ⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 hfix
  have hd : (β : F) = δ ^ q := (algebraMap F Ω).injective (by rw [map_pow, hδ, hx])
  have h0 : δ ≠ 0 := by
    rintro rfl
    exact β.ne_zero (by rw [hd, zero_pow hq0])
  exact ⟨Units.mk0 δ h0, Units.ext (by simpa using hd)⟩

#print axioms UpperTheory.V.ZK.sDetect

end
