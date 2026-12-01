import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.IntegerQuotientCardinality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalTateDualityK

/-! The integer quotients of a finite p-adic field have size determined by its degree. -/

namespace GroundTheory.LocalField

open ValuativeRel WithZero

theorem isValuativeTopology_of_valued {R : Type*} [CommRing R] [ValuativeRel R]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀]
    [(Valued.v : Valuation R Γ₀).Compatible] : IsValuativeTopology R :=
  IsValuativeTopology.of_mem_nhds_zero_iff_vle (Valued.v : Valuation R Γ₀) fun {s} => by
    simpa using (Valued.hasBasis_nhds_zero R Γ₀).mem_iff (t := s)

namespace Padic

variable (p : ℕ) [hp : Fact p.Prime]

theorem mulValuation_le_iff_norm_le (x y : ℚ_[p]) :
    Padic.mulValuation x ≤ Padic.mulValuation y ↔ ‖x‖ ≤ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hx, hy]
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)]
  simp [hx, hy, -exp_neg]

instance isValuativeTopology : IsValuativeTopology ℚ_[p] :=
  letI : Valued ℚ_[p] NNReal := NormedField.toValued
  haveI : (Valued.v : Valuation ℚ_[p] NNReal).Compatible := ⟨fun x y => by
    rw [Valuation.Compatible.vle_iff_le (v := Padic.mulValuation) x y,
      mulValuation_le_iff_norm_le]
    rfl⟩
  isValuativeTopology_of_valued

instance isNonarchimedeanLocalField : IsNonarchimedeanLocalField ℚ_[p] where
  toIsValuativeTopology := inferInstance
  toLocallyCompactSpace := inferInstance
  toIsNontrivial := inferInstance

end Padic

end GroundTheory.LocalField

open GroundTheory.ProfCoh ValuativeRel
open WindowedLandauTheory.ConjugateSelfDual

namespace CompanionTheory.LocalTateOrthogonality.Gcoh

theorem integer_padic_eq (p : ℕ) [Fact p.Prime] : 𝒪[ℚ_[p]] = PadicInt.subring p := by
  ext x
  change valuation ℚ_[p] x ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← (valuation ℚ_[p]).map_one, ← Valuation.Compatible.vle_iff_le,
    Valuation.Compatible.vle_iff_le (v := Padic.mulValuation),
    GroundTheory.LocalField.Padic.mulValuation_le_iff_norm_le, norm_one]

theorem card_quotient_padic (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Nat.card (𝒪[ℚ_[p]] ⧸ Ideal.span {((p ^ m : ℕ) : 𝒪[ℚ_[p]])}) = p ^ m := by
  let e : 𝒪[ℚ_[p]] ≃+* ℤ_[p] := RingEquiv.subringCongr (integer_padic_eq p)
  have h1 : Ideal.span {((p ^ m : ℕ) : ℤ_[p])} =
      (Ideal.span {((p ^ m : ℕ) : 𝒪[ℚ_[p]])}).map (e : 𝒪[ℚ_[p]] →+* ℤ_[p]) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Nat.card_congr (Ideal.quotientEquiv _ _ e h1).toEquiv, Nat.cast_pow,
    ← PadicInt.ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (PadicInt.toZModPow m))).toEquiv, Nat.card_zmod]

theorem isSepClosure_padic (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) :
    IsSepClosure ↥K (PadicAlgCl l) :=
  ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable ℚ_[l] K _⟩

theorem padicIntermediateField_local_field_data
    (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    (hK : FiniteDimensional ℚ_[l] K) :
    IsSepClosure ↥K (PadicAlgCl l) ∧
      ∃ (_ : ValuativeRel ↥K) (t : TopologicalSpace ↥K), @IsNonarchimedeanLocalField ↥K _ _ t ∧
        ∀ m : ℕ, Nat.card (𝒪[↥K] ⧸ Ideal.span {((l ^ m : ℕ) : 𝒪[↥K])}) =
          (l ^ m) ^ Module.finrank ℚ_[l] ↥K := by
  refine ⟨isSepClosure_padic l K, ?_⟩
  obtain ⟨v, t, h1, h2⟩ :=
    GroundTheory.LocalField.exists_isNonarchimedeanLocalField_valuativeExtension ℚ_[l] K
  refine ⟨v, t, h1, fun m => ?_⟩
  rw [@card_quotient_span_natCast_finiteExtension ℚ_[l] K _ _ _ _ _ v t h1 _ h2 hK,
    card_quotient_padic]

end CompanionTheory.LocalTateOrthogonality.Gcoh

#print axioms CompanionTheory.LocalTateOrthogonality.Gcoh.padicIntermediateField_local_field_data
