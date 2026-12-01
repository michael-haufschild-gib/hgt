import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Statement
import GaloisForLFunctions.HTGeometry.ValuationSubringInertiaDictionary

/-! Every nontrivial valuation ring of an algebraic closure has a
finite place as its centre. The condition that a rational prime has
valuation less than one is independent of the number-field stage. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal IsLocalRing
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology
open GaloisForLFunctions.HTGeometry.ValuationInertia

namespace UpperTheory.V.LDataCardLeFinrank

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

theorem exists_placeOver_of_ne_top [IsAlgClosure F Ω] (A : ValuationSubring Ω) (hA : A ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 F), IsPlaceOver A v := by
  let v := A.valuation.comap (algebraMap F Ω)
  let V := v.valuationSubring
  have hV : V ≠ ⊤ := by
    intro ht
    apply hA
    have hf (x : F) : algebraMap F Ω x ∈ A := by
      have hx : x ∈ V := by rw [ht]; exact ValuationSubring.mem_top x
      exact (A.valuation_le_one_iff _).mp hx
    let f : F →+* A := (algebraMap F Ω).codRestrict A hf
    have he : (algebraMap A Ω).comp f = algebraMap F Ω := rfl
    rw [eq_top_iff]
    intro z _
    have hz : IsIntegral A z := by
      obtain ⟨p, hp, hroots⟩ := Algebra.IsIntegral.isIntegral (R := F) z
      refine ⟨p.map f, hp.map f, ?_⟩
      rw [Polynomial.eval₂_map, he]
      exact hroots
    obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := Ω)).mp hz
    exact x.property
  have hO (x : 𝓞 F) : algebraMap (𝓞 F) F x ∈ V :=
    (A.valuation_le_one_iff _).mpr (mem_of_isIntegral_int A x.isIntegral_coe.algebraMap)
  refine ⟨centerHeightOne V hO hV, fun x => ?_⟩
  exact (Valuation.mem_maximalIdeal_iff (v := v)
    (a := toValuationSubring V hO x)).symm

private theorem eq_zero_of_valuation_lt_one_of_top {A : ValuationSubring Ω} (hA : A = ⊤)
    {x : Ω} (hx : A.valuation x < 1) : x = 0 := by
  rcases ((valuation_lt_one_iff' A x).mp hx).2 with h | h
  · exact h
  · exact (h (hA ▸ ValuationSubring.mem_top x⁻¹)).elim

theorem inertia_eq_bot_of_valuationRing_top {A : ValuationSubring Ω} (hA : A = ⊤) :
    Ine (F := F) A = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  ext z
  have hz : A.valuation z ≤ 1 := (A.valuation_le_one_iff _).mpr (hA ▸ ValuationSubring.mem_top z)
  simpa only [sub_eq_zero, AlgEquiv.one_apply] using
    eq_zero_of_valuation_lt_one_of_top hA (hσ.2 z hz)

theorem not_valuation_prime_lt_one_of_top [CharZero Ω] {A : ValuationSubring Ω} (hA : A = ⊤)
    (l : ℕ) [Fact l.Prime] : ¬ A.valuation (l : Ω) < 1 := by
  intro hl
  exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
    (eq_zero_of_valuation_lt_one_of_top hA hl)

theorem valuation_prime_lt_one_iff_above {v : HeightOneSpectrum (𝓞 F)}
    {A : ValuationSubring Ω} (hA : IsPlaceOver A v) (l : ℕ) :
    A.valuation (l : Ω) < 1 ↔ v ∈ Above F l := by
  simpa only [map_natCast, Above, Set.mem_setOf_eq] using hA (l : 𝓞 F)

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.exists_placeOver_of_ne_top
