import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionUniformizerRatio
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalizedLocalValuation

/-! A global element of valuation one has normalized order one in its completion. -/

namespace GlobalTheory.CompanionTheory.Completion

open NumberField IsDedekindDomain ValuativeRel GroundTheory.LocalField
open scoped WithZero GlobalTheory.CompanionTheory.LocalField

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem ord_algebraMap_eq_one (a : 𝓞 F) (ha : a ∈ v.asIdeal) (ha' : a ∉ v.asIdeal ^ 2) :
    ord (algebraMap F (v.adicCompletion F) (a : F)) = 1 := by
  let K := v.adicCompletion F
  let x := algebraMap F K (a : F)
  have hx := GlobalTheory.CompanionTheory.LocalField.valued_uniformizer v a ha ha'
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  let w : Valuation K ℤᵐ⁰ := Valued.v
  have hw := GlobalTheory.CompanionTheory.LocalField.completionValuation_equiv v
  have hxlt : valuation K x < 1 := hw.lt_one_iff_lt_one.1 (hx ▸ hlt)
  let p : 𝒪[K] := ⟨x, hxlt.le⟩
  have hnu (u : 𝒪[K]) (hu : ¬ IsUnit u) : w (u : K) < 1 := by
    apply hw.lt_one_iff_lt_one.2
    exact lt_of_le_of_ne u.2 (fun h =>
      hu ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.2 h))
  have hlog {z : ℤᵐ⁰} (hz : z ≠ 0) (hz1 : z < 1) : WithZero.log z ≤ -1 := by
    rw [← WithZero.exp_log hz, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hz1
    omega
  have hp : Irreducible p := by
    refine ⟨?_, fun u z e => ?_⟩
    · exact fun h => hxlt.ne
        ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.1 h)
    · by_contra! h
      have hmul : w (u : K) * w (z : K) = WithZero.exp (-1 : ℤ) := by
        rw [← map_mul, ← show x = (u : K) * (z : K) from congrArg (fun b : 𝒪[K] => (b : K)) e]
        exact hx
      have hu0 : w (u : K) ≠ 0 := left_ne_zero_of_mul (hmul.trans_ne WithZero.exp_ne_zero)
      have hz0 : w (z : K) ≠ 0 := right_ne_zero_of_mul (hmul.trans_ne WithZero.exp_ne_zero)
      have hu := hlog hu0 (hnu u h.1)
      have hz := hlog hz0 (hnu z h.2)
      have hl := congrArg WithZero.log hmul
      rw [WithZero.log_mul hu0 hz0, WithZero.log_exp] at hl
      omega
  exact ord_uniformizer hp

end GlobalTheory.CompanionTheory.Completion

#print axioms GlobalTheory.CompanionTheory.Completion.ord_algebraMap_eq_one
