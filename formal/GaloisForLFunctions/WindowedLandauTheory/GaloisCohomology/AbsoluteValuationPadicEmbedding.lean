import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalTameInertiaGenerator
import Mathlib.NumberTheory.Padics.Complex

/-! An absolute valuation above a rational prime is induced by an embedding into the p-adic algebraic closure. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.PlaceBridge

variable {l : ℕ} [Fact l.Prime]

theorem norm_l_lt_one : ‖(l : PadicAlgCl l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem exists_embedding (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (hw : ((l : ℕ) : 𝓞 E) ∈ w.asIdeal) (hA : IsPlaceOver A w) :
    ∃ j : Ω →+* PadicAlgCl l, ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  letI : IsScalarTower ℚ E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ E Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  let j0 : Ω →ₐ[ℚ] PadicAlgCl l := IsAlgClosed.lift
  let A0 : ValuationSubring Ω := (Valued.v (R := PadicAlgCl l)).valuationSubring.comap j0.toRingHom
  have hA0 : ∀ x, x ∈ A0 ↔ ‖j0 x‖ ≤ 1 := fun x => by
    change Valued.v (j0 x) ≤ 1 ↔ _
    rw [PadicAlgCl.valuation_def]
    exact Iff.rfl
  have hl : l.Prime := Fact.out
  have hAl : A.valuation (l : Ω) < 1 := by
    have := (hA (l : 𝓞 E)).2 hw
    change A.valuation (algebraMap E Ω (algebraMap (𝓞 E) E (l : 𝓞 E))) < 1 at this
    simpa only [map_natCast (algebraMap (𝓞 E) E), map_natCast (algebraMap E Ω)] using this
  have hA0l : A0.valuation (l : Ω) < 1 := by
    rw [valuation_lt_one_iff', hA0, hA0, map_inv₀, map_natCast, norm_inv]
    have h0 : 0 < ‖(l : PadicAlgCl l)‖ := norm_pos_iff.2 (by exact_mod_cast hl.ne_zero)
    refine ⟨norm_l_lt_one.le, Or.inr (not_le.2 ?_)⟩
    exact (one_lt_inv₀ h0).2 norm_l_lt_one
  have h0 := GlobalTheory.TameKummer.isPlaceOver_rationalPrimePlace A0 l hA0l
  have h1 := GlobalTheory.TameKummer.isPlaceOver_rationalPrimePlace A l hAl
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isPlaceOver h0 h1
  refine ⟨j0.toRingHom.comp σ.symm.toRingEquiv.toRingHom, fun x => ?_⟩
  rw [← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hA0]
  rfl

end GlobalTheory.PlaceBridge

#print axioms GlobalTheory.PlaceBridge.exists_embedding
