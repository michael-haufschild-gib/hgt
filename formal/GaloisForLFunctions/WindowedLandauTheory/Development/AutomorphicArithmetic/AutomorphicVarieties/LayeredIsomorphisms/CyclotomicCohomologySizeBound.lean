import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.WindowExponents
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicLengthOfFiniteFiltrations
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Statement
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicRootDepth

/-! The global cohomology cardinality bound gives a bound on
the length of the integral p-adic cohomology module. -/

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.GaloisCohomology
open UpperTheory.V.Tower UpperTheory.V.FW

namespace UpperTheory.V

def LemmaK (CK : ℝ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (D : LData L Ω l), IsTotallyComplex L → HasMuQ l L → ∀ e : ℕ, 1 ≤ e →
      Finite (H2 (zlTw D ((e : ℤ) + 1))) ∧
        Real.log (Nat.card (H2 (zlTw D ((e : ℤ) + 1)))) ≤ kBound CK e (Module.finrank ℚ L) (discr L).natAbs

end UpperTheory.V

open UpperTheory.V

private theorem isTotallyComplex_of_hasMuQ (l : ℕ) [Fact l.Prime]
    (L : Type) [Field L] [NumberField L] (h : HasMuQ l L) : IsTotallyComplex L := by
  obtain ⟨ζ, hζ⟩ := h
  have h₂ : 2 < l ^ ee l := by
    unfold ee
    split_ifs with h
    · subst l
      norm_num
    · rw [pow_one]
      exact lt_of_le_of_ne (Fact.out : l.Prime).two_le (Ne.symm h)
  exact NumberField.nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h₂ hζ)

theorem UpperTheory.V.Win.klen :
    ∀ CK : ℝ, LemmaK CK → ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
      [IsAlgClosure L Ω] (D : LData L Ω l), HasMuQ l L → ∀ e : ℕ, 1 ≤ e →
        VLen D e ≠ ⊤ ∧ ((VLen D e).toNat : ℝ) ≤ 2 * kBound CK e (Module.finrank ℚ L) (discr L).natAbs := by
  intro CK hK l _ L Ω _ _ _ _ _ D hmu e he
  have htc := isTotallyComplex_of_hasMuQ l L hmu
  obtain ⟨hfin, hlog⟩ := hK l L Ω D htc hmu e he
  obtain ⟨k, hlen, hcard⟩ := GlobalTheory.exists_length_eq_and_card_eq_pow ℤ_[l]
    (ReciprocityTheory.Gal.H2 (zlTw D ((e : ℤ) + 1)))
  rw [GlobalTheory.card_residueField_padicInt l] at hcard
  have hV : VLen D e = (k : ℕ∞) := hlen
  refine ⟨by rw [hV]; exact ENat.coe_ne_top k, ?_⟩
  rw [hV, ENat.toNat_coe]
  rw [hcard] at hlog
  push_cast at hlog
  rw [Real.log_pow] at hlog
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hlogl : (1 / 2 : ℝ) ≤ Real.log l := by
    have h1 : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl2
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkB : (0 : ℝ) ≤ kBound CK e (Module.finrank ℚ L) (discr L).natAbs := by
    unfold kBound; exact (Real.exp_pos _).le
  nlinarith

#print axioms UpperTheory.V.Win.klen

theorem UpperTheory.V.Win.kmono :
    ∀ C C' : ℝ, C ≤ C' → LemmaK C → LemmaK C' := by
  intro C C' hCC hK
  unfold LemmaK at hK ⊢
  intro l _ L Ω _ _ _ _ _ D hL hMu e he
  obtain ⟨hf, hb⟩ := hK l L Ω D hL hMu e he
  refine ⟨hf, hb.trans ?_⟩
  unfold kBound
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right
  · apply Real.rpow_le_rpow_of_exponent_le _ hCC
    have hn : 0 < Module.finrank ℚ L := Module.finrank_pos
    have h1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have h2 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by exact_mod_cast hn
    nlinarith
  · rcases Nat.eq_zero_or_pos (discr L).natAbs with h0 | h0
    · rw [h0]
      simp
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ ((discr L).natAbs : ℝ) := by exact_mod_cast h0
      linarith

#print axioms UpperTheory.V.Win.kmono
