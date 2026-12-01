import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicComplexConjugation
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! At every finite prime of a cyclotomic field of conductor (f2^n),
with (f>1) odd and (nge 2), some root of order greater than two
and prime to the residue characteristic survives reduction. Complex
conjugation moves this root, so the extension of the real subfield
is unramified at the prime. -/

noncomputable section

open NumberField IsDedekindDomain

namespace UpperTheory.V.FW

def UnrFin (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield L)) = 1

attribute [local instance] Ideal.Quotient.field

private theorem complexConj_not_mem_inertia_of_root
    (L : Type) [Field L] [NumberField L] [IsCMField L] (w : HeightOneSpectrum (𝓞 L))
    {m : ℕ} [NeZero m] (hm : 2 < m) (hred : (m : 𝓞 L ⧸ w.asIdeal) ≠ 0)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    IsCMField.complexConj L ∉ w.asIdeal.inertia Gal(L/maximalRealSubfield L) := by
  letI := w.isMaximal
  letI : NeZero (m : 𝓞 L ⧸ w.asIdeal) := ⟨hred⟩
  let j := Ideal.Quotient.mk w.asIdeal
  let z := hζ.toInteger
  have hroot : (Polynomial.cyclotomic m (𝓞 L ⧸ w.asIdeal)).IsRoot (j z) := by
    rw [← Polynomial.map_cyclotomic m j]
    exact (hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos m)).map
  have hz : IsPrimitiveRoot (j z) m := Polynomial.isRoot_cyclotomic_iff.mp hroot
  intro h
  have he : j (IsCMField.complexConj L • z) = j z := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact AddSubgroup.mem_inertia.mp h z
  have hn : z * (IsCMField.complexConj L • z) = 1 := by
    apply RingOfIntegers.ext
    change ζ * IsCMField.complexConj L ζ = 1
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    apply φ.injective
    have hn := (hζ.map_of_injective φ.injective).norm'_eq_one (NeZero.ne m)
    rw [map_mul, map_one, IsCMField.complexEmbedding_complexConj, mul_comm,
      Complex.conj_mul', hn]
    norm_num
  have hp : (j z) ^ 2 = 1 := by
    calc
      (j z) ^ 2 = j z * j (IsCMField.complexConj L • z) := by rw [he, pow_two]
      _ = 1 := by rw [← map_mul, hn, map_one]
  exact hm.not_ge (Nat.le_of_dvd (by norm_num : 0 < 2) (hz.dvd_of_pow_eq_one _ hp))

theorem unrJ (f n : ℕ) [NeZero (f * 2 ^ n)] (L : Type) [Field L] [NumberField L]
    [IsCyclotomicExtension {f * 2 ^ n} ℚ L] [IsCMField L]
    (hf : Odd f) (hf' : 1 < f) (hn : 2 ≤ n) : UnrFin L := by
  intro w
  let F := maximalRealSubfield L
  let v := w.under (𝓞 F)
  letI := w.isMaximal
  letI := v.isMaximal
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/F),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/F)) v.asIdeal w.asIdeal,
    Subgroup.card_eq_one, eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  by_contra hne
  have hc : Nat.card Gal(L/F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have ht : τ = IsCMField.complexConj L :=
    ((Nat.card_eq_two_iff' 1).1 hc).unique hne (IsCMField.complexConj_ne_one L)
  subst ht
  let R := 𝓞 L ⧸ w.asIdeal
  letI : Finite R := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let p := ringChar R
  have hp : p.Prime := CharP.char_is_prime R p
  letI : CharP R p := ringChar.charP R
  obtain ⟨m, hm, hdiv, hprime⟩ : ∃ m, 2 < m ∧ m ∣ f * 2 ^ n ∧ ¬ p ∣ m := by
    by_cases h : p = 2
    · refine ⟨f, ?_, dvd_mul_right _ _, h ▸ hf.not_two_dvd_nat⟩
      obtain ⟨k, hk⟩ := hf
      omega
    · refine ⟨4, by norm_num, (pow_dvd_pow 2 hn).mul_left f, ?_⟩
      intro hd
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd)
      exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  haveI : NeZero m := ⟨by omega⟩
  have hred : (m : R) ≠ 0 := fun h => hprime ((CharP.cast_eq_zero_iff R p m).mp h)
  have hζ := IsCyclotomicExtension.zeta_spec (f * 2 ^ n) ℚ L
  obtain ⟨d, hd⟩ := hdiv
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact NeZero.ne (f * 2 ^ n) (hd.trans (mul_zero _))
  have hdvd : d ∣ f * 2 ^ n := ⟨m, hd.trans (Nat.mul_comm m d)⟩
  have hroot := hζ.pow_of_dvd hd0 hdvd
  rw [Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd0) hd] at hroot
  exact complexConj_not_mem_inertia_of_root L w hm hred hroot hτ

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.unrJ
