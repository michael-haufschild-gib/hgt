import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicPrincipalUnitClassIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.IntegralStickelbergerAugmentation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicComplexConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.GroupAlgebraTorsionIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.StickelbergerHalfSumAnnihilation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicMinusSignBound

/-! The cyclotomic minus sign bound and the torsion bound together control the dyadic class-group index. -/

noncomputable section

open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors

theorem UpperTheory.V.FW.cyc_two (f : ℕ) (hf : f.Coprime 2) (h1 : 1 < f) :
    ∃ B n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (L : Type) [Field L] [NumberField L]
      [IsCyclotomicExtension {f * 2 ^ n} ℚ L],
      IsTotallyComplex L ∧ (powR (Cl L) 2).index ≤ B := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf0 : 0 < f := by omega
  have hcodd : Odd (2 * (f * 2) + 1) := ⟨f * 2, by ring⟩
  have hc1 : 1 < 2 * (f * 2) + 1 := by omega
  have hcfl : (2 * (f * 2) + 1).Coprime (f * 2) := by
    simp [Nat.coprime_mul_left_add_left]
  obtain ⟨N, n₀, hn₀2, hmem⟩ := memZ 2 f (2 * (f * 2) + 1) hf hcodd hc1 hcfl
  obtain ⟨B, hB⟩ := ambCyc 2 f hf
  refine ⟨((2 ^ (f * 2 ^ ee 2).totient) ^ N * B ^ N) ^ 2, n₀, ?_⟩
  intro n hn L _ _ _
  haveI : NeZero (f * 2 ^ n) := ⟨(Nat.mul_pos hf0 (pow_pos (by decide : 0 < (2 : ℕ)) n)).ne'⟩
  have hM2 : 2 < f * 2 ^ n := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  haveI : IsCMField L := IsCyclotomicExtension.Rat.isCMField L ⟨f * 2 ^ n, Set.mem_singleton _, hM2⟩
  refine ⟨inferInstance, ?_⟩
  obtain ⟨γ, hγ1, hγidx, hγmem⟩ := hmem n hn
  have hcM : (2 * (f * 2) + 1).Coprime (f * 2 ^ n) := by
    obtain ⟨h1, h2⟩ := Nat.coprime_mul_iff_right.mp hcfl
    exact Nat.coprime_mul_iff_right.mpr ⟨h1, h2.pow_right n⟩
  have hcore := core 2 (ZMod (f * 2 ^ n))ˣ (Cl L) (cycRep (f * 2 ^ n) L) (-1) γ
    (clA (f * 2 ^ n) L (-1)) (clA (f * 2 ^ n) L γ) (thetaH (f * 2 ^ n) (2 * (f * 2) + 1)) N
    (by simp) (fun x => cycRep_apply _ _ _ x) (fun x => cycRep_apply _ _ _ x)
    (stickH _ _ L hcM hcodd hM2) hγmem
  have hamb := hB n L γ (by omega) hγ1
  have hbound : Nat.card ↥(difR (clA (f * 2 ^ n) L (-1)) ⊓ torK (Cl L) 2) ≤ B ^ N :=
    hcore.trans (Nat.pow_le_pow_left hamb N)
  have hfodd : Odd f := Nat.coprime_two_right.mp hf
  obtain ⟨_, hcE2⟩ := conjEq (f * 2 ^ n) L
  have hsgn := sgnCyc f n (2 * (f * 2) + 1) N L γ hfodd h1 (by omega) hcM hcodd hγmem
  rw [← hcE2, hγidx] at hsgn
  exact (pTwo (clA (f * 2 ^ n) L (-1))).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul hsgn hbound) 2)

#print axioms UpperTheory.V.FW.cyc_two
