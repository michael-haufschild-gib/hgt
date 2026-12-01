import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicPrincipalUnitClassIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.OddCMReflection
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.IntegralStickelbergerAugmentation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicComplexConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.GroupAlgebraTorsionIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.StickelbergerHalfSumAnnihilation

/-! For an odd prime the Stickelberger annihilator bounds torsion in the
image of one minus conjugation. Kummer reflection bounds the remaining
prime quotient in terms of that same torsion. -/

noncomputable section

open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors

theorem UpperTheory.V.FW.cyc_odd (l : ℕ) [hl : Fact l.Prime] (hl2 : l ≠ 2) (f : ℕ) (hf : f.Coprime l) (h1 : 1 < f) :
    ∃ B n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {f * l ^ n} ℚ L],
      IsTotallyComplex L ∧ (powR (Cl L) l).index ≤ B := by
  classical
  have hf0 : 0 < f := by omega
  have hl0 : 0 < l := hl.out.pos
  have hfl0 : 0 < f * l := Nat.mul_pos hf0 hl0
  have hcodd : Odd (2 * (f * l) + 1) := ⟨f * l, by ring⟩
  have hc1 : 1 < 2 * (f * l) + 1 := by omega
  have hcfl : (2 * (f * l) + 1).Coprime (f * l) := by
    simp [Nat.coprime_mul_left_add_left]
  obtain ⟨N, n₀, hn₀2, hmem⟩ := memZ l f (2 * (f * l) + 1) hf hcodd hc1 hcfl
  obtain ⟨B, hB⟩ := ambCyc l f hf
  refine ⟨l * (B ^ N) ^ 2, n₀, ?_⟩
  intro n hn L _ _ _
  haveI : NeZero (f * l ^ n) := ⟨(Nat.mul_pos hf0 (pow_pos hl0 n)).ne'⟩
  have hl3 : 3 ≤ l := by
    have := hl.out.two_le
    omega
  have hM2 : 2 < f * l ^ n := by
    have : 3 ≤ l ^ n := by
      calc 3 ≤ l := hl3
        _ = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ n := Nat.pow_le_pow_right hl0 (by omega)
    nlinarith
  haveI : IsCMField L := IsCyclotomicExtension.Rat.isCMField L ⟨f * l ^ n, Set.mem_singleton _, hM2⟩
  refine ⟨inferInstance, ?_⟩
  obtain ⟨γ, hγ1, _, hγmem⟩ := hmem n hn
  have hcM : (2 * (f * l) + 1).Coprime (f * l ^ n) := by
    obtain ⟨h1, h2⟩ := Nat.coprime_mul_iff_right.mp hcfl
    exact Nat.coprime_mul_iff_right.mpr ⟨h1, h2.pow_right n⟩
  have hcore := core l (ZMod (f * l ^ n))ˣ (Cl L) (cycRep (f * l ^ n) L) (-1) γ
    (clA (f * l ^ n) L (-1)) (clA (f * l ^ n) L γ) (thetaH (f * l ^ n) (2 * (f * l) + 1)) N
    (by simp) (fun x => cycRep_apply _ _ _ x) (fun x => cycRep_apply _ _ _ x)
    (stickH _ _ L hcM hcodd hM2) hγmem
  have hamb := hB n L γ (by omega) hγ1
  have hbound : Nat.card ↥(difR (clA (f * l ^ n) L (-1)) ⊓ torK (Cl L) l) ≤ B ^ N :=
    hcore.trans (Nat.pow_le_pow_left hamb N)
  have hlodd : Odd l := hl.out.odd_of_ne_two hl2
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ L (Set.mem_singleton (f * l ^ n))
    (NeZero.ne _)
  have hsplit : f * l ^ n = f * l ^ (n - 1) * l := by
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  have hζl : IsPrimitiveRoot (ζ ^ (f * l ^ (n - 1))) l := hζ.pow (NeZero.pos _) hsplit
  obtain ⟨_, hcE2⟩ := conjEq (f * l ^ n) L
  have hrefl := reflOdd L l _ hl2 hζl
  rw [← hcE2] at hrefl
  have hp := pOdd l (clA (f * l ^ n) L (-1)) hlodd hrefl
  exact hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound 2))

#print axioms UpperTheory.V.FW.cyc_odd
