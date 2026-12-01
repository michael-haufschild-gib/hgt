import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.WindowSelmerSum
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.ExceptionalWeightWindow
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.CyclotomicTowerWindowBounds

/-! The dyadic and odd-prime cohomology bounds required throughout a square interval. -/

noncomputable section

open NumberField WindowedLandauTheory.GaloisCohomology
open UpperTheory.V UpperTheory.V.Two UpperTheory.V.Tower UpperTheory.V.FW UpperTheory.V.Kum
open UpperTheory.V.PropA UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

namespace UpperTheory.V

structure BConst where
  R0 : AbF → ℕ
  Rl : ℕ → AbF → ℕ
  CK : ℝ
  CK_pos : 0 < CK

def BConst.R (K : BConst) (M : AbF) (B' : Finset ℕ) (L : ℕ → AbF) : ℕ := K.R0 M + ∑ l ∈ B', K.Rl l (L l)

def BConst.J (K : BConst) (Ct eps : ℝ) (M : AbF) (B' : Finset ℕ) (L : ℕ → AbF) : ℝ :=
  2 ^ (K.R M B' L + 2) * (2 * K.CK * Ct / eps) ^ K.R M B' L

def AdmissibleWeights (A1 Ct : ℝ) (e t : ℝ → ℕ) : Prop :=
  ∀ x ≥ (2 : ℝ), 2 ≤ e x ∧ (2 : ℝ) ^ e x ≤ x ^ A1 ∧ 2 ≤ t x ∧ (t x : ℝ) ≤ x ^ Ct

def OddPrimesWithRootsOfUnity (B' : Finset ℕ) (L : ℕ → AbF) : Prop := ∀ l ∈ B', l.Prime ∧ l ≠ 2 ∧ (L l).HasMu l

def BaAt (M : AbF) (eps : ℝ) (e t : ℝ → ℕ) (q d : ℕ) (x : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], IsCompField M (e x) q d E → BoundedHeightTwoPlaceCondition E (t x) (Real.exp (x ^ (4 * eps / 5)))

def BbAt (K : BConst) (B' : Finset ℕ) (L : ℕ → AbF) (eps : ℝ) (t : ℝ → ℕ) (x : ℝ) : Prop :=
  ∀ l ∈ B', ∀ [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀], IsAbField (L l) L₀ →
    ∀ (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L₀ L₁], IsLayer l (Nat.log l (K.Rl l (L l)) + 3) L₀ L₁ →
      VVat l L₁ (t x) (Real.exp (x ^ (4 * eps / 5)))

def IsBWindow (K : BConst) (Ct eps : ℝ) (M : AbF) (B' : Finset ℕ) (L : ℕ → AbF) (e t : ℝ → ℕ) (q d : ℕ) (X Y : ℝ) : Prop :=
  InRange (K.J Ct eps M B' L) X Y ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (2 : ℝ) → BaAt M eps e t q d x ∧ BbAt K B' L eps t x

def BShape (K : BConst) (Ct : ℝ)
    (P : ℝ → AbF → Finset ℕ → (ℕ → AbF) → (ℝ → ℕ) → (ℝ → ℕ) → ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ (M : AbF) (B' : Finset ℕ) (L : ℕ → AbF), OddPrimesWithRootsOfUnity B' L → ∀ eps A1 : ℝ, 0 < eps → eps < 1 / 52 →
    ∃ X0 : ℝ, ∀ e t : ℝ → ℕ, AdmissibleWeights A1 Ct e t → ∀ X ≥ X0, ∀ q d : ℕ, PrimePair M.m q d →
      Real.log ((q : ℝ) * d) ≤ X ^ (eps / (4 * K.J Ct eps M B' L)) → ∃ Y : ℝ, P eps M B' L e t q d X Y

def ThmBab (K : BConst) (Ct : ℝ) : Prop := BShape K Ct (IsBWindow K Ct)

end UpperTheory.V
