import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.CyclotomicPrimePair
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicAbelianCharacterBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicPrimitiveRoots
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicCharacterRank
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.FixedCyclotomicTowerGenerators
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! Ferrero–Washington and the dyadic ramification bounds give
uniform generator bounds for the absolute cyclotomic towers. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.V.Kum UpperTheory.V.Tower

namespace UpperTheory.V.Tower

structure IsTower (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L] (R : ℕ) : Prop where
  complex : IsTotallyComplex L
  mu : ∃ ζ : L, IsPrimitiveRoot ζ (if l = 2 then 4 else l)
  pos : 1 ≤ R
  gen : GenLE ℤ_[l] (XP l L) R

end UpperTheory.V.Tower

namespace UpperTheory.V.Two

private theorem complex_of_root {L : Type} [Field L] [NumberField L]
    {n : ℕ} (hn : 2 < n) (h : ∃ ζ : L, IsPrimitiveRoot ζ n) : IsTotallyComplex L := by
  obtain ⟨ζ, hζ⟩ := h
  exact nrRealPlaces_eq_zero_iff.mp (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn hζ)

private theorem genLE_of_abRank
    (l : ℕ) [Fact l.Prime] (A : AbF) (R N : ℕ) (L : Type) [Field L] [NumberField L]
    [IsAlgClosure ℚ (AlgebraicClosure L)] (hL : IsAbField A L)
    (h : let D := XDual 1 (abU (AlgebraicClosure L) A ⊓ (cycZ ℚ (AlgebraicClosure L) l).ker)
          (ZMod l) (ZMod l)
         Finite D ∧ Nat.card D ≤ l ^ R) :
    GenLE ℤ_[l] (XN l L (AlgebraicClosure L) N) R := by
  let Ω := AlgebraicClosure L
  letI : IsScalarTower ℚ L Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have he := (cyclotomicKernel_xDualEquivOver (F := ℚ) (Ω := Ω) L l 1 (ZMod l) (ZMod l)).toEquiv
  rw [cyclotomicKernelOver, abField Ω A L hL] at he
  letI := h.1
  exact genLE_cyclotomicKernel_of_card l L Ω N R
    ⟨Finite.of_equiv _ he, (Nat.card_congr he).ge.trans h.2⟩

private theorem isAlgClosure_rat (L : Type) [Field L] [NumberField L] :
    IsAlgClosure ℚ (AlgebraicClosure L) :=
  ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.trans ℚ L (AlgebraicClosure L)⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem towerTwo (M : AbF) : ∃ R : ℕ, ∀ q d : ℕ, PrimePair M.m q d →
    ∀ (L : Type) [Field L] [NumberField L], IsAbField (base2 M q d) L →
      GenLE ℤ_[2] (XX 2 L) R ∧ IsTower 2 L R := by
  obtain ⟨g, hg⟩ := card_xDual_abelianCyclotomicKernel 2 (withI M) (fun L _ _ hL => by
    rw [if_pos (rfl : (2 : ℕ) = 2)]
    exact exists_primitiveRoot_of_hasMu 4 _ L (hasMu_withI M) hL)
  let R := 4 * (g + 6 * M.deg)
  refine ⟨R, fun q d hp L _ _ hL => ?_⟩
  obtain ⟨hq, hq8, hd, hd16, hc⟩ := hp
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact d.Prime := ⟨hd⟩
  letI := isAlgClosure_rat L
  have h := dyadic_abelian_character_bound (Ω := AlgebraicClosure L) M q d g hq8 hd16 hc (hg _)
  have hμ := exists_primitiveRoot_of_hasMu 4 _ L (hasMu_base2 M q d) hL
  have hdeg : M.deg ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hR : 1 ≤ R := by
    dsimp [R]
    omega
  exact ⟨genLE_of_abRank 2 _ R 1 L hL h, complex_of_root (by omega) hμ,
    by rw [if_pos (rfl : (2 : ℕ) = 2)]; exact hμ, hR, genLE_of_abRank 2 _ R 2 L hL h⟩

theorem towerFixed (l : ℕ) [hl : Fact l.Prime] (h2 : l ≠ 2) (A : AbF) (hA : A.HasMu l) :
    ∃ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], IsAbField A L →
      GenLE ℤ_[l] (XX l L) R ∧ IsTower l L R := by
  have hμ (L : Type) [Field L] [NumberField L] (hL : IsAbField A L) :
      ∃ ζ : L, IsPrimitiveRoot ζ (if l = 2 then 4 else l) := by
    rw [if_neg h2]
    exact exists_primitiveRoot_of_hasMu l A L hA hL
  obtain ⟨r, hr⟩ := card_xDual_abelianCyclotomicKernel l A hμ
  let R := max 1 r
  refine ⟨R, fun L _ _ hL => ?_⟩
  letI := isAlgClosure_rat L
  obtain ⟨hfin, hcard⟩ := hr (AlgebraicClosure L)
  have h := And.intro hfin (hcard.trans (Nat.pow_le_pow_right hl.out.pos (le_max_right 1 r)))
  have htc := complex_of_root (lt_of_le_of_ne hl.out.two_le h2.symm)
    (exists_primitiveRoot_of_hasMu l A L hA hL)
  exact ⟨genLE_of_abRank l A R 1 L hL h, htc, hμ L hL, le_max_left _ _,
    genLE_of_abRank l A R l L hL h⟩

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.towerTwo
#print axioms UpperTheory.V.Two.towerFixed
