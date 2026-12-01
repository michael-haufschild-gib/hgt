import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicFieldProperties
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicCharacterBaseField
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicAdditiveCharacterRank

/-! The cyclotomic character rank bound for an abelian fixed field
can be read inside the rational absolute Galois group. The bound
does not depend on the choice of algebraic closure. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum

namespace UpperTheory.V.Two

theorem card_xDual_abelianCyclotomicKernel (l : ℕ) [Fact l.Prime] (A : AbF)
    (hμ : ∀ (L : Type) [Field L] [NumberField L],
      IsAbField A L → ∃ ζ : L, IsPrimitiveRoot ζ (if l = 2 then 4 else l)) :
    ∃ r, ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω],
      let X := XDual 1 (abU Ω A ⊓ (cycZ ℚ Ω l).ker) (ZMod l) (ZMod l)
      Finite X ∧ Nat.card X ≤ l ^ r := by
  obtain ⟨K, _, _, hK, _⟩ := exists_numberField_isAbField_finrank_eq_deg A
  letI := (abProps A K hK).1
  obtain ⟨r, hr⟩ := card_xDual_cyclotomicKernel l K (hμ K hK)
  refine ⟨r, fun Ω _ _ _ => ?_⟩
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let j : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  letI : Algebra K Ω := j.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨hfin, hcard⟩ := hr Ω
  letI := hfin
  intro X
  have he := (cyclotomicKernel_xDualEquivOver (F := ℚ) (Ω := Ω) K l 1 (ZMod l) (ZMod l)).toEquiv
  rw [cyclotomicKernelOver, abField Ω A K hK] at he
  exact ⟨Finite.of_equiv _ he.symm, (Nat.card_congr he).le.trans hcard⟩

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.card_xDual_abelianCyclotomicKernel
