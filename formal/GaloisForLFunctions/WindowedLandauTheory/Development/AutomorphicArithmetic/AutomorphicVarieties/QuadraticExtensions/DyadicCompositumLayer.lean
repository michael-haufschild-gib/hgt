import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicCompositumIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.RationalCyclotomicLayerFixing
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicBaseDegree
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicFieldProperties
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicPrimitiveRoots
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerDegree

/-! The dyadic base has bounded degree and conductor. Its finite
cyclotomic layer contains the real compositum with relative index
dividing two on the absolute fixing groups. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Kum

namespace UpperTheory.V.Two

theorem dyadicBase_field_conditions (M : AbF) (q d : ℕ) [Fact q.Prime] [Fact d.Prime]
    (L : Type) [Field L] [NumberField L] (hL : IsAbField (base2 M q d) L) :
    (∃ ζ : L, IsPrimitiveRoot ζ 4) ∧ Module.finrank ℚ L ≤ 8 * M.deg ∧
      Nonempty (L →ₐ[ℚ] CyclotomicField (4 * M.m * q * d) ℚ) := by
  obtain ⟨-, hdeg, hcond⟩ := abProps _ L hL
  have hq : q.Prime := Fact.out
  have hd : d.Prime := Fact.out
  rw [base2_modulus M hq.pos hd.pos, mul_comm M.m 4] at hcond
  refine ⟨exists_primitiveRoot_of_hasMu 4 _ L (hasMu_base2 M q d) hL, ?_, hcond⟩
  rw [hdeg]
  exact base2_deg_le M q d

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem dyadicCompositum_cyclotomicLayer
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (M : AbF)
    (e q d : ℕ) [Fact q.Prime] [Fact d.Prime]
    (L E : Type) [Field L] [NumberField L] [Algebra L Ω] [Field E] [NumberField E] [Algebra E Ω]
    (hL : IsAbField (base2 M q d) L) (hE : IsCompField M e q d E) :
    let L₁ := Fn L Ω 2 (e + 2)
    (∃ m, m ≤ e + 2 ∧ IsLayer 2 m L L₁) ∧
      galOf ℚ L₁ Ω ≤ galOf ℚ E Ω ∧ (galOf ℚ L₁ Ω).relIndex (galOf ℚ E Ω) ∣ 2 := by
  intro L₁
  letI : IsScalarTower ℚ L Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : IsAlgClosure L Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) L⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_hasMu 4 _ L (hasMu_base2 M q d) hL
  refine ⟨exists_isLayer_fn_of_hasRoot L Ω 2 (e + 2) ⟨ζ ^ 2, hζ.pow (by omega) rfl⟩, ?_⟩
  have he : galOf ℚ L₁ Ω = abU Ω (base2 M q d) ⊓ (galChar Ω (2 ^ (e + 2))).ker := by
    change galOf ℚ (Fn L Ω 2 (e + 2)) Ω = _
    rw [galOf_cyclotomicLayer, abField Ω _ L hL]
  rw [he]
  exact compositum_fixingSubgroup_index M e q d Fact.out Fact.out E hE

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.dyadicCompositum_cyclotomicLayer
