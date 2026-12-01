import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.NestedSelmerRestrictionLength

/-! For an index at most two in the absolute fixing groups, the
dyadic cyclotomic Selmer length can grow by at most one on restriction
back to the smaller field. -/

noncomputable section

open NumberField ReciprocityTheory.Gal UpperTheory.V.LDataCardLeFinrank
open WindowedLandauTheory.GaloisCohomology WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Two

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem fixingSelmer_length_le_of_index_two {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (e : ℤ) {U' U : Subgroup (G ℚ Ω)} (hle : U' ≤ U) (hidx : U'.relIndex U ∣ 2) :
    Module.length ℤ_[2] (fixingSelmer (l := 2) e U) ≤
      Module.length ℤ_[2] (fixingSelmer (l := 2) e U') + 1 :=
  length_sha1_le_add_one_of_relIndex_two (absoluteQzTwist ℚ Ω 2 e) (valuationSelmerSubgroup ℚ 2) hle
    (contAction_absoluteQzTwist ℚ Ω 2 e) hidx

theorem shaLen_le_add_one_of_galOf_index_two
    {F E Ω : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Field Ω]
    [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (D : LData F Ω 2) (D' : LData E Ω 2) (e : ℤ)
    (hle : galOf ℚ E Ω ≤ galOf ℚ F Ω)
    (hidx : (galOf ℚ E Ω).relIndex (galOf ℚ F Ω) ∣ 2) :
    shaLen D e ≤ shaLen D' e + 1 := by
  letI : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsScalarTower ℚ E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  rw [shaLen_eq_fixingSelmer D e, shaLen_eq_fixingSelmer D' e]
  exact fixingSelmer_length_le_of_index_two e hle hidx

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.shaLen_le_add_one_of_galOf_index_two
