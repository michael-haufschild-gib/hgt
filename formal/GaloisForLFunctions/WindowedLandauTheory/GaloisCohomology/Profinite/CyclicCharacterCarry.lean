import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCharacterCupClass
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleTorsionCoordinates
import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryCocycle

/-! The integral connecting cocycle of a cyclic character is the carry
in its residue coordinates. -/

open GaloisForLFunctions.HTGeometry.ABHN

namespace GroundTheory.ProfCoh

theorem charCocycle_zmodToQZ {G : Type} [Group G] (n : ℕ) [NeZero n]
    (c : Additive G →+ ZMod n) (x y : G) :
    charCocycle (QZ.toAddCircle.toAddMonoidHom.comp ((QZ.zmodToQZ n).comp c)) (x, y) =
      cyclicCarry n (c (Additive.ofMul x)) (c (Additive.ofMul y)) := by
  have hrep (z : ZMod n) : reprIco (QZ.toAddCircle (QZ.zmodToQZ n z)) = (z.val : ℚ) / n := by
    rw [QZ.zmodToQZ_apply]
    change reprIco (((z.val : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) = _
    apply reprIco_coe
    have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_lt_one hn).mpr (by exact_mod_cast ZMod.val_lt z)⟩
  change ⌊reprIco (QZ.toAddCircle (QZ.zmodToQZ n (c (Additive.ofMul x)))) +
    reprIco (QZ.toAddCircle (QZ.zmodToQZ n (c (Additive.ofMul y))))⌋ = _
  rw [hrep, hrep, ← add_div, ← Nat.cast_add, Rat.floor_natCast_div_natCast,
    cyclicCarry, Int.natCast_ediv]

section CyclicGalois

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]

noncomputable def cyclicGaloisExponentAddHom : Additive Gal(L/K) →+ ZMod (Module.finrank K L) where
  toFun g := cyclicGaloisExponent K L g.toMul
  map_zero' := cyclicGaloisExponent_one K L
  map_add' g h := cyclicGaloisExponent_mul K L g.toMul h.toMul

noncomputable def cyclicGaloisRationalCharacter : Additive Gal(L/K) →+ AddCircle (1 : ℚ) := by
  letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  exact QZ.toAddCircle.toAddMonoidHom.comp
    ((QZ.zmodToQZ (Module.finrank K L)).comp (cyclicGaloisExponentAddHom K L))

theorem finiteCharacterCup_cyclicGaloisRationalCharacter (a : Additive Kˣ) :
    finiteCharacterCup (Rep.ofAlgebraAutOnUnits K L) (cyclicGaloisRationalCharacter K L)
      ⟨cyclicGaloisBaseUnitsMap (K := K) (L := L) a,
        fun g => cyclicGaloisBaseUnitsMap_fixed K L g a⟩ =
      cyclicGaloisCarryH2Class K L a := by
  letI : NeZero (Module.finrank K L) := ⟨(Module.finrank_pos (R := K) (M := L)).ne'⟩
  change groupCohomology.H2π _ (characterCupCocycle (Rep.ofAlgebraAutOnUnits K L)
    (cyclicGaloisRationalCharacter K L) _) =
    groupCohomology.H2π _ (cyclicGaloisCarryCocycle K L a)
  congr 1
  apply Subtype.ext
  funext ⟨g, h⟩
  change charCocycle (cyclicGaloisRationalCharacter K L) (g, h) •
    cyclicGaloisBaseUnitsMap (K := K) (L := L) a = cyclicGaloisCarryFactor K L a (g, h)
  rw [cyclicGaloisRationalCharacter, charCocycle_zmodToQZ, natCast_zsmul]
  rfl

end CyclicGalois

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.charCocycle_zmodToQZ
#print axioms GroundTheory.ProfCoh.finiteCharacterCup_cyclicGaloisRationalCharacter
