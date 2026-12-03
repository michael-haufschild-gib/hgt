import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteRationalCharacterField
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeCharacterUnitCup
import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryNormQuotient

/-! A faithful rational character of a finite cyclic Galois group detects
field norms through its cup with a base-field unit. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology GaloisForLFunctions.HTGeometry.ABHN

private theorem exists_nsmul_eq_of_injective_character {A : Type} [AddCommGroup A] [Finite A]
    (χ ψ : A →+ QZ) (hχ : Function.Injective χ) : ∃ m : ℕ, m • χ = ψ := by
  let n := Nat.card A
  letI : NeZero n := ⟨Nat.card_pos.ne'⟩
  obtain ⟨c, hc⟩ := QZ.exists_factor_zmod_card χ
  obtain ⟨d, hd⟩ := QZ.exists_factor_zmod_card ψ
  have hci : Function.Injective c := fun x y h => hχ (by
    rw [← hc, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h])
  have hcs : Function.Surjective c :=
    (hci.bijective_of_nat_card_le (Nat.card_zmod n).le).2
  obtain ⟨g, hg⟩ := hcs 1
  have hmul (z : ZMod n) : z.val • (1 : ZMod n) = z := by
    simpa only [nsmul_eq_mul, mul_one] using ZMod.natCast_zmod_val z
  have hgen : (d g).val • χ g = ψ g := by
    rw [← hc, ← hd, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg, ← map_nsmul, hmul]
  refine ⟨(d g).val, AddMonoidHom.ext fun x => ?_⟩
  have hx : (c x).val • g = x := hci (by rw [map_nsmul, hg, hmul])
  rw [AddMonoidHom.nsmul_apply, ← hx, map_nsmul, map_nsmul, smul_comm, hgen]

section Cyclic

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L] [IsCyclic Gal(L/K)]

local instance : CommGroup Gal(L/K) :=
  { (inferInstance : Group Gal(L/K)) with mul_comm := IsMulCommutative.is_comm.comm }

theorem relativeCharacterUnitCup_eq_zero_iff_norm_of_faithful
    (χ : Additive Gal(L/K) →+ QZ) (hχ : Function.Injective χ) (a : Kˣ) :
    relativeCharacterUnitCup K L χ (Additive.ofMul a) = 0 ↔
      ∃ y : Lˣ, Units.map (Algebra.norm K) y = a := by
  letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  let χ₀ := (QZ.zmodToQZ (Module.finrank K L)).comp (cyclicGaloisExponentAddHom K L)
  have hχ₀ : Function.Injective χ₀ :=
    (QZ.zmodToQZ_injective _).comp (cyclicGaloisExponent_bijective K L).1
  let pair := relativeUnitCharacterCup K L a
  obtain ⟨m, hm⟩ := exists_nsmul_eq_of_injective_character χ χ₀ hχ
  obtain ⟨m', hm'⟩ := exists_nsmul_eq_of_injective_character χ₀ χ hχ₀
  have hkernel : pair χ = 0 ↔ pair χ₀ = 0 := by
    constructor
    · intro h
      rw [← hm, map_nsmul, h, nsmul_zero]
    · intro h
      rw [← hm', map_nsmul, h, nsmul_zero]
  change pair χ = 0 ↔ _
  refine hkernel.trans ((?_ : pair χ₀ = 0 ↔ cyclicGaloisCarryH2Class K L (Additive.ofMul a) = 0).trans
    (cyclicGaloisCarryH2Class_eq_zero_iff_exists_norm K L (Additive.ofMul a)))
  change relativeCharacterUnitCup K L
    ((QZ.zmodToQZ (Module.finrank K L)).comp (cyclicGaloisExponentAddHom K L))
    (Additive.ofMul a) = 0 ↔ cyclicGaloisCarryH2Class K L (Additive.ofMul a) = 0
  rw [relativeCharacterUnitCup_zmod, cyclicGaloisCarryH2Class,
    H2π_eq_zero_iff, H2π_eq_zero_iff]
  rfl

end Cyclic

end GroundTheory.ProfCoh
