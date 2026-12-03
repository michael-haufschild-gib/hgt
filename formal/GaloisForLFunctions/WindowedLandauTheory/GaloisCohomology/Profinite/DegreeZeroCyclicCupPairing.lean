import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCarryBockstein
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCoefficientPairing
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualCoefficients

/-! The degree-zero class of a residue acts on cohomology by scalar multiplication. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.GroupCoh

universe u

attribute [local instance 2000] Rep.hV2

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}

private def invariantZMod (a : ZMod n) : (zmodRep.{u} H n).ρ.invariants :=
  ⟨ULift.up a, fun _ => rfl⟩

def zmodH0Class (a : ZMod n) : cohomology (zmodRep.{u} H n) 0 :=
  (H0Iso _).inv.hom (invariantZMod a)

theorem zmodH0Class_surjective : Function.Surjective (zmodH0Class (H := H) (n := n)) := by
  intro x
  refine ⟨((H0Iso _).hom.hom x).val.down, ?_⟩
  change (H0Iso _).inv.hom (invariantZMod (((H0Iso _).hom.hom x).val.down)) = x
  rw [show invariantZMod (((H0Iso _).hom.hom x).val.down) = (H0Iso _).hom.hom x from
    Subtype.ext rfl]
  exact (H0Iso _).hom_inv_id_apply x

variable [NeZero n] (D' : Rep.{u} (ULift.{u} ℤ) H) [IsDiscreteRep D'] (hD : ∀ d : D', n • d = 0)

theorem cupPairing_zmodH0Class (h : 0 + 2 = 2) (a : ZMod n) (y : cohomology D' 2) :
    cupPairing (zmodMulPairing n D' hD) h (zmodH0Class a) y = a.val • y := by
  obtain ⟨z, hz, hzc⟩ := exists_cocycle_H0Iso_inv (zmodRep.{u} H n) (invariantZMod a)
  obtain ⟨w, rfl⟩ := cohomologyπ_surjective D' 2 y
  change cupPairing (zmodMulPairing n D' hD) h ((H0Iso _).inv.hom (invariantZMod a))
      (cohomologyπ D' 2 w) = _
  rw [← hz, cupPairing_cohomologyπ, ← map_nsmul]
  congr 1
  apply cocycleι_injective
  apply cochainOf_injective
  funext s
  rw [cochainOf_cocycleι_cyclesMap_cupCocycles, hzc, partialProd_mk_zero, map_one, Module.End.one_apply]
  change (zmodMulPairing n D' hD).hom _ = _
  rw [zmodMulPairing_tmul, ZMod.cast_eq_val, natCast_zsmul, map_nsmul]
  have hs : (fun j : Fin 2 => s ⟨0 + j, by omega⟩) = s :=
    funext fun j => congrArg s (Fin.ext (Nat.zero_add _))
  rw [hs]
  rfl

theorem bijective_zmodMulPairing_zero (T : cohomology D' 2 →+ ZMod n)
    (hT : Function.Bijective T) (h : 0 + 2 = 2) :
    Function.Bijective (fun x : cohomology (zmodRep.{u} H n) 0 =>
      T.comp (bilinAddHom (cupPairing (zmodMulPairing n D' hD) h) x)) := by
  obtain ⟨y₀, hy₀⟩ := hT.2 1
  have hF : ∀ (a : ZMod n) (y : cohomology D' 2),
      T.comp (bilinAddHom (cupPairing (zmodMulPairing n D' hD) h) (zmodH0Class a)) y =
        a.val • T y := by
    intro a y
    rw [AddMonoidHom.comp_apply, bilinAddHom_apply, cupPairing_zmodH0Class, map_nsmul]
  constructor
  · intro x x' hxx'
    obtain ⟨a, rfl⟩ := zmodH0Class_surjective x
    obtain ⟨a', rfl⟩ := zmodH0Class_surjective x'
    have key := DFunLike.congr_fun hxx' y₀
    beta_reduce at key
    rw [hF, hF, hy₀, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at key
    rw [key]
  · intro χ
    refine ⟨zmodH0Class (χ y₀), AddMonoidHom.ext fun y => ?_⟩
    beta_reduce
    rw [hF]
    have hy : y = (T y).val • y₀ :=
      hT.1 (by rw [map_nsmul, hy₀, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    conv_rhs => rw [hy]
    rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      mul_comm]

end GroundTheory.ProfCoh
