import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RealCompletionNormSign
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicBrauerRestrictionCup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCharacterNormKernel

/-! At a real place the nonzero Brauer class has invariant one half.
The norm sign shows that two nonzero classes sum to zero. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField InfinitePlace InfinitePlace.Completion GroundTheory.Global
open scoped Classical

variable (K : FiniteSubfield) (v : InfinitePlace K.1)

local notation "F" => v.Completion
local notation "Ω" => AlgebraicClosure v.Completion
local notation "B" => galoisBrauerGroup F Ω

local instance : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K.1 F).injective

private theorem add_eq_zero_of_ne_zero_realBrauer (hv : v.IsReal) {x y : B}
    (hx : x ≠ 0) (hy : y ≠ 0) : x + y = 0 := by
  obtain ⟨hfinite, hdegree, hnorm⟩ := realCompletion_algebraicClosure_norm K v hv
  letI := hfinite
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : IsCyclic Gal(Ω/F) := isCyclic_of_prime_card
    ((IsGalois.card_aut_eq_finrank F Ω).trans hdegree)
  letI : DiscreteTopology Gal(Ω/F) := krullTopology_discreteTopology_of_finiteDimensional F Ω
  let e := (cohomologyIsoGroupCohomology (galUnits.{0} F Ω) 2).toLinearEquiv.toAddEquiv
  obtain ⟨χ, hχ, hs⟩ := exists_faithful_relativeCharacterUnitCup_surjective F Ω
  let c := e.symm.toAddMonoidHom.comp (relativeCharacterUnitCup F Ω χ)
  have hcs : Function.Surjective c := e.symm.surjective.comp hs
  have hc (a : Additive Fˣ) : c a = 0 ↔ 0 < extensionEmbeddingOfIsReal hv (a.toMul : F) := by
    change e.symm (relativeCharacterUnitCup F Ω χ a) = 0 ↔ _
    rw [← e.symm.map_zero, e.symm.injective.eq_iff]
    exact (relativeCharacterUnitCup_eq_zero_iff_norm_of_faithful F Ω χ hχ a.toMul).trans (hnorm a.toMul)
  obtain ⟨a, rfl⟩ := hcs x
  obtain ⟨b, rfl⟩ := hcs y
  have ha : extensionEmbeddingOfIsReal hv (a.toMul : F) < 0 :=
    lt_of_le_of_ne (le_of_not_gt (mt (hc a).2 hx)) ((map_ne_zero _).2 a.toMul.ne_zero)
  have hb : extensionEmbeddingOfIsReal hv (b.toMul : F) < 0 :=
    lt_of_le_of_ne (le_of_not_gt (mt (hc b).2 hy)) ((map_ne_zero _).2 b.toMul.ne_zero)
  rw [← map_add, hc]
  change 0 < extensionEmbeddingOfIsReal hv ((a.toMul : F) * (b.toMul : F))
  rw [map_mul]
  exact mul_pos_of_neg_of_neg ha hb

private def halfInvariant (A : Type) [AddCommGroup A]
    (hA : ∀ x y : A, x ≠ 0 → y ≠ 0 → x + y = 0) : A →+ QZ := by
  classical
  let q := QZ.zmodToQZ 2 (1 : ZMod 2)
  have hq : q + q = 0 := by
    change QZ.zmodToQZ 2 1 + QZ.zmodToQZ 2 1 = 0
    have htwo : 2 • (1 : ZMod 2) = 0 := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    rw [← map_add, ← two_nsmul, htwo, map_zero]
  exact
    { toFun := fun x => if x = 0 then 0 else q
      map_zero' := if_pos rfl
      map_add' := fun x y => by
        by_cases hx : x = 0
        · subst x
          rw [zero_add, if_pos rfl, zero_add]
        by_cases hy : y = 0
        · subst y
          rw [add_zero, if_pos rfl, add_zero]
        rw [hA x y hx hy, if_pos rfl, if_neg hx, if_neg hy, hq] }

private theorem halfInvariant_injective (A : Type) [AddCommGroup A]
    (hA : ∀ x y : A, x ≠ 0 → y ≠ 0 → x + y = 0) :
    Function.Injective (halfInvariant A hA) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra h
  change (if x = 0 then 0 else QZ.zmodToQZ 2 1) = 0 at hx
  rw [if_neg h, ← (QZ.zmodToQZ 2).map_zero] at hx
  exact one_ne_zero (QZ.zmodToQZ_injective 2 hx)

def realCompletionBrauerInv (hv : v.IsReal) : B →+ QZ :=
  halfInvariant B (fun _ _ => add_eq_zero_of_ne_zero_realBrauer K v hv)

theorem realCompletionBrauerInv_apply (hv : v.IsReal) (x : B) :
    realCompletionBrauerInv K v hv x = if x = 0 then 0 else QZ.mk (1 / 2) := by
  classical
  change (if x = 0 then 0 else QZ.zmodToQZ 2 1) = _
  exact congrArg (fun q => if x = 0 then 0 else q) (QZ.zmodToQZ_one 2)

theorem realCompletionBrauerInv_injective (hv : v.IsReal) :
    Function.Injective (realCompletionBrauerInv K v hv) :=
  halfInvariant_injective B (fun _ _ => add_eq_zero_of_ne_zero_realBrauer K v hv)

end GroundTheory.ProfCoh


