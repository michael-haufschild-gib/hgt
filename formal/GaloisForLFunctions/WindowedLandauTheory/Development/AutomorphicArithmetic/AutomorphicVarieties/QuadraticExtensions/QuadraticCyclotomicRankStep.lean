import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicAbelianOrbitBounds
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.RelativeIndexTwoCharacters
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Adjoining the quadratic subfield of a prime cyclotomic field
has relative index at most two. Inertia away from the enlarged modulus
lies in the smaller subgroup, so the binary character bound squares. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.V.FW

namespace UpperTheory.V.Two

variable (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem quad_deg_dvd_two (p : ℕ) [Fact p.Prime] : (AbF.quad p).deg ∣ 2 := by
  have hp : p.Prime := Fact.out
  let m := (AbF.quad p).m
  have hm : m = p := max_eq_left hp.one_lt.le
  letI : Fact m.Prime := ⟨hm.symm ▸ hp⟩
  change (powMonoidHom 2 : (ZMod m)ˣ →* (ZMod m)ˣ).range.index ∣ 2
  rw [IsCyclic.index_powMonoidHom_range]
  exact Nat.gcd_dvd_right _ _

theorem finite_card_charOff_of_quad (A : AbF) (p N b : ℕ) [Fact p.Prime]
    (hpN : p ∣ N) (hb : Finite (CharOff (dyadicCyclotomicSubgroup Ω A) (inertiaAwayFrom N) 2) ∧
      Nat.card (CharOff (dyadicCyclotomicSubgroup Ω A) (inertiaAwayFrom N) 2) ≤ b) :
    Finite (CharOff (dyadicCyclotomicSubgroup Ω (A.sup (AbF.quad p))) (inertiaAwayFrom N) 2) ∧
      Nat.card (CharOff (dyadicCyclotomicSubgroup Ω (A.sup (AbF.quad p))) (inertiaAwayFrom N) 2) ≤ b ^ 2 := by
  let V := dyadicCyclotomicSubgroup Ω A
  let W := abU Ω (AbF.quad p)
  have he : dyadicCyclotomicSubgroup Ω (A.sup (AbF.quad p)) = W ⊓ V := by
    simp only [dyadicCyclotomicSubgroup, abU_sup, W, V]
    rw [inf_comm (abU Ω A), inf_assoc]
  rw [he]
  have hK : IsClosed ((cycZ ℚ Ω 2).ker : Set (G ℚ Ω)) :=
    isClosed_singleton.preimage (continuous_cycZ ℚ Ω 2)
  have hV : IsClosed (V : Set (G ℚ Ω)) :=
    ((abU Ω A).isClosed_of_isOpen (isOpen_abU Ω A)).inter hK
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  have hUo : IsOpen ((W ⊓ V).subgroupOf V : Set V) := by
    rw [Subgroup.inf_subgroupOf_right, Subgroup.coe_subgroupOf]
    exact (isOpen_abU Ω (AbF.quad p)).preimage continuous_subtype_val
  have hidx : (W ⊓ V).relIndex V ∣ 2 := by
    rw [Subgroup.inf_relIndex_right]
    exact (Subgroup.relIndex_dvd_index_of_normal W V).trans
      (by rw [show W.index = (AbF.quad p).deg from abU_index Ω _]; exact quad_deg_dvd_two p)
  refine finite_card_binary_characters_of_relIndex_dvd_two V (W ⊓ V) inf_le_right hUo hidx
    (inertiaAwayFrom N) ?_ (fun g s _ hs => conjugate_mem_inertiaAwayFrom N g s hs) b hb
  intro g hg hgV
  refine ⟨?_, hgV⟩
  obtain ⟨B, hBN, hgB⟩ := hg
  have hpq : (AbF.quad p).m = p := max_eq_left ((Fact.out : p.Prime).one_lt.le)
  have hBp : ¬ B.valuation ((AbF.quad p).m : Ω) < 1 := by
    rw [hpq]
    intro hlt
    apply hBN
    obtain ⟨k, rfl⟩ := hpN
    rw [Nat.cast_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((B.valuation_le_one_iff _).mpr (natCast_mem B k))) hlt
  exact galChar_ker_le_abU Ω (AbF.quad p) (inertia_le_galChar_ker Ω (AbF.quad p).m B hBp hgB)

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.finite_card_charOff_of_quad
