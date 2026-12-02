import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicAdditiveCharacterDual

/-! Rational circle characters detect subgroup membership and identify
a finite abelian group with its double dual. -/

namespace QZ

variable {A : Type*} [AddCommGroup A] [Finite A]

theorem exists_character_apply_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ χ : A →+ QZ, χ a ≠ 0 := by
  let n := Nat.card A
  letI : NeZero n := ⟨Nat.card_pos.ne'⟩
  have h (a : A) : n • a = 0 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard a))
  obtain ⟨χ, hχ⟩ := GroundTheory.ProfCoh.zmod_exists_apply_ne_zero h ha
  refine ⟨(zmodToQZ n).comp χ, fun e => hχ (zmodToQZ_injective n ?_)⟩
  exact e.trans (map_zero _).symm

theorem mem_iff_character_vanishes (S : AddSubgroup A) (a : A) :
    a ∈ S ↔ ∀ χ : A →+ QZ, S ≤ χ.ker → χ a = 0 := by
  refine ⟨fun ha χ hχ => hχ ha, fun h => ?_⟩
  by_contra ha
  have hne : (a : A ⧸ S) ≠ 0 := fun h => ha ((QuotientAddGroup.eq_zero_iff a).1 h)
  obtain ⟨χ, hχ⟩ := exists_character_apply_ne_zero hne
  exact hχ (h (χ.comp (QuotientAddGroup.mk' S)) fun b hb => by
    change χ (b : A ⧸ S) = 0
    rw [(QuotientAddGroup.eq_zero_iff b).2 hb, map_zero])

theorem exists_factor_zmod_card (χ : A →+ QZ) :
    letI : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    ∃ c : A →+ ZMod (Nat.card A), (zmodToQZ (Nat.card A)).comp c = χ := by
  letI : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  exact (addMonoidHomEquivZMod (Nat.card A)
    (fun a => addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard a))).surjective χ

/-- Evaluate characters at a group element. -/
def doubleDualEval : A →+ ((A →+ QZ) →+ QZ) where
  toFun a :=
    { toFun := fun χ => χ a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_zero' := AddMonoidHom.ext fun χ => map_zero χ
  map_add' a b := AddMonoidHom.ext fun χ => map_add χ a b

theorem doubleDualEval_bijective : Function.Bijective (doubleDualEval (A := A)) := by
  have hinj : Function.Injective (doubleDualEval (A := A)) := by
    rw [injective_iff_map_eq_zero]
    intro a h
    by_contra ha
    obtain ⟨χ, hχ⟩ := exists_character_apply_ne_zero ha
    exact hχ (DFunLike.congr_fun h χ)
  letI : Finite (A →+ QZ) := Nat.finite_of_card_ne_zero (card_hom.trans_ne Nat.card_pos.ne')
  letI : Finite ((A →+ QZ) →+ QZ) :=
    Nat.finite_of_card_ne_zero (card_hom.trans_ne Nat.card_pos.ne')
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite ((A →+ QZ) →+ QZ)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  simpa only [Nat.card_eq_fintype_card] using
    ((card_hom (A := A →+ QZ)).trans (card_hom (A := A))).symm

end QZ

#print axioms QZ.mem_iff_character_vanishes
#print axioms QZ.doubleDualEval_bijective
