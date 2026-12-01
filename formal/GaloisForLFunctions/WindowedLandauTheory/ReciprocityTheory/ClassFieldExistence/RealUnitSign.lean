import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! The sign character of the real units is onto the group of order two. -/

noncomputable section

namespace GlobalTheory.Reciprocity

def realUnitSign : ℝˣ →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd (if 0 < a.val then 0 else 1)
  map_one' := by simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    change (if 0 < a.val * b.val then (0 : ZMod 2) else 1) =
      (if 0 < a.val then 0 else 1) + (if 0 < b.val then 0 else 1)
    rcases a.ne_zero.lt_or_gt with ha | ha <;> rcases b.ne_zero.lt_or_gt with hb | hb
    · simp only [if_pos (mul_pos_of_neg_of_neg ha hb), if_neg (not_lt.mpr ha.le),
        if_neg (not_lt.mpr hb.le)]
      exact (ZMod.natCast_self 2).symm.trans (Nat.cast_add 1 1)
    · simp [not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le, not_lt.mpr ha.le, hb]
    · simp [not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le, ha, not_lt.mpr hb.le]
    · simp [mul_pos ha hb, ha, hb]

theorem realUnitSign_eq_one_iff (a : ℝˣ) : realUnitSign a = 1 ↔ 0 < a.val := by
  change Multiplicative.ofAdd (if 0 < a.val then (0 : ZMod 2) else 1) =
    Multiplicative.ofAdd 0 ↔ _
  by_cases ha : 0 < a.val
  · simp [ha]
  · rw [if_neg ha, iff_false_intro ha, iff_false]
    exact fun h => (one_ne_zero : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)

theorem realUnitSign_surjective : Function.Surjective realUnitSign := by
  intro z
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective z.toAdd
  have h : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases show a % 2 = 0 ∨ a % 2 = 1 by omega with h0 | h1
  · refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [map_one]
    change 0 = z.toAdd
    rw [← ha, ← ZMod.natCast_mod a 2, h0, Nat.cast_zero]
  · refine ⟨-1, ?_⟩
    apply Multiplicative.toAdd.injective
    change (if 0 < (-1 : ℝ) then (0 : ZMod 2) else 1) = z.toAdd
    rw [if_neg (by norm_num), ← ha, ← ZMod.natCast_mod a 2, h1, Nat.cast_one]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.realUnitSign_eq_one_iff
#print axioms GlobalTheory.Reciprocity.realUnitSign_surjective
