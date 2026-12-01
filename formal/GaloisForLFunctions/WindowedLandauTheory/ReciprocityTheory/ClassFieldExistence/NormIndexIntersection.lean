import Mathlib.GroupTheory.Index

/-! The equality of global and local norm indices forces saturation
of the subgroup of global norms inside the local norm intersection. -/

namespace GlobalTheory.Reciprocity

theorem eq_inf_of_norm_index {G : Type*} [CommGroup G] (U N B : Subgroup G)
    (hU : U ≤ N ⊓ B) (hN : N.index ≠ 0) (n : ℕ)
    (hbound : (B ⊔ N).index ≤ n) (hcount : n * U.relIndex B = N.index) :
    U = N ⊓ B := by
  have hprod : N.relIndex B * (B ⊔ N).index = N.index := by
    rw [← Subgroup.relIndex_sup_right, Subgroup.relIndex_mul_index le_sup_right]
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => hN (by simpa [hn] using hcount.symm)
  have hUB : U.relIndex B ≠ 0 := fun h => hN (by simpa [h] using hcount.symm)
  have hNB : 0 < N.relIndex B :=
    Nat.pos_of_ne_zero fun h => hN (by simpa [h] using hprod.symm)
  have h₁ : N.relIndex B ≤ U.relIndex B := by
    rw [← Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_le_of_le_left hU hUB
  have h₂ : U.relIndex B ≤ N.relIndex B := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [hcount, ← hprod, mul_comm n]
    exact Nat.mul_le_mul_left _ hbound
  have heq := le_antisymm h₂ h₁
  have hrel : U.relIndex (N ⊓ B) * N.relIndex B = U.relIndex B := by
    rw [← Subgroup.inf_relIndex_right N B, Subgroup.relIndex_mul_relIndex _ _ _ hU inf_le_right]
  rw [heq] at hrel
  exact le_antisymm hU (Subgroup.relIndex_eq_one.mp
    (Nat.eq_of_mul_eq_mul_right hNB (hrel.trans (one_mul _).symm)))

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.eq_inf_of_norm_index
