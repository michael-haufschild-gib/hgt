import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.End

/-! Each successive image of a finite additive group under an endomorphism
loses at most the size of the kernel. For a nilpotent endomorphism this
bounds the group cardinality by a power of the index of the image. -/

namespace UpperTheory.V.FW

private theorem card_le_card_ker_mul_card_map {V : Type*} [AddCommGroup V] [Finite V]
    (T : V →+ V) (H : AddSubgroup V) :
    Nat.card H ≤ Nat.card T.ker * Nat.card (H.map T) := by
  let f := T.comp H.subtype
  have hcard : Nat.card f.ker * Nat.card (H.map T) = Nat.card H := by
    have hf : f.range = H.map T := by
      rw [show f = T.comp H.subtype from rfl, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
    rw [← hf, ← AddSubgroup.index_ker]
    exact f.ker.card_mul_index
  have hker : Nat.card f.ker ≤ Nat.card T.ker :=
    Nat.card_le_card_of_injective
      (fun x : f.ker => (⟨x.val.val, x.2⟩ : T.ker))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : T.ker => x.val) h)))
  exact hcard.ge.trans (Nat.mul_le_mul_right _ hker)

theorem nilCard {V : Type*} [AddCommGroup V] [Finite V]
    (T : AddMonoid.End V) (N : ℕ) (hN : T ^ N = 0) :
    Nat.card V ≤ (AddMonoidHom.range T).index ^ N := by
  let K := Nat.card (AddMonoidHom.ker T)
  let I (n : ℕ) := AddMonoidHom.range (T ^ n)
  have hstep (n : ℕ) : Nat.card (I n) ≤ K * Nat.card (I (n + 1)) := by
    have he : (I n).map T = I (n + 1) := by
      change (AddMonoidHom.range (T ^ n)).map T = AddMonoidHom.range (T ^ (n + 1))
      rw [AddMonoidHom.map_range, pow_succ']
      rfl
    exact he ▸ card_le_card_ker_mul_card_map T (I n)
  have hcard (n : ℕ) : Nat.card V ≤ K ^ n * Nat.card (I n) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact Nat.card_le_card_of_injective
        (fun x : V => (⟨x, x, by rw [pow_zero]; rfl⟩ : I 0))
        (fun _ _ h => congrArg Subtype.val h)
    | succ n ih =>
      exact ih.trans ((Nat.mul_le_mul_left (K ^ n) (hstep n)).trans_eq
        (by rw [pow_succ, mul_assoc]))
  have hlast : Nat.card (I N) = 1 := by
    change Nat.card ↥(AddMonoidHom.range (T ^ N)) = 1
    have h0 : (T ^ N : AddMonoid.End V) = (0 : V →+ V) := hN
    exact congrArg (fun f : V →+ V => Nat.card f.range) h0 |>.trans
      (by rw [AddMonoidHom.range_zero, AddSubgroup.card_bot])
  have hK : (AddMonoidHom.range T).index = K := AddSubgroup.index_range
  simpa only [hlast, mul_one, hK] using hcard N

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.nilCard
