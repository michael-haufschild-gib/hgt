import GaloisForLFunctions.HTGeometry.Distinctions.LocalGenerator

/-!
# Incidence factors the elementary step between successive populations

The number of common deletions or additions is an entry of a
Gram matrix. These two counts give adjacent factorizations of
the same generator with a scalar shift.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [DecidableEq X] {k i : ℕ}

def below (A : Finset X) (i : ℕ) : {s : State X i // s.val ⊆ A} ≃ ↥(A.powersetCard i) where
  toFun s := ⟨s.val.val,mem_powersetCard.mpr ⟨s.property,s.val.property⟩⟩
  invFun s := ⟨⟨s.val,(mem_powersetCard.mp s.property).2⟩,(mem_powersetCard.mp s.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def inc (X : Type*) [DecidableEq X] (k i : ℕ) :
    Matrix (State X k) (State X i) ℂ :=
  Matrix.of fun s t => if t.val ⊆ s.val then 1 else 0

abbrev raise (X : Type*) [DecidableEq X] (k : ℕ) := inc X (k + 1) k

theorem inc_at (s : State X k) (t : State X i) :
    inc X k i s t = if t.val ⊆ s.val then 1 else 0 := rfl

theorem adj_at (s : State X k) (t : State X i) :
    (inc X k i)ᴴ t s = if t.val ⊆ s.val then 1 else 0 := by
  rw [Matrix.conjTranspose_apply,inc_at]
  split <;> simp only [star_one,star_zero]

variable [Fintype X]

theorem below_count (A : Finset X) (i : ℕ) :
    Fintype.card {s : State X i // s.val ⊆ A} = A.card.choose i := by
  rw [Fintype.card_congr (below A i),Fintype.card_coe,card_powersetCard]

def above (A : Finset X) (l : A.card ≤ i) :
    {s : State X i // A ⊆ s.val} ≃ ↥(Aᶜ.powersetCard (i - A.card)) := by
  let f : {s : State X i // A ⊆ s.val} → ↥(Aᶜ.powersetCard (i - A.card)) :=
    fun s => ⟨s.val.val \ A,mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,
      by rw [card_sdiff_of_subset s.property,s.val.property]⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t e
    have a : s.val.val \ A = t.val.val \ A := congrArg Subtype.val e
    refine Subtype.ext (Subtype.ext ?_)
    exact (union_sdiff_of_subset s.property).symm.trans (by rw [a,union_sdiff_of_subset t.property])
  rintro ⟨B,h⟩
  obtain ⟨u,j⟩ := mem_powersetCard.mp h
  have d : Disjoint A B := disjoint_left.mpr fun _ a b => mem_compl.mp (u b) a
  have c : (A ∪ B).card = i := by rw [card_union_of_disjoint d,j,Nat.add_sub_of_le l]
  refine ⟨⟨⟨A ∪ B,c⟩,fun _ m => mem_union.mpr (.inl m)⟩,Subtype.ext ?_⟩
  change (A ∪ B) \ A = B
  ext x
  rw [mem_sdiff,mem_union]
  exact ⟨fun g => g.1.resolve_left g.2,fun g => ⟨.inr g,mem_compl.mp (u g)⟩⟩

theorem above_count (A : Finset X) (i : ℕ) :
    Fintype.card {s : State X i // A ⊆ s.val} =
      if A.card ≤ i then (Fintype.card X - A.card).choose (i - A.card) else 0 := by
  split
  · next h => rw [Fintype.card_congr (above A h),Fintype.card_coe,card_powersetCard,card_compl]
  next h =>
    exact Fintype.card_eq_zero_iff.mpr ⟨fun s => h ((card_le_card s.property).trans_eq s.val.property)⟩

theorem indicator_product {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : r ↔ p ∧ q) :
    (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if r then 1 else 0 := by
  by_cases a : p <;> by_cases b : q <;> simp [h,a,b]

theorem common_lower (s t : State X k) (i : ℕ) :
    (inc X k i * (inc X k i)ᴴ) s t = (((s.val ∩ t.val).card.choose i : ℕ) : ℂ) := by
  rw [Matrix.mul_apply,← below_count,← sum_test]
  apply sum_congr rfl
  intro u _
  rw [inc_at,adj_at]
  exact indicator_product subset_inter_iff

theorem common_upper (s t : State X k) (i : ℕ) :
    ((inc X i k)ᴴ * inc X i k) s t =
      (Fintype.card {u : State X i // s.val ∪ t.val ⊆ u.val} : ℂ) := by
  rw [Matrix.mul_apply,← sum_test]
  apply sum_congr rfl
  intro u _
  rw [adj_at,inc_at]
  exact indicator_product union_subset_iff

theorem lower_gram :
    raise X k * (raise X k)ᴴ = ((k + 1 : ℕ) : ℂ) • (1 : Kernel X (k+1)) + step X (k+1) ℂ := by
  apply Matrix.ext
  intro s t
  rw [raise,common_lower,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,step_at,smul_eq_mul]
  simp only [← gap_zero]
  have m := gap_add s t
  by_cases e : gap s t = 0
  · have l : (s.val ∩ t.val).card = k + 1 := by omega
    rw [l,Nat.choose_symm_add,Nat.choose_one_right,if_pos e,if_neg (by omega),mul_one,add_zero]
  rw [if_neg e,mul_zero,zero_add]
  by_cases n : gap s t = 1
  · rw [if_pos n,show (s.val ∩ t.val).card = k by omega,Nat.choose_self,Nat.cast_one]
  rw [if_neg n,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem upper_gram :
    (raise X k)ᴴ * raise X k = ((Fintype.card X - k : ℕ) : ℂ) •
      (1 : Kernel X k) + step X k ℂ := by
  apply Matrix.ext
  intro s t
  rw [raise,common_upper,above_count,union_card,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,step_at,smul_eq_mul]
  simp only [← gap_zero]
  by_cases e : gap s t = 0
  · rw [e,if_pos (by omega),if_pos rfl,if_neg (by decide : ¬(0 : ℕ) = 1),
      Nat.add_zero,show k + 1 - k = 1 by omega,Nat.choose_one_right,mul_one,add_zero]
  rw [if_neg e,mul_zero,zero_add]
  by_cases n : gap s t = 1
  · rw [if_pos n,n,if_pos le_rfl,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one]
  rw [if_neg n,if_neg (by omega),Nat.cast_zero]

#print axioms below_count
#print axioms above_count
#print axioms common_lower
#print axioms common_upper
#print axioms lower_gram
#print axioms upper_gram

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
