import GaloisForLFunctions.HTGeometry.Distinctions.BitCostOfAnEntireTable

/-!
# The rate when rank is unknown

Count all admissible tables over a labelled finite population. The sharp worst-case rate is a single ceiling applied to the log of a binomial partial sum.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

variable [Fintype X]

/-- Disjoint union over the actual rank, including rank zero. -/
def boundedTables (X : Type*) [Fintype X] (n : ℕ) :
    {M : Set (Set X) // cost M ≤ n} ≃
    Σ k : Fin (n+1), {M : Set (Set X) // cost M = k.val} where
  toFun M := ⟨⟨cost M.val,Nat.lt_succ_of_le M.property⟩,M.val,rfl⟩
  invFun p := ⟨p.2.val,p.2.property.le.trans (Nat.le_of_lt_succ p.1.isLt)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,b⟩,M,h⟩
    change cost M = k at h
    subst k
    rfl

theorem bounded_count (X : Type*) [Fintype X] (n : ℕ) :
    Fintype.card {M : Set (Set X) // cost M ≤ n} =
      ∑ k ∈ range (n+1), (2 ^ Fintype.card X : ℕ).choose k := by
  rw [Fintype.card_congr (boundedTables X n),Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k => (2 ^ Fintype.card X : ℕ).choose k)]
  exact Finset.sum_congr rfl (fun k _ => tables_count X k.val)

/-- Sharp worst-case bit count when the decoder knows only an upper
bound on rank. This includes the cost of specifying the rank itself. -/
theorem bounded_width (X : Type*) [Fintype X] (n b : ℕ) :
    Nonempty ({M : Set (Set X) // cost M ≤ n} ↪ Word b) ↔
      Nat.clog 2 (∑ k ∈ range (n+1), (2 ^ Fintype.card X : ℕ).choose k) ≤ b := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),← bounded_count X n]
  have g : Fintype.card (Word b) = 2 ^ b := by
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← g]
  exact ⟨fun ⟨e⟩ => Fintype.card_le_of_injective _ e.injective,
    Function.Embedding.nonempty_of_card_le⟩

#print axioms bounded_count
#print axioms bounded_width

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
