import GaloisForLFunctions.HTGeometry.Distinctions.AllSpectraOfOneGeometry

/-!
# Fixed-rank tables and the exact Hamming frontier

An arbitrary table at binary rank k is the same information as a k-subset of all addresses. The Walsh score of a proposed sparse mask gives its exact Hamming error on the original table.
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

variable [Fintype X] {n b : ℕ}

/-- Complete table recovery by an enumerated set of active modes. -/
def stored (M : Set (Set X)) := (dual M).toFinset

theorem stored_card (M : Set (Set X)) : (stored M).card = cost M := by
  rw [stored,Set.toFinset_card,count_dual,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

theorem restore (M : Set (Set X)) : dual (stored M) = M := by
  have t : (stored M : Set (Set X)) = dual M := by ext; simp [stored]
  rw [t,dual_twice]

theorem restore_list (Q : Finset (Set X)) : stored (dual (↑Q : Set (Set X))) = Q := by
  rw [stored,dual_twice]
  ext
  simp

theorem list_injective : Function.Injective (stored (X := X)) :=
  fun M N e => by rw [← restore M,e,restore]

/-- Every label set of the specified length occurs exactly once. -/
def lists (X : Type*) [Fintype X] (n : ℕ) :
    {M : Set (Set X) // cost M = n} ≃ {L : Finset (Set X) // L.card = n} where
  toFun M := ⟨stored M.val,(stored_card _).trans M.property⟩
  invFun L := ⟨dual L.val,by rw [← stored_card,restore_list,L.property]⟩
  left_inv M := Subtype.ext (restore M.val)
  right_inv L := Subtype.ext (restore_list L.val)

theorem tables_count (X : Type*) [Fintype X] (n : ℕ) :
    Fintype.card {M : Set (Set X) // cost M = n} = (2 ^ Fintype.card X : ℕ).choose n := by
  rw [Fintype.card_congr (lists X n),Fintype.card_finset_len,Fintype.card_set]

/-- A bound on the bit count for every table of a given pooled
binary rank, with the rank known to the receiver. -/
theorem table_width (X : Type*) [Fintype X] (n b : ℕ) :
    Nonempty ({M : Set (Set X) // cost M = n} ↪ Word b) ↔
    Tile.bits (2 ^ Fintype.card X) n ≤ b := by
  rw [Tile.bits,Nat.clog_le_iff_le_pow (by decide : 1 < 2),← tables_count X n]
  have g : Fintype.card (Word b) = 2 ^ b := by
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← g]
  exact ⟨fun ⟨e⟩ => Fintype.card_le_of_injective _ e.injective,
    Function.Embedding.nonempty_of_card_le⟩

/-- The allowed approximation set may be specified in the original
domain, for example by a constraint on an application-specific error. -/
theorem sparse_approximation (C : Set (Set (Set X))) (b : ℕ) :
    (∃ M ∈ C, cost M ≤ b) ↔ ∃ Q : Finset (Set X), Q.card ≤ b ∧ dual Q ∈ C := by
  constructor
  · rintro ⟨M,u,h⟩
    exact ⟨stored M,by rwa [stored_card],by rwa [restore]⟩
  rintro ⟨Q,k,z⟩
  exact ⟨_,z,by rwa [← stored_card,restore_list]⟩

/-- Every index selects the principal downset below it. -/
def dictionary (S T : Set X) := bit (Set.Iic T) S
def selector (Q : Finset (Set X)) (T : Set X) : ZMod 2 := if T ∈ Q then 1 else 0

theorem prediction_table (Q : Finset (Set X)) :
    Tile.prediction dictionary (selector Q) = bit (dual (↑Q : Set (Set X))) := by
  rw [dual_bit]
  funext S
  change ∑ T, selector Q T * dictionary S T = Tile.zeta _ S
  apply Finset.sum_congr rfl
  intro T _
  have e : S ∈ Set.Iic T ↔ S ⊆ T := Iff.rfl
  by_cases a : T ∈ Q <;> by_cases h : S ⊆ T <;> simp [selector,dictionary,bit,e,h,a]

theorem table_error (M : Set (Set X)) (Q : Finset (Set X)) :
    Tile.walsh (Tile.histogram dictionary (bit M)) (selector Q) =
      (2 : ℤ) ^ Fintype.card X - 2 * Tile.distance (bit M) (bit (dual (↑Q : Set (Set X)))) := by
  rw [Tile.walsh_distance,prediction_table,Fintype.card_set,Nat.cast_pow,Nat.cast_ofNat]

theorem rank_distortion (M : Set (Set X)) (b d : ℕ) :
    (∃ N : Set (Set X), cost N ≤ b ∧ Tile.distance (bit M) (bit N) ≤ d) ↔
      ∃ Q : Finset (Set X), Q.card ≤ b ∧
        (2 : ℤ) ^ Fintype.card X - 2 * d ≤ Tile.walsh (Tile.histogram dictionary (bit M)) (selector Q) := by
  constructor
  · rintro ⟨N,k,h⟩
    refine ⟨stored N,by rwa [stored_card],?_⟩
    rw [table_error,restore]
    omega
  rintro ⟨Q,k,l⟩
  rw [table_error] at l
  exact ⟨dual (↑Q : Set (Set X)),by rwa [← stored_card,restore_list],by omega⟩

#print axioms stored_card
#print axioms restore
#print axioms restore_list
#print axioms list_injective
#print axioms tables_count
#print axioms table_width
#print axioms sparse_approximation
#print axioms prediction_table
#print axioms table_error
#print axioms rank_distortion

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
