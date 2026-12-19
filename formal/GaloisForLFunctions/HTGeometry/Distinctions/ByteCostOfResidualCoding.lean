import GaloisForLFunctions.HTGeometry.Distinctions.EnumeratingTheMaskLabels

/-!
# Exact distortion at fixed wire cost

Residual positions are enumerated by binomial ranks. Flipping at most half the tile makes the residual payload monotone, so an initial Hamming comparison certifies domination at every budget.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

variable {m a' e e' : ℕ}

/-- Bytes for the residual count. Zero is recorded in the model tag. -/
def countBytes (r : ℕ) := if r = 0 then 0 else if r < 128 then 1 else 2

/-- Cost given a model header of h bytes, l bits of labels and r
repairs in a tile of length n. The two bit fields are rounded together. -/
def bytes (n h l r : ℕ) := h + countBytes r + (l + bits n r + 7) / 8

theorem count_mono {r s : ℕ} (h : r ≤ s) : countBytes r ≤ countBytes s := by
  unfold countBytes
  split_ifs <;> omega

theorem bits_mono {r s : ℕ} (h : r ≤ s) (k : s ≤ n / 2) : bits n r ≤ bits n s := by
  apply Nat.clog_mono_right
  induction s,h using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left k)

theorem bytes_mono {r s h l : ℕ} (u : r ≤ s) (v : s ≤ n / 2) :
    bytes n h l r ≤ bytes n h l s := by
  have a := count_mono u
  have q := bits_mono u v
  unfold bytes
  exact Nat.add_le_add (by omega) (Nat.div_le_div_right (by omega))

/-- Both the tag and repair count are included. The label alphabet need
not coincide with the tile, for example when ternary faces are used. -/
def price (n m t e d : ℕ) :=
  bytes n (1 + if t < 15 then 0 else if t < 143 then 1 else 2) (bits m t) (e - d)

/-- Any predictor with at most the same initial error dominates another
of the same kind and number of labels, at every distortion budget. -/
theorem discard {d m t : ℕ} (u : e' ≤ e) (v : e ≤ n / 2) :
    price n m t e' d ≤ price n m t e d :=
  bytes_mono (by omega : e' - d ≤ e - d) (by omega)

/-- Domination holds with arbitrary model bit counts, including
variable headers, when all model bits are counted before rounding. -/
theorem dominates {l l' : ℕ} (p : l' ≤ l) (u : e' ≤ e) (v : e ≤ n / 2) :
    bytes n 0 l' (e' - d) ≤ bytes n 0 l (e - d) := by
  apply le_trans (bytes_mono (h := 0) (l := l') (by omega : e' - d ≤ e - d)
    (by omega : e - d ≤ n / 2))
  unfold bytes
  exact Nat.add_le_add le_rfl (Nat.div_le_div_right (by omega))

variable [Fintype X]

/-- The exact feasibility frontier for a fixed predictor. The model
header and label cost are arbitrary fixed overheads. -/
theorem for_prediction {h l : ℕ} :
    (∃ R : Finset X, R.card ≤ Fintype.card X / 2 ∧
      bytes (Fintype.card X) h l R.card ≤ b ∧ distance f (flip g R) ≤ d) ↔
    distance f g - d ≤ Fintype.card X / 2 ∧
      bytes (Fintype.card X) h l (distance f g - d) ≤ b := by
  constructor
  · rintro ⟨R,v,w,z⟩
    have k : distance f g ≤ R.card + d := repairs_iff.mp ⟨R,le_rfl,z⟩
    exact ⟨by omega,(bytes_mono (by omega : distance f g - d ≤ R.card) v).trans w⟩
  rintro ⟨v,w⟩
  obtain ⟨R,u,k⟩ := repairs_iff.mpr (show distance f g ≤ distance f g - d + d by omega)
  exact ⟨R,u.trans v,(bytes_mono u v).trans w,k⟩

theorem tile_frontier (f : X → ZMod 2) (A : Set (X → ZMod 2)) (m t d b : ℕ) :
    (∃ g ∈ A, ∃ R : Finset X, R.card ≤ Fintype.card X / 2 ∧
      bytes (Fintype.card X) (1 + if t < 15 then 0 else if t < 143 then 1 else 2)
        (bits m t) R.card ≤ b ∧ distance f (flip g R) ≤ d) ↔
    ∃ g ∈ A, distance f g - d ≤ Fintype.card X / 2 ∧
      price (Fintype.card X) m t (distance f g) d ≤ b := by
  simp only [for_prediction,price]

#print axioms count_mono
#print axioms bits_mono
#print axioms bytes_mono
#print axioms discard
#print axioms dominates
#print axioms for_prediction
#print axioms tile_frontier

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
