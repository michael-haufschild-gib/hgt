import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Residue rows with no subset in the middle half

If no subset sum reaches the middle half of the residue interval,
positive and negative representatives each have total magnitude below
one quarter turn. This forces many small coefficients across a table.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset

variable {p N : ℕ} [NeZero p]

/-- The corresponding unit phase has nonpositive real part. -/
def Middle (x : ZMod p) : Prop := p ≤ 4*x.val ∧ 4*x.val ≤ 3*p

/-- Distance of a residue from zero, measured in integral steps. -/
def steps (x : ZMod p) := min x.val (-x).val

theorem middle_neg (x : ZMod p) : Middle (-x) ↔ Middle x := by
  unfold Middle
  by_cases e : x = 0
  · rw [e,neg_zero]
  haveI : NeZero x := ⟨e⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := x.val_lt
  omega

variable {I : Type*}

/-- No wrap is possible before passing through the forbidden arc. -/
private theorem short_sum (v : I → ZMod p)
    (h : ∀ S : Finset I, ¬Middle (∑ i ∈ S, v i)) (S : Finset I)
    (d : ∀ i ∈ S, 4*(v i).val < p) : 4*(∑ i ∈ S, (v i).val) < p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using NeZero.pos p
  | @insert i S hi ih =>
    have a := d i (mem_insert_self _ _)
    have b := ih (fun j hj => d j (mem_insert_of_mem hj))
    have bound : 4*(∑ j ∈ insert i S, (v j).val) < 2*p := by
      rw [sum_insert hi]
      omega
    have e : ((∑ j ∈ insert i S, (v j).val : ℕ) : ZMod p) = ∑ j ∈ insert i S, v j := by
      simp only [Nat.cast_sum,ZMod.natCast_zmod_val]
    have g := h (insert i S)
    rw [← e,Middle,ZMod.val_natCast_of_lt (by omega)] at g
    omega

theorem row_steps [Fintype I] (v : I → ZMod p)
    (h : ∀ S : Finset I, ¬Middle (∑ i ∈ S, v i)) :
    2*(∑ i, steps (v i)) < p := by
  let pos (i : I) := 4*(v i).val < p
  have dec : DecidablePred pos := fun i => Nat.decLt _ _
  have a := short_sum v h (univ.filter pos) (fun _ hi => (mem_filter.mp hi).2)
  have neg (S : Finset I) : ¬Middle (∑ i ∈ S, -v i) := by
    rw [sum_neg_distrib,middle_neg]
    exact h S
  have b := short_sum (fun i => -v i) neg (univ.filter (fun i => ¬pos i)) (by
    intro i hi
    have lo : ¬4*(v i).val < p := (mem_filter.mp hi).2
    have u := h {i}
    rw [sum_singleton,Middle] at u
    by_cases e : v i = 0
    · rw [e,neg_zero,ZMod.val_zero]
      simpa using NeZero.pos p
    haveI : NeZero (v i) := ⟨e⟩
    rw [ZMod.val_neg_of_ne_zero]
    omega)
  have c := sum_le_sum (s := univ.filter pos) (fun i _ => min_le_left (v i).val (-v i).val)
  have d := sum_le_sum (s := univ.filter (fun i => ¬pos i))
    (fun i _ => min_le_right (v i).val (-v i).val)
  rw [← sum_filter_add_sum_filter_not univ pos]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add c d)) (by omega)

abbrev Edge (N : ℕ) := Fin N × Fin N

/-- Residues within a 1/N fraction of a turn of zero. -/
def small (N p : ℕ) [NeZero p] := univ.filter (fun x : ZMod p => steps x * N ≤ p)

theorem small_card (h : 0 < N) (l : N ≤ p) : (small N p).card*N ≤ 4*p := by
  let S := (range (p/N+1)).image (fun n : ℕ => (n : ZMod p))
  have c : S.card ≤ p/N+1 := card_image_le.trans_eq (card_range _)
  have sub : small N p ⊆ S ∪ S.image Neg.neg := by
    intro x hx
    have b := (Nat.le_div_iff_mul_le h).mpr (mem_filter.mp hx).2
    unfold steps at b
    rcases min_le_iff.mp b with a|a
    · exact mem_union_left _ (mem_image.mpr
        ⟨x.val,mem_range.mpr (Nat.lt_succ_of_le a),x.natCast_zmod_val⟩)
    exact mem_union_right _ (mem_image.mpr ⟨-x,mem_image.mpr
      ⟨(-x).val,mem_range.mpr (Nat.lt_succ_of_le a),(-x).natCast_zmod_val⟩,neg_neg x⟩)
  have j := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add c (card_image_le.trans c)))
  have r := Nat.mul_le_mul_right N j
  rw [add_mul,add_mul,one_mul] at r
  have := Nat.div_mul_le_self p N
  omega

/-- Every table failing the star-subset test has at least half its
entries in the short interval, even when the modulus is composite. -/
theorem many_small (v : Edge N → ZMod p)
    (h : ∀ i, ∀ S : Finset (Fin N), ¬Middle (∑ j ∈ S, v (i,j))) :
    N*N ≤ 2*(univ.filter fun e => v e ∈ small N p).card := by
  let big := univ.filter (fun e => v e ∉ small N p)
  have a : 2*(∑ e, steps (v e)) ≤ N*p := by
    rw [Fintype.sum_prod_type,mul_sum]
    exact (sum_le_sum (fun i _ => (row_steps (fun j => v (i,j)) (h i)).le)).trans_eq
      (by simp)
  have b : big.card*p ≤ (∑ e, steps (v e))*N := by
    calc
      _ = ∑ _e ∈ big, p := by simp
      _ ≤ ∑ e ∈ big, steps (v e)*N := sum_le_sum fun e he => by
        have d := (mem_filter.mp he).2
        exact le_of_not_ge (fun t => d (mem_filter.mpr ⟨mem_univ _,t⟩))
      _ ≤ ∑ e, steps (v e)*N := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := (sum_mul _ _ _).symm
  have c : 2*big.card ≤ N*N := by
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos p)
    calc
      _ = 2*(big.card*p) := mul_assoc _ _ _
      _ ≤ 2*((∑ e, steps (v e))*N) := Nat.mul_le_mul_left _ b
      _ = 2*(∑ e, steps (v e))*N := (mul_assoc _ _ _).symm
      _ ≤ N*p*N := Nat.mul_le_mul_right _ a
      _ = _ := by ring
  have eq := card_filter_add_card_filter_not (s := univ) (fun e => v e ∈ small N p)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin] at eq
  unfold big at c
  omega

#print axioms row_steps
#print axioms small_card
#print axioms many_small

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
