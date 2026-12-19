import GaloisForLFunctions.HTGeometry.Distinctions.TheFirstGapModuloTwo
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cost of fitting the signs at a first discrepancy

Read each weight with the sign predicted by one
smallest detector. Every joint cell contributes the
same positive integer. A weight pointing in the other
direction costs twice its magnitude in extra variation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


def volume (z : X → ℤ) := ∑ x, (z x).natAbs

def small (z : X → ℤ) (d : ℕ) := 2 * volume z < 3 * 2 ^ d

def predict (F : I → Setoid X) (z : X → ℤ) (A : Set I) (o x : X) :=
  Even (pattern F A o x).ncard ↔ 0 < total z (block F A o)

def score (z : X → ℤ) (p : X → Prop) (x : X) := if p x then z x else -z x

def bill (z : X → ℤ) (p : X → Prop) (x : X) : ℤ := (z x).natAbs - score z p x

omit [Fintype X] in
theorem free (z : X → ℤ) (p : X → Prop) (x : X) : 0 ≤ bill z p x := by
  unfold bill score
  split <;> omega

theorem volume_cast (z : X → ℤ) : (volume z : ℤ) = ∑ x, ((z x).natAbs : ℤ) :=
  Nat.cast_sum _ _

theorem count (C : Set X) : C.ncard = ∑ x, if x ∈ C then 1 else 0 := by
  have g : C = (↑(Finset.univ.filter fun x => x ∈ C) : Set X) := by
    ext x
    simp
  exact (congrArg Set.ncard g).trans ((Set.ncard_coe_finset _).trans (card_filter _ _))

theorem volume_size (z : X → ℤ) : (occupied z).ncard ≤ volume z := by
  rw [count,volume]
  apply sum_le_sum
  intro x _
  simp only [occupied,Set.mem_setOf_eq]
  split <;> omega

theorem score_cell (h : Exact F z A) (o : X) (D : Set A) :
    (∑ x ∈ univ.filter (fun x => pattern F A o x = D),
      score z (predict F z A o) x) = ((total z (block F A o)).natAbs : ℤ) := by
  let b := total z (block F A o)
  let P : Prop := (Even D.ncard ↔ 0 < b)
  have g : (∑ x ∈ univ.filter (fun x => pattern F A o x = D), z x) =
      if Even D.ncard then b else -b := by
    rw [sum_filter]
    exact h.essential.alternating _ _
  have k (x) (a : x ∈ univ.filter (fun x => pattern F A o x = D)) :
      predict F z A o x ↔ P := by
    rw [predict,(mem_filter.mp a).2]
  by_cases p : P
  · rw [sum_congr rfl (show ∀ x ∈ univ.filter (fun x => pattern F A o x = D),
        score z (predict F z A o) x = z x from fun x a => if_pos ((k x a).mpr p)),g]
    change (if Even D.ncard then b else -b) = (b.natAbs : ℤ)
    split
    next e => have := p.mp e; omega
    next e => have := mt p.mpr e; omega
  have l : ∀ x ∈ univ.filter (fun x => pattern F A o x = D),
      score z (predict F z A o) x = -z x := fun x a => if_neg (mt (k x a).mp p)
  rw [sum_congr rfl l,sum_neg_distrib,g]
  change -(if Even D.ncard then b else -b) = (b.natAbs : ℤ)
  split
  next e => have : ¬0 < b := fun q => p (iff_of_true e q); omega
  next e => have : 0 < b := by_contra fun q => p (iff_of_false e q); omega

theorem scored (h : Exact F z A) (o : X) :
    (∑ x, score z (predict F z A o) x) =
      ((2 ^ A.ncard * (total z (block F A o)).natAbs : ℕ) : ℤ) := by
  letI := h.1.fintype
  rw [← sum_fiberwise univ (pattern F A o),sum_congr rfl (fun D _ => score_cell h o D),
    sum_const,card_univ,Fintype.card_set,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
    nsmul_eq_mul,Nat.cast_mul]

theorem bill_total (h : Exact F z A) (o : X) :
    ∑ x, bill z (predict F z A o) x =
      (volume z : ℤ) - ((2 ^ A.ncard * (total z (block F A o)).natAbs : ℕ) : ℤ) := by
  unfold bill
  rw [sum_sub_distrib,scored h,volume_cast]


#print axioms free
#print axioms volume_cast
#print axioms count
#print axioms volume_size
#print axioms score_cell
#print axioms scored
#print axioms bill_total

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
