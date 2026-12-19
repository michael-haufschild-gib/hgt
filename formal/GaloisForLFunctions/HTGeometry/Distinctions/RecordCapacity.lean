import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-!
# Free records and the maximum number of distinguishable slots

A table is an unlabelled family of subsets. A nonempty row is free
when every reading on that row occurs in the table. Use all such rows
to identify a slot, with a blank as reference. Suppose identification
survives erasing any one free row. With k free rows and at most
2^(k-1) records there can be at most k(k-1)/2 slots. At equality,
two free rows contain each slot, and each free row determines the entire
record. No binary relation or operation on the rows enters the test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E : Type*} {C : Set (Set E)}

/-- The pattern a record shows on a region of the table. -/
def trace (p : Set E) (r : C) : Set p := {x | x.val ∈ r.val}

def Free (C : Set (Set E)) (p : Set E) : Prop :=
  p ∈ C ∧ p.Nonempty ∧ Function.Surjective (trace (C := C) p)

/-- The candidate underlying places are themselves records. -/
abbrev Place (C : Set (Set E)) := {p // Free C p}

def incident (C : Set (Set E)) (x : E) : Set (Place C) := {p | x ∈ p.val}

def observed (D : Set (Place C)) : Option E → Set (Place C)
  | none => ∅
  | some x => incident C x \ D

def Robust (C : Set (Set E)) : Prop :=
  ∀ D : Set (Place C), D.Subsingleton → Function.Injective (observed D)

theorem Robust.separates (h : Robust C) : Function.Injective (incident C) := by
  intro x y e
  exact Option.some.inj (h ∅ (fun _ p => p.elim)
    (show observed (C := C) ∅ (some x) = observed ∅ (some y) by rw [observed,observed,e]))

theorem Robust.detects (h : Robust C) (x : E) : (incident C x).Nontrivial := by
  by_contra k
  have u : (incident C x).Subsingleton := fun a p b q => by_contra fun n => k ⟨a,p,b,q,n⟩
  have l : observed (incident C x) (some x) = observed (incident C x) none := by
    rw [observed,observed,Set.sdiff_self]
  cases h _ u l

theorem Robust.erase (h : Robust C) (p : Place C) {x y : E}
    (e : ∀ q : Place C, q ≠ p → (x ∈ q.val ↔ y ∈ q.val)) : x = y := by
  apply Option.some.inj
  apply h {p} (fun _ a _ b => (Set.mem_singleton_iff.mp a).trans (Set.mem_singleton_iff.mp b).symm)
  ext q
  change (x ∈ q.val ∧ q ∉ ({p} : Set (Place C))) ↔ y ∈ q.val ∧ q ∉ ({p} : Set (Place C))
  exact and_congr_left fun k => e q (fun z => k z)

abbrev count (C : Set (Set E)) := Nat.card (Place C)

def Budget (C : Set (Set E)) : Prop := Nat.card C ≤ 2 ^ (count C - 1)

def Saturated (C : Set (Set E)) : Prop :=
  Robust C ∧ Budget C ∧ 2 * Nat.card E = count C * (count C - 1)

variable [Finite E]

theorem subsets (X : Type*) [Finite X] : Nat.card (Set X) = 2 ^ Nat.card X := by
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_set]

theorem free_capacity (p : Place C) : 2 ^ Nat.card p.val ≤ Nat.card C := by
  rw [← subsets]
  exact Nat.card_le_card_of_surjective _ p.property.2.2

theorem Budget.size (b : Budget C) (p : Place C) : Nat.card p.val ≤ count C - 1 :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((free_capacity p).trans b)

theorem Robust.width (r : Robust C) (x : E) : 2 ≤ Nat.card (incident C x) := by
  rw [Nat.card_coe_set_eq]
  exact Set.one_lt_ncard_iff_nontrivial.mpr (r.detects x)

/-- Count the occupied positions in both directions. -/
def transpose (C : Set (Set E)) :
    (Σ p : Place C, p.val) ≃ (Σ x : E, incident C x) where
  toFun z := ⟨z.2.val,z.1,z.2.property⟩
  invFun z := ⟨z.2.val,z.1,z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def entries (C : Set (Set E)) := Nat.card (Σ p : Place C, p.val)

theorem lower (r : Robust C) :
    2 * Nat.card E ≤ entries C ∧
      (2 * Nat.card E = entries C ↔ ∀ x, Nat.card (incident C x) = 2) := by
  letI := Fintype.ofFinite E
  have t : (∑ _x : E, (2 : ℕ)) = 2 * Nat.card E := by
    rw [Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul,
      Nat.cast_id,mul_comm]
  rw [entries,Nat.card_congr (transpose C),Nat.card_sigma,← t]
  constructor
  · exact Finset.sum_le_sum fun x _ => r.width x
  rw [Finset.sum_eq_sum_iff_of_le (fun x _ => r.width x)]
  simp only [Finset.mem_univ,true_implies,eq_comm]

theorem upper (b : Budget C) :
    entries C ≤ count C * (count C - 1) ∧
      (entries C = count C * (count C - 1) ↔ ∀ p : Place C, Nat.card p.val = count C - 1) := by
  letI := Fintype.ofFinite (Place C)
  have t : (∑ _p : Place C, (count C - 1)) = count C * (count C - 1) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
      ← Nat.card_eq_fintype_card]
  rw [entries,Nat.card_sigma,← t]
  constructor
  · exact Finset.sum_le_sum fun p _ => b.size p
  rw [Finset.sum_eq_sum_iff_of_le (fun p _ => b.size p)]
  simp only [Finset.mem_univ,true_implies]

theorem capacity (r : Robust C) (b : Budget C) :
    2 * Nat.card E ≤ count C * (count C - 1) :=
  (lower r).1.trans (upper b).1

namespace Saturated

variable (h : Saturated C)
include h

theorem two (x : E) : Nat.card (incident C x) = 2 :=
  (lower h.1).2.mp (le_antisymm (lower h.1).1 ((upper h.2.1).1.trans_eq h.2.2.symm)) x

theorem size (p : Place C) : Nat.card p.val = count C - 1 :=
  (upper h.2.1).2.mp (le_antisymm (upper h.2.1).1 (h.2.2.symm.trans_le (lower h.1).1)) p

theorem full (p : Place C) : Function.Bijective (trace (C := C) p.val) := by
  apply p.property.2.2.bijective_of_nat_card_le
  rw [subsets,h.size]
  exact h.2.1

theorem determines (p : Place C) {a b : Set E} (u : a ∈ C) (v : b ∈ C)
    (k : ∀ x ∈ p.val, x ∈ a ↔ x ∈ b) : a = b := by
  have e : trace p.val (⟨a,u⟩ : C) = trace p.val (⟨b,v⟩ : C) :=
    Set.ext fun x => k _ x.property
  exact congrArg Subtype.val ((h.full p).1 e)

end Saturated

#print axioms Robust.detects
#print axioms Robust.separates
#print axioms lower
#print axioms upper
#print axioms capacity
#print axioms Saturated.two
#print axioms Saturated.full
#print axioms Saturated.determines

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
