import GaloisForLFunctions.HTGeometry.Distinctions.TheStirlingCount
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Separating common copies from an observable difference

Two histograms of the same size have an integer difference with sum
zero. It determines both uniquely once the common copies are specified.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Lists

open Finset Gap

variable {X R : Type*} [Fintype X] [DecidableEq X] {m n r d : ℕ}
  {p q u : X → ℕ} {z : X → ℤ} {P : (X → ℤ) → Prop}

def gain (z : X → ℤ) : X → ℕ := fun x => (z x).toNat
def loss (z : X → ℤ) : X → ℕ := fun x => (-z x).toNat
def height (z : X → ℤ) := ∑ x, gain z x
def diff (p q : X → ℕ) : X → ℤ := fun x => (p x : ℤ) - q x
def shared (p q : X → ℕ) : X → ℕ := fun x => min (p x) (q x)

abbrev Hist (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) := (univ : Finset X).piAntidiag m

theorem entries : p ∈ Hist X m ↔ ∑ x, p x = m :=
  ⟨fun h => (mem_piAntidiag.mp h).1,fun e => mem_piAntidiag.mpr ⟨e,fun x _ => mem_univ x⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem cancel (p q : X → ℕ) :
    gain (diff p q) + shared p q = p ∧ loss (diff p q) + shared p q = q := by
  constructor <;> funext x <;> simp only [gain,loss,diff,shared,Pi.add_apply] <;> omega

omit [Fintype X] [DecidableEq X] in
theorem after_padding (z : X → ℤ) (u : X → ℕ) :
    diff (gain z + u) (loss z + u) = z ∧ shared (gain z + u) (loss z + u) = u := by
  constructor <;> funext x <;> simp only [gain,loss,diff,shared,Pi.add_apply] <;> omega

omit [DecidableEq X] in
theorem balanced (h : ∑ x, z x = 0) : (∑ x, loss z x) = height z := by
  have k : (∑ x, z x) = (↑(height z) : ℤ) - ↑(∑ x, loss z x) := by
    rw [height,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [gain,loss]; omega
  omega

omit [DecidableEq X] in
theorem volume_eq (h : ∑ x, z x = 0) : volume z = 2 * height z := by
  have e : volume z = ∑ x, (gain z x + loss z x) :=
    sum_congr rfl fun x _ => by simp only [gain,loss]; omega
  rw [e,sum_add_distrib,balanced h,two_mul]
  rfl

theorem height_decomposition (a : p ∈ Hist X m) (q : X → ℕ) :
    height (diff p q) + (∑ x, shared p q x) = m := by
  rw [height,← sum_add_distrib]
  exact (congrArg (fun f : X → ℕ => ∑ x, f x) (cancel p q).1).trans (entries.mp a)

theorem sum_diff (a : p ∈ Hist X m) (b : q ∈ Hist X m) :
    ∑ x, diff p q x = 0 := by
  unfold diff
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,entries.mp a,entries.mp b,sub_self]

theorem padded (h : ∑ x, z x = 0) (e : height z ≤ m) (b : u ∈ Hist X (m-height z)) :
    gain z + u ∈ Hist X m ∧ loss z + u ∈ Hist X m := by
  have l := Nat.add_sub_of_le e
  simp only [entries,Pi.add_apply,sum_add_distrib,entries.mp b,balanced h]
  exact ⟨l,l⟩

/-- All selected differences including those represented with common copies. -/
def visible (m : ℕ) (P : (X → ℤ) → Prop) : Finset (X → ℤ) :=
  (((Hist X m) ×ˢ (Hist X m)).image fun r => diff r.1 r.2).filter P

theorem actual (h : z ∈ visible m P) :
    P z ∧ (∑ x, z x) = 0 ∧ height z ≤ m := by
  obtain ⟨e,t⟩ := mem_filter.mp h
  obtain ⟨⟨p,q⟩,u,rfl⟩ := mem_image.mp e
  obtain ⟨a,b⟩ := mem_product.mp u
  exact ⟨t,sum_diff a b,(Nat.le_add_right _ _).trans_eq (height_decomposition a q)⟩

theorem visible_iff [Nonempty X] :
    z ∈ visible m P ↔ P z ∧ (∑ x, z x) = 0 ∧ height z ≤ m := by
  refine ⟨actual,fun ⟨t,h,e⟩ => mem_filter.mpr ⟨?_,t⟩⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let u := fun y => if y = x then m-height z else 0
  have b : u ∈ Hist X (m-height z) := entries.mpr (by simp [u])
  exact mem_image.mpr ⟨(_, _),mem_product.mpr (padded h e b),(after_padding z u).1⟩

#print axioms entries
#print axioms cancel
#print axioms after_padding
#print axioms balanced
#print axioms volume_eq
#print axioms height_decomposition
#print axioms sum_diff
#print axioms padded
#print axioms actual
#print axioms visible_iff

end Contrast.Lists

end GaloisForLFunctions.HTGeometry.Distinctions
