import GaloisForLFunctions.HTGeometry.Distinctions.Multiplicity
import GaloisForLFunctions.HTGeometry.Distinctions.FiniteCancellation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype

/-!
# Motion of a first distinction with a marked answer

Mark one of the answers. The states with the same multiplicities
form one orbit. The least changes of answer in that orbit are
precisely the edges of its Johnson graph. The number of places
changing is twice the distance parameter.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset

abbrev State (X : Type*) (k : ℕ) := {s : Finset X // s.card = k}

variable {X : Type*} {k : ℕ}

def answer (s : State X k) := question (s.val : Set X)

theorem population (s t : State X k) : EqualMass (answer t) (answer s) := by
  obtain ⟨e,i⟩ := Equiv.Perm.exists_map_finset_eq s.val t.val (s.property.trans t.property.symm)
  apply equalMass_iff.mpr
  refine ⟨e.symm,funext fun x => propext ?_⟩
  change x ∈ t.val ↔ e.symm x ∈ s.val
  rw [← i,mem_map_equiv]

theorem states [Fintype X] (k : ℕ) :
    Fintype.card (State X k) = (Fintype.card X).choose k :=
  Fintype.card_finset_len _

theorem inhabited [Fintype X] (l : k ≤ Fintype.card X) : Nonempty (State X k) := by
  obtain ⟨s,_,h⟩ := exists_subset_card_eq (s := (univ : Finset X)) (by rwa [card_univ] : k ≤ _)
  exact ⟨s,h⟩

theorem possible [Finite X] (s t : State X k) :
    Possible (answer s) (changed (answer s) (answer t)) :=
  ((population s t).local_cofinite True inferInstance).possible

variable [DecidableEq X]

def gap (s t : State X k) := (s.val \ t.val).card

theorem gap_add (s t : State X k) :
    gap s t + (s.val ∩ t.val).card = k :=
  (card_sdiff_add_card_inter _ _).trans s.property

theorem gap_comm (s t : State X k) : gap s t = gap t s := by
  have w := gap_add t s
  rw [inter_comm] at w
  exact Nat.add_right_cancel ((gap_add s t).trans w.symm)

theorem gap_le (s t : State X k) : gap s t ≤ k :=
  Nat.le.intro (gap_add _ _)

theorem gap_zero (s t : State X k) : gap s t = 0 ↔ s = t := by
  rw [gap,card_eq_zero,sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h
    (t.property.trans s.property.symm).le),by rintro rfl; exact Subset.rfl⟩

theorem union_card (s t : State X k) : (s.val ∪ t.val).card = k + gap s t := by
  have g := gap_add s t
  have h := card_union_add_card_inter s.val t.val
  rw [s.property,t.property] at h
  omega

theorem gap_bound [Fintype X] (s t : State X k) : k + gap s t ≤ Fintype.card X :=
  union_card s t ▸ card_le_univ (s.val ∪ t.val)

theorem footprint (s t : State X k) : changed (answer s) (answer t) =
    (↑((s.val \ t.val) ∪ (t.val \ s.val)) : Set X) := by
  ext x
  change ((x ∈ t.val) ≠ (x ∈ s.val)) ↔ x ∈ (_ ∪ _ : Finset X)
  rw [ne_eq,eq_iff_iff,mem_union,mem_sdiff,mem_sdiff]
  tauto

theorem size (s t : State X k) :
    (changed (answer s) (answer t)).ncard = 2 * gap s t := by
  have d : Disjoint (s.val \ t.val) (t.val \ s.val) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (mem_sdiff.mp j).1
  rw [footprint,Set.ncard_coe_finset,card_union_of_disjoint d]
  change gap s t + gap t s = _
  rw [gap_comm t,two_mul]

theorem first {s t : State X k} (n : s ≠ t) : First (answer s) := by
  have g {a b : State X k} (l : a ≠ b) : ∃ x, x ∈ a.val ∧ x ∉ b.val := by
    obtain ⟨x,i⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt (gap_zero a b).mp l))
    exact ⟨x,mem_sdiff.mp i⟩
  obtain ⟨x,i,_⟩ := g n
  obtain ⟨y,_,j⟩ := g n.symm
  exact question_first.mpr ⟨⟨_,i⟩,y,j⟩

theorem elementary (s t : State X k) :
    Elementary (answer s) (changed (answer s) (answer t)) ↔ gap s t = 1 := by
  constructor
  · intro e
    obtain ⟨a,b,n,w⟩ := elementary_iff.mp e
    have m : a ≠ b := fun i => n (congrArg _ i)
    have h := size s t
    rw [w,Set.ncard_pair m] at h
    omega
  intro g
  obtain ⟨a,i⟩ := card_eq_one.mp g
  obtain ⟨b,j⟩ := card_eq_one.mp ((gap_comm t s).trans g)
  have h : a ∈ s.val \ t.val := by rw [i]; exact mem_singleton_self _
  have l : b ∈ t.val \ s.val := by rw [j]; exact mem_singleton_self _
  refine elementary_iff.mpr ⟨a,b,fun e => (mem_sdiff.mp l).2 (Eq.mp e (mem_sdiff.mp h).1),?_⟩
  rw [footprint,i,j]
  ext x
  change x ∈ ({a} ∪ {b} : Finset X) ↔ _
  rw [mem_union,mem_singleton,mem_singleton]
  exact Iff.rfl

theorem multiplicities [Finite X] (s t : State X k) (n : s ≠ t) :
    Nat.card (Assembly (answer s) (changed (answer s) (answer t))) = (gap s t).factorial ∧
    Nat.card (Actual (answer s) (changed (answer s) (answer t))) = (gap s t).factorial ^ 2 := by
  rw [(first n).history_size (possible s t),(first n).full_size (possible s t),
    size,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨rfl,rfl⟩

#print axioms population
#print axioms possible
#print axioms gap_zero
#print axioms size
#print axioms elementary
#print axioms multiplicities

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
