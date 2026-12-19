import GaloisForLFunctions.HTGeometry.Distinctions.FourQuestions

/-!
# Parity of a four-question table

The two splits agree on a row precisely when its number
of affirmative answers is even. Thus the coincidence has
a test that does not refer to the choice of pairs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem two_count (U : Set Q) (d : i ≠ j) :
    (U ∩ {i,j}).ncard ≤ 2 := by
  simpa only [Set.ncard_pair d] using
    (Set.ncard_le_ncard (show U ∩ {i,j} ⊆ ({i,j} : Set Q) from Set.inter_subset_right))

theorem one_yes (U : Set Q) (d : i ≠ j) :
    (¬ (i ∈ U ↔ j ∈ U)) ↔ (U ∩ {i,j}).ncard = 1 := by
  by_cases l : i ∈ U <;> by_cases r : j ∈ U
  · have e : U ∩ {i,j} = {i,j} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind only
    simp only [e,Set.ncard_pair d,l,r]
    decide
  · have e : U ∩ {i,j} = {i} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind only
    simp [e,l,r]
  · have e : U ∩ {i,j} = {j} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind only
    simp [e,l,r]
  have e : U ∩ {i,j} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false]
    grind only
  simp [e,l,r]

theorem Four.sum (h : Four i j p q) (U : Set Q) :
    (U ∩ {i,j}).ncard + (U ∩ {p,q}).ncard = U.ncard := by
  have t : Disjoint (U ∩ {i,j}) (U ∩ {p,q}) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right h.1.disjoint
  rw [← Set.ncard_union_eq t,← Set.inter_union_distrib_left,h.2,Set.inter_univ]

def OddRow (a : Q → Set X) := ∃ x, (row a x).ncard = 1 ∨ (row a x).ncard = 3

theorem Four.parity (h : Four i j p q) :
    split a i j = split a p q ↔ ¬ OddRow a := by
  rw [Set.ext_iff,OddRow,not_exists]
  apply forall_congr'
  intro x
  change ((¬ (i ∈ row a x ↔ j ∈ row a x)) ↔ (¬ (p ∈ row a x ↔ q ∈ row a x))) ↔ _
  rw [one_yes _ h.1.1,one_yes _ h.1.2.1,← h.sum (row a x)]
  have l := two_count (row a x) h.1.1
  have r := two_count (row a x) h.1.2.1
  omega

theorem no_coincidence [Finite Q] [Nontrivial Q] (d : Reduced a) (h : Symmetric a) :
    NoCoincidence a ↔ (Nat.card Q = 4 → OddRow a) := by
  constructor
  · intro k c
    obtain ⟨i,j,p,q,t⟩ := four_of_count c
    exact by_contra fun z => k i j p q t.1 (t.parity.mpr z)
  intro k i j p q s e
  have t := exhaustive d h s e
  exact t.parity.mp e (k t.count)

#print axioms two_count
#print axioms one_yes
#print axioms Four.sum
#print axioms Four.parity
#print axioms no_coincidence

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
