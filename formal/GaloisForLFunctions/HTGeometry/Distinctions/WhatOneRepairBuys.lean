import GaloisForLFunctions.HTGeometry.Distinctions.TheErrorOfEveryParityPrediction

/-!
# Sharp Hamming distortion for a list of repair positions

A mask of area A containing H current mismatches reduces the distance by 2H − A. Point corrections give the exact rate in corrected locations for any error budget.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

variable [Fintype X] {R : Finset X}

/-- Toggle exactly the reported locations. -/
def flip (g : X → ZMod 2) (R : Finset X) (x : X) :=
  if x ∈ R then g x + 1 else g x

theorem in_errors {x : X} : x ∈ errors f g ↔ f x ≠ g x := by
  simp [errors]

theorem after_flip (f g : X → ZMod 2) (R : Finset X) :
    errors f (flip g R) = (errors f g \ R) ∪ (R \ errors f g) := by
  have t : (1 : ZMod 2) + 1 = 0 := by decide
  apply Finset.ext
  intro x
  simp only [mem_union,mem_sdiff,in_errors,flip]
  by_cases a : x ∈ R
  · rcases two_values (f x) with e|e <;> rcases two_values (g x) with k|k <;>
      simp [e,k,a,t]
  simp [a]

/-- The exact change in error after adding any mask, including a face
that crosses previous masks. -/
theorem gain (f g : X → ZMod 2) (R : Finset X) :
    distance f (flip g R) + 2 * (errors f g ∩ R).card = distance f g + R.card := by
  have d : Disjoint (errors f g \ R) (R \ errors f g) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  unfold distance
  rw [after_flip,card_union_of_disjoint d]
  have a := Finset.card_sdiff_add_card_inter (errors f g) R
  have b := Finset.card_sdiff_add_card_inter R (errors f g)
  rw [Finset.inter_comm R] at b
  omega

theorem complementary (f g : X → ZMod 2) :
    distance f g + distance f (flip g univ) = Fintype.card X := by
  have h := gain f g univ
  rw [Finset.inter_univ,card_univ] at h
  unfold distance at *
  omega

theorem distance_zero : distance f g = 0 ↔ f = g := by
  rw [distance,Finset.card_eq_zero]
  refine ⟨fun h => funext fun x => ?_,fun h => ?_⟩
  · by_contra n
    have t : x ∈ errors f g := in_errors.mpr n
    rw [h] at t
    exact Finset.notMem_empty _ t
  subst g
  exact Finset.ext fun x => by simp [in_errors]

theorem repair (h : R ⊆ errors f g) :
    distance f (flip g R) = distance f g - R.card := by
  have t : R \ errors f g = ∅ :=
    Finset.ext fun _ => ⟨fun e => ((mem_sdiff.mp e).2 (h (mem_sdiff.mp e).1)).elim,
      fun e => (Finset.notMem_empty _ e).elim⟩
  rw [distance,after_flip,t,Finset.union_empty,Finset.card_sdiff_of_subset h]
  rfl

theorem lossless (f g : X → ZMod 2) : flip g (errors f g) = f :=
  (distance_zero.mp ((repair (Finset.Subset.refl _)).trans (Nat.sub_self _))).symm

/-- Arbitrary repairs cannot beat the exact number of mismatches
outside the allowed distortion. Any subset of mismatches of that
cardinality attains the optimum. -/
theorem repairs_iff :
    (∃ R : Finset X, R.card ≤ r ∧ distance f (flip g R) ≤ d) ↔ distance f g ≤ r + d := by
  constructor
  · rintro ⟨R,b,t⟩
    have a := gain f g R
    have k : (errors f g ∩ R).card ≤ R.card :=
      Finset.card_le_card fun _ h => (mem_inter.mp h).2
    omega
  intro h
  obtain ⟨R,l,b⟩ := Finset.exists_subset_card_eq (show distance f g - d ≤ (errors f g).card
    from Nat.sub_le _ _)
  refine ⟨R,by omega,?_⟩
  rw [repair l,b]
  omega

/-- The complement bit guarantees that at most half the positions
of a tile need a repair. -/
theorem oriented (f g : X → ZMod 2) :
    ∃ q ∈ ({g,flip g univ} : Set (X → ZMod 2)),
      distance f q ≤ Fintype.card X / 2 ∧
      distance f q = min (distance f g) (distance f (flip g univ)) := by
  have k := complementary f g
  rcases le_total (distance f g) (distance f (flip g univ)) with p|p
  · exact ⟨g,.inl rfl,by omega,(min_eq_left p).symm⟩
  exact ⟨flip g univ,.inr rfl,by omega,(min_eq_right p).symm⟩

#print axioms in_errors
#print axioms after_flip
#print axioms gain
#print axioms complementary
#print axioms distance_zero
#print axioms repair
#print axioms lossless
#print axioms repairs_iff
#print axioms oriented

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
