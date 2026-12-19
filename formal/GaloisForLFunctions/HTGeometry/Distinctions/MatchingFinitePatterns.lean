import GaloisForLFunctions.HTGeometry.Distinctions.SubstitutionOfOneAnswer

/-!
# Matching every finite answer pattern

Given one correct representative for each requested answer,
copy them into the mismatching positions. No operation spoils
a previously correct answer. Thus a missing finite pattern
rules out every copy between distinct questions.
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

theorem finite_match (k : ∀ i j, i ≠ j → Valid a (send i j)) (s : Seed U V)
    (p : Pattern a U) (h : W.Finite) :
    ∃ T, Pattern a T ∧ (∀ i ∈ W, i ∈ T ↔ i ∈ V) ∧
      ∀ i, (i ∈ U ↔ i ∈ V) → (i ∈ T ↔ i ∈ V) := by
  induction W,h using Set.Finite.induction_on with
  | empty => exact ⟨U,p,fun i t => (Set.notMem_empty i t).elim,fun _ t => t⟩
  | @insert i W _ _ ih =>
    obtain ⟨T,t,m,r⟩ := ih
    by_cases l : i ∈ T ↔ i ∈ V
    · refine ⟨T,t,?_,r⟩
      rintro z (g|g)
      · rw [show z = i from g]; exact l
      exact m z g
    obtain ⟨j,e,b⟩ := s i
    have q := (r j e).trans b
    have n : i ≠ j := fun d => l (by rwa [← d] at q)
    refine ⟨_,k _ _ n _ t,?_,?_⟩
    · rintro z (g|g)
      · rw [show z = i from g,Set.mem_preimage,sends]
        exact q
      have d : z ≠ i := fun e => l (e ▸ (m z g))
      rw [Set.mem_preimage,unchanged d]
      exact m z g
    intro z v
    have d : z ≠ i := fun e => l (e ▸ (r z v))
    rw [Set.mem_preimage,unchanged d]
    exact r z v

theorem no_copy [Finite Q] [Nontrivial Q] (d : Reduced a) (h : Symmetric a) :
    NoCopy a ↔ ¬ Function.Surjective (row a) := by
  constructor
  · intro k t
    obtain ⟨i,j,n⟩ := exists_pair_ne Q
    exact k _ _ n (fun _ _ => t _)
  intro k i j n l
  apply k
  intro V
  obtain ⟨U,p,s⟩ := seed d h V
  obtain ⟨T,m,q,_⟩ := finite_match (fun _ _ => h.copies n l) s p Set.finite_univ
  exact (Set.ext fun z => q z (Set.mem_univ _)) ▸ m

#print axioms finite_match
#print axioms no_copy

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
