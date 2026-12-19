import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingTheLeastFamily

/-!
# First motions and compatibility from a least family

Complete a sparse table using only its order of profiles.
The completion removes precisely the maps that are not onto.
It changes none of the first motions or the rules for combining
their answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

variable {J : Set (Set Y)} {D P : Set X} {v : X ≃ Y} {φ ψ ξ : X → X}

open Bases

theorem Sparse.first (h : Sparse H) :
    FirstMove H φ ↔ FirstMove (generate (Entails H)) φ := by
  by_cases n : Nonempty X
  · obtain ⟨_,_,_,a,b⟩ := h.model n
    rw [← transported_iff a,Bases.sparse_first,transported_iff b]
  have a : φ = id := funext fun x => (n ⟨x⟩).elim
  exact iff_of_false (fun k => k.2.1 a) (fun k => k.2.1 a)

theorem Sparse.onto (h : Sparse H) (m : Admissible H φ) :
    Admissible (generate (Entails H)) φ ↔ Function.Surjective φ := by
  by_cases n : Nonempty X
  · obtain ⟨_,_,e,a,b⟩ := h.model n
    have k := Bases.onto_iff (change_admissible a m)
    constructor
    · intro l y
      obtain ⟨z,q⟩ := k.mpr (change_admissible b l) (e y)
      exact ⟨e.symm z,e.injective q⟩
    intro t
    have d : Function.Surjective (changeNames e φ) := e.surjective.comp (t.comp e.symm.surjective)
    have g := change_admissible b.symm (k.mp d)
    rwa [undo_change] at g
  have r : φ = id := funext fun x => (n ⟨x⟩).elim
  rw [r]
  exact iff_of_true (fun _ t => t) (fun x => ⟨_,rfl⟩)

theorem Sparse.same_ends (h : Sparse H) (φ : X → X) :
    Changes.ends (generate (Entails H)) φ = Changes.ends H φ := by
  unfold Changes.ends MaximalAnswer
  rw [h.1.recovers.2]

theorem Sparse.exchange (h : Sparse H) (m : FirstMove H φ) :
    Function.Involutive φ ∧ ∃ x y, x ≠ y ∧ ends H φ = {x,y} ∧ φ x = y ∧ φ y = x := by
  have k := h.1.recovers.1.exchange (h.first.mp m)
  rwa [h.same_ends] at k

theorem Sparse.all_pairs (h : Sparse H) :
    (∃! φ, FirstMove H φ ∧ ends H φ = P) ↔
      ∃ x y, MaximalAnswer H x ∧ MaximalAnswer H y ∧ x ≠ y ∧ P = {x,y} := by
  have a := h.1.recovers.1
  have b := (a.first (P := P)).symm.trans a.minimal
  simp only [h.same_ends,← h.first] at b
  unfold MaximalAnswer at b
  rw [h.1.recovers.2] at b
  exact b

theorem Sparse.separation (h : Sparse H) (k : ∀ D ∈ H, x ∈ D ↔ y ∈ D) : x = y := by
  apply h.1.recovers.1.separation
  have p : Entails H x y := fun D t => (k D t).mp
  have q : Entails H y x := fun D t => (k D t).mpr
  rw [← h.1.recovers.2] at p q
  exact fun D t => ⟨p D t,q D t⟩

theorem Sparse.successive (h : Sparse H) : After H φ ψ ξ ↔ ξ = φ ∘ ψ := by
  refine ⟨fun k => funext fun x => h.separation ?_,by rintro rfl _ _; rfl⟩
  intro D t
  exact Set.ext_iff.mp (k D t) x

theorem Sparse.law (h : Sparse H) (m : Admissible H φ) (n : Admissible H ψ) :
    ∃! ξ, Admissible H ξ ∧ After H φ ψ ξ :=
  ⟨φ ∘ ψ,⟨fun _ k => n _ (m _ k),h.successive.mpr rfl⟩,fun _ t => h.successive.mp t.2⟩

theorem Sparse.compatible (h : Sparse H) (m : FirstMove H φ) (n : FirstMove H ψ)
    (k : φ ≠ ψ) : (∃ ξ, After H φ ψ ξ ∧ After H ψ φ ξ) ↔
      Disjoint (ends H φ) (ends H ψ) := by
  have b := h.1.recovers.1.compatible (h.first.mp m) (h.first.mp n) k
  simp only [h.1.recovers.1.successive,h.same_ends] at b
  simpa only [h.successive] using b

#print axioms Sparse.first
#print axioms Sparse.onto
#print axioms Sparse.exchange
#print axioms Sparse.all_pairs
#print axioms Sparse.separation
#print axioms Sparse.law
#print axioms Sparse.compatible

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
