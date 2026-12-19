import GaloisForLFunctions.HTGeometry.Distinctions.TwoChangedQuestions

/-!
# The full action and its compatibility from changed questions

Two exchanged questions move exactly the items on which
their answers disagree. Two different first motions commute
precisely when no question is changed by both.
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

namespace Questions

variable {E F : Set X}

theorem Exchanges.fixed (a : Sparse H) (t : Exchanges H φ D E) (x : X) :
    φ x = x ↔ (x ∈ D ↔ x ∈ E) := by
  have p : φ x ∈ D ↔ x ∈ E := Set.ext_iff.mp t.2.2.2.1 x
  have q : φ x ∈ E ↔ x ∈ D := Set.ext_iff.mp t.2.2.2.2.1 x
  constructor
  · intro e
    rwa [e] at p
  intro k
  apply a.separation
  intro F m
  rcases eq_or_ne F D with rfl|d
  · exact p.trans k.symm
  rcases eq_or_ne F E with rfl|e
  · exact q.trans k
  exact Set.ext_iff.mp (t.2.2.2.2.2 _ m d e) x

theorem changed_at (a : Sparse H) (t : FirstMove H φ) (k : MaximalAnswer H x) :
    absentAt H x ∈ changed H φ ↔ x ∈ ends H φ := by
  have m : absentAt H x ∈ H := (represented a).mpr ⟨x,k,rfl⟩
  constructor
  · intro n
    exact ⟨k,fun e => n.2 (on_maximal a t.1 k k e)⟩
  intro n
  have u := a.first.mp t
  have b := a.1.recovers.1
  have p := (b.maps b φ).mp u.1
  rw [a.1.recovers.2] at p
  have g : MaximalAnswer H (φ x) := by
    intro y l
    obtain ⟨z,rfl⟩ := p.1.2 y
    exact congrArg φ (k z ((p.2 _ _).mpr l))
  have d : φ x ∈ absentAt H x := (other g).mpr n.2
  exact ⟨m,fun e => (other k).mp (show x ∈ absentAt H x from
    e ▸ (show x ∈ φ ⁻¹' absentAt H x from d)) rfl⟩

theorem changed_disjoint (a : Sparse H) (p : FirstMove H φ) (q : FirstMove H ψ) :
    Disjoint (changed H φ) (changed H ψ) ↔ Disjoint (ends H φ) (ends H ψ) := by
  rw [Set.disjoint_left,Set.disjoint_left]
  constructor
  · exact fun m x l r => m ((changed_at a p l.1).mpr l) ((changed_at a q l.1).mpr r)
  intro m D l r
  obtain ⟨x,k,rfl⟩ := (represented a).mp l.1
  exact m ((changed_at a p k).mp l) ((changed_at a q k).mp r)

theorem order_independent (a : Sparse H) (p : FirstMove H φ)
    (q : FirstMove H ψ) (n : φ ≠ ψ) :
    (∃ ξ, After H φ ψ ξ ∧ After H ψ φ ξ) ↔ Disjoint (changed H φ) (changed H ψ) :=
  (a.compatible p q n).trans (changed_disjoint a p q).symm

theorem first_unique (a : Sparse H) (p : FirstMove H φ) (q : FirstMove H ψ) :
    changed H φ = changed H ψ ↔ φ = ψ := by
  refine ⟨fun e => ?_,fun t => by rw [t]⟩
  obtain ⟨_,_,t⟩ := (first_iff a).mp p
  exact t.unique a (two_changed a q.1 (e.symm.trans t.changed))

#print axioms Exchanges.fixed
#print axioms changed_at
#print axioms changed_disjoint
#print axioms order_independent
#print axioms first_unique

end Questions

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
