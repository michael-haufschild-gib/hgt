import GaloisForLFunctions.HTGeometry.Distinctions.ExchangingTwoQuestions

/-!
# Minimizing the changed questions

A change affecting only one question would leave that
question with no source under pullback. A change affecting
exactly two must exchange them. These are exactly the first
movements defined by comparing sets of moved items.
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

theorem active (a : Sparse H) (n : φ ≠ id) : (changed H φ).Nonempty := by
  by_contra b
  apply n
  funext x
  apply a.separation
  intro D t
  have e : φ ⁻¹' D = D := by_contra fun p => b ⟨_,t,p⟩
  exact Set.ext_iff.mp e x

theorem second (a : Sparse H) (m : Admissible H φ) (k : D ∈ changed H φ) :
    ∃ E ∈ changed H φ, E ≠ D ∧ φ ⁻¹' E = D := by
  obtain ⟨E,r,z⟩ := all_preimages a m k.1
  have d : E ≠ D := fun e => k.2 (by rwa [e] at z)
  exact ⟨_,⟨r,fun p => d (p.symm.trans z)⟩,d,z⟩

theorem two_changed (a : Sparse H) (m : Admissible H φ)
    (t : changed H φ = {D,E}) : Exchanges H φ D E := by
  have k : D ∈ changed H φ := t.ge (.inl rfl)
  have l : E ∈ changed H φ := t.ge (.inr rfl)
  obtain ⟨P,r,b,f⟩ := second a m k
  obtain ⟨Q,s,c,g⟩ := second a m l
  have i : P = E := (show P = D ∨ P = E from t.le r).resolve_left b
  have j : Q = D := (show Q = D ∨ Q = E from t.le s).resolve_right c
  subst P Q
  refine ⟨k.1,l.1,b.symm,g,f,fun F h x y => by_contra fun n => ?_⟩
  exact (show F = D ∨ F = E from t.le ⟨h,n⟩).elim x y

theorem contains_first (a : Sparse H) (m : Admissible H φ) (n : φ ≠ id) :
    ∃ ψ, FirstMove H ψ ∧ changed H ψ ⊆ changed H φ := by
  obtain ⟨D,k⟩ := active a n
  obtain ⟨E,t,d,_⟩ := second a m k
  obtain ⟨ψ,⟨u,v⟩,_⟩ := at_each_pair a k.1 t.1 d.symm
  exact ⟨_,u,by rw [v.changed]; exact Set.pair_subset_iff.mpr ⟨k,t⟩⟩

theorem first_size (a : Sparse H) (m : FirstMove H φ) : (changed H φ).ncard = 2 := by
  obtain ⟨_,_,k⟩ := (first_iff a).mp m
  rw [k.changed,Set.ncard_pair k.2.2.1]

theorem least_changed (a : Sparse H) (m : Admissible H φ) (n : φ ≠ id) :
    FirstMove H φ ↔ ∀ ψ, Admissible H ψ → ψ ≠ id →
      changed H ψ ⊆ changed H φ → changed H φ ⊆ changed H ψ := by
  constructor
  · intro p ψ k g t
    obtain ⟨ξ,h,e⟩ := contains_first a k g
    have q := Set.finite_of_ncard_ne_zero (show (changed H φ).ncard ≠ 0 by
      rw [first_size a p]; decide)
    have d := Set.eq_of_subset_of_ncard_le (e.trans t)
      (by rw [first_size a p,first_size a h]) q
    exact d ▸ e
  intro t
  obtain ⟨ψ,k,l⟩ := contains_first a m n
  have d := Set.Subset.antisymm (t _ k.1 k.2.1 l) l
  obtain ⟨D,E,g⟩ := (first_iff a).mp k
  exact (first_iff a).mpr ⟨D,E,two_changed a m (d.trans g.changed)⟩

theorem exactly_two (a : Sparse H) (m : Admissible H φ) :
    FirstMove H φ ↔ (changed H φ).ncard = 2 := by
  refine ⟨first_size a,fun t => ?_⟩
  have n : φ ≠ id := by
    rintro rfl
    have e : changed H id = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ k => k.2 rfl
    simp only [e,Set.ncard_empty] at t
    contradiction
  obtain ⟨ψ,k,l⟩ := contains_first a m n
  have q := Set.finite_of_ncard_ne_zero (show (changed H φ).ncard ≠ 0 by rw [t]; decide)
  have d := Set.eq_of_subset_of_ncard_le l (by rw [first_size a k,t]) q
  obtain ⟨D,E,g⟩ := (first_iff a).mp k
  exact (first_iff a).mpr ⟨_,_,two_changed a m (d.symm.trans g.changed)⟩

#print axioms active
#print axioms second
#print axioms two_changed
#print axioms contains_first
#print axioms first_size
#print axioms least_changed
#print axioms exactly_two

end Questions

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
