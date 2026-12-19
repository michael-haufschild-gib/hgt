import GaloisForLFunctions.HTGeometry.Distinctions.QuestionPullbacks

/-!
# Exactly two changed questions

A first movement exchanges the two questions indexed by
its moved maximal profiles. Outside this pair every answer
stays fixed.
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

def Exchanges (H : Set (Set X)) (φ : X → X) (D E : Set X) :=
  D ∈ H ∧ E ∈ H ∧ D ≠ E ∧ φ ⁻¹' D = E ∧ φ ⁻¹' E = D ∧
    ∀ F ∈ H, F ≠ D → F ≠ E → φ ⁻¹' F = F

theorem by_pair (a : Sparse H) (p : FirstMove H φ)
    (k : MaximalAnswer H x) (l : MaximalAnswer H y)
    (n : x ≠ y) (e : ends H φ = {x,y}) : Exchanges H φ (absentAt H x) (absentAt H y) := by
  have t := moved_pair a p n e
  refine ⟨(represented a).mpr ⟨_,k,rfl⟩,(represented a).mpr ⟨_,l,rfl⟩,distinct k n,
    on_maximal a p.1 l k t.2,on_maximal a p.1 k l t.1,?_⟩
  intro F m g h
  obtain ⟨z,b,rfl⟩ := (represented a).mp m
  apply on_maximal a p.1 b b
  by_contra r
  have d : z ∈ ends H φ := ⟨b,r⟩
  rw [e] at d
  rcases d with rfl|rfl
  · exact g rfl
  exact h rfl

theorem Exchanges.unique (a : Sparse H) (m : Exchanges H φ D E) (n : Exchanges H ψ D E) :
    φ = ψ := by
  funext z
  apply a.separation
  intro F t
  apply Set.ext_iff.mp (show φ ⁻¹' F = ψ ⁻¹' F from ?_) z
  rcases eq_or_ne F D with rfl|d
  · exact m.2.2.2.1.trans n.2.2.2.1.symm
  rcases eq_or_ne F E with rfl|e
  · exact m.2.2.2.2.1.trans n.2.2.2.2.1.symm
  exact (m.2.2.2.2.2 F t d e).trans (n.2.2.2.2.2 F t d e).symm

theorem Exchanges.changed (m : Exchanges H φ D E) :
    Changes.changed H φ = {D,E} := by
  obtain ⟨p,q,d,e,f,g⟩ := m
  ext F
  constructor
  · rintro ⟨t,n⟩
    by_cases a : F = D
    · exact .inl a
    exact .inr (by_contra fun b => n (g F t a b))
  rintro (rfl|rfl)
  · exact ⟨p,fun t => d (t.symm.trans e)⟩
  exact ⟨q,fun t => d (f.symm.trans t)⟩

theorem at_each_pair (a : Sparse H) (m : D ∈ H) (n : E ∈ H) (d : D ≠ E) :
    ∃! φ, FirstMove H φ ∧ Exchanges H φ D E := by
  obtain ⟨x,p,rfl⟩ := (represented a).mp m
  obtain ⟨y,q,rfl⟩ := (represented a).mp n
  have t : x ≠ y := fun e => d (by rw [e])
  obtain ⟨f,⟨k,l⟩,_⟩ := a.all_pairs.mpr ⟨x,y,p,q,t,rfl⟩
  have g := by_pair a k p q t l
  exact ⟨f,⟨k,g⟩,fun _ z => z.2.unique a g⟩

theorem first_iff (a : Sparse H) :
    FirstMove H φ ↔ ∃ D E, Exchanges H φ D E := by
  constructor
  · intro m
    obtain ⟨_,x,y,d,t,_⟩ := a.exchange m
    have p : x ∈ ends H φ := by rw [t]; exact .inl rfl
    have q : y ∈ ends H φ := by rw [t]; exact .inr rfl
    exact ⟨_,_,by_pair a m p.1 q.1 d t⟩
  rintro ⟨_,_,k⟩
  obtain ⟨f,⟨p,q⟩,_⟩ := at_each_pair a k.1 k.2.1 k.2.2.1
  exact k.unique a q ▸ p

#print axioms by_pair
#print axioms Exchanges.unique
#print axioms Exchanges.changed
#print axioms at_each_pair
#print axioms first_iff

end Questions

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
