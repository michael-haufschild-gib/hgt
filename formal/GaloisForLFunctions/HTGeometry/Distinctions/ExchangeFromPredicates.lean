import GaloisForLFunctions.HTGeometry.Distinctions.MotionAtEveryPair

/-!
# Exchange and compatibility from unary data alone

After intrinsic recognition, minimal moved sets force
involutions and pairs. Successive evaluations identify the
operation. Agreement in both orders recovers compatibility.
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

theorem Pass.exchange (h : Pass H) (m : FirstMove H φ) :
    Function.Involutive φ ∧ ∃ x y, x ≠ y ∧ ends H φ = {x,y} ∧ φ x = y ∧ φ y = x := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  obtain ⟨g,r,s,d,t,p,q⟩ := (transport k m).exchange
  obtain ⟨x,rfl⟩ := e.surjective r
  obtain ⟨y,rfl⟩ := e.surjective s
  rw [apply_change] at p q
  rw [ends_change k,← Set.image_pair] at t
  refine ⟨fun z => ?_,x,y,fun v => d (congrArg e v),e.injective.image_injective t,
    e.injective p,e.injective q⟩
  have r := g (e z)
  rw [apply_change,apply_change] at r
  exact e.injective r

theorem Pass.minimal (h : Pass H) :
    First H P ↔ ∃ x y, MaximalAnswer H x ∧ MaximalAnswer H y ∧ x ≠ y ∧ P = {x,y} := by
  constructor
  · intro p
    obtain ⟨f,⟨m,rfl⟩,_⟩ := h.first.mp p
    obtain ⟨_,x,y,n,k,_⟩ := h.exchange m
    have a : x ∈ ends H f := by rw [k]; exact .inl rfl
    have b : y ∈ ends H f := by rw [k]; exact .inr rfl
    exact ⟨x,y,a.1,b.1,n,k⟩
  rintro ⟨x,y,a,b,n,rfl⟩
  exact h.pair a b n

theorem Pass.separation (h : Pass H) (k : ∀ D ∈ H, x ∈ D ↔ y ∈ D) : x = y := by
  obtain ⟨B,i,e,r⟩ := (unary_recognition H).mp h
  exact e.injective (le_antisymm ((read_order r x y).mp (fun D t => (k D t).mp))
    ((read_order r y x).mp (fun D t => (k D t).mpr)))

theorem Pass.successive (h : Pass H) : After H φ ψ ξ ↔ ξ = φ ∘ ψ := by
  refine ⟨fun k => funext fun x => h.separation ?_,by rintro rfl _ _; rfl⟩
  intro D t
  exact Set.ext_iff.mp (k D t) x

theorem Pass.law (h : Pass H) (p : Admissible H φ) (q : Admissible H ψ) :
    ∃! ξ, Admissible H ξ ∧ After H φ ψ ξ :=
  ⟨_,⟨show Admissible H (φ ∘ ψ) from fun _ k => q _ (p _ k),h.successive.mpr rfl⟩,
    fun _ m => h.successive.mp m.2⟩

theorem disjoint_image (v : X ≃ Y) :
    Disjoint (v '' D) (v '' P) ↔ Disjoint D P := by
  rw [Set.disjoint_left,Set.disjoint_left]
  constructor
  · exact fun k x t g => k ⟨_,t,rfl⟩ ⟨_,g,rfl⟩
  rintro k _ ⟨x,t,rfl⟩ m
  exact k t (v.injective.mem_set_image.mp m)

theorem Pass.commutes (h : Pass H) (m : FirstMove H φ) (n : FirstMove H ψ) :
    Function.Commute φ ψ ↔ φ = ψ ∨ Disjoint (ends H φ) (ends H ψ) := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  rw [← commute_change e,Changes.compatible (transport k m) (transport k n),
    (change_inj e).eq_iff,ends_change k,ends_change k,disjoint_image]

theorem Pass.compatible (h : Pass H) (m : FirstMove H φ) (n : FirstMove H ψ) (d : φ ≠ ψ) :
    (∃ ξ, After H φ ψ ξ ∧ After H ψ φ ξ) ↔ Disjoint (ends H φ) (ends H ψ) := by
  rw [← (h.commutes m n).trans (or_iff_right d)]
  constructor
  · rintro ⟨ξ,p,q⟩ x
    exact congrFun ((h.successive.mp p).symm.trans (h.successive.mp q)) x
  exact fun k => ⟨_,h.successive.mpr rfl,h.successive.mpr (funext k)⟩

#print axioms Pass.exchange
#print axioms Pass.minimal
#print axioms Pass.separation
#print axioms Pass.successive
#print axioms Pass.law
#print axioms Pass.commutes
#print axioms Pass.compatible

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
