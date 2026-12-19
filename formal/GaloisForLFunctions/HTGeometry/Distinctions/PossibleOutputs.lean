import GaloisForLFunctions.HTGeometry.Distinctions.WhatActsOnSamples

/-!
# Possible outputs with no totality requirement

Each item may propose any set of outputs, even the
empty set. Reference values stay fixed. Preservation
of invisible additions forces each target reading to
have exactly one answer on each proposed set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {G : J → Y → Z} {p q : X → Y}
  {M N : Sample X Z → Sample Y Z} {D : X → Set Y}
  {C : Set (Sample Y Z) → Set (Sample Y Z)}


def spread (Z : Type*) (D : X → Set Y) (A : Sample X Z) : Sample Y Z :=
  {w | Sum.elim (fun y => ∃ x, Sum.inl x ∈ A ∧ y ∈ D x) (fun a => Sum.inr a ∈ A) w}

def Permits (L : Set (Sample X Z) → Set (Sample X Z))
    (C : Set (Sample Y Z) → Set (Sample Y Z)) (D : X → Set Y) :=
  Preserves L C (spread Z D)

theorem spread_pinned (Z : Type*) (D : X → Set Y) : Pinned (spread Z D) := by
  intro U
  apply Set.ext
  rintro (y|z)
  · constructor
    · rintro ⟨_,⟨_,_,k⟩,_⟩
      cases k
    rintro ⟨_,_,k⟩
    cases k
  constructor
  · rintro ⟨a,t,k⟩
    cases k
    exact ⟨_,t,rfl⟩
  rintro ⟨a,t,k⟩
  cases k
  exact ⟨_,t,rfl⟩

theorem spread_actual (Z : Type*) (D : X → Set Y) : Actual (spread Z D) := by
  intro x
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a t
  cases (show Sum.inr a = Sum.inl x from t)

theorem spread_mono (Z : Type*) (D : X → Set Y) : Monotone (spread Z D) := by
  intro A B t
  rintro (y|a)
  · rintro ⟨x,m,p⟩
    exact ⟨x,t m,p⟩
  exact fun m => t m

theorem Permits.acting (h : Permits L C D) : Acting L C (spread Z D) :=
  ⟨spread_pinned _ _,spread_actual _ _,h⟩

theorem in_spread {y : Y} :
    Sum.inl y ∈ spread Z D {Sum.inl x} ↔ y ∈ D x := by
  refine ⟨?_,fun m => ⟨x,rfl,m⟩⟩
  rintro ⟨a,t,p⟩
  cases (show Sum.inl a = Sum.inl x from t)
  exact p

theorem spread_report (k : Y → Z) :
    report k ∘ spread Z D = report f ↔ ∀ x, k '' D x = {f x} := by
  constructor
  · intro h x
    have e := congrFun h {Sum.inl x}
    rw [Function.comp_apply,report,report,Set.image_singleton] at e
    change k '' D x = {label f (Sum.inl x)}
    rw [← e]
    apply Set.Subset.antisymm
    · rintro _ ⟨y,m,rfl⟩
      exact ⟨Sum.inl y,in_spread.mpr m,rfl⟩
    rintro _ ⟨(y|a),m,rfl⟩
    · exact ⟨y,in_spread.mp m,rfl⟩
    cases (show Sum.inr a = Sum.inl x from m)
  intro h
  funext A
  apply Set.Subset.antisymm
  · rintro _ ⟨(y|a),m,rfl⟩
    · obtain ⟨x,t,v⟩ := m
      have l : k y ∈ k '' D x := ⟨y,v,rfl⟩
      rw [h] at l
      exact ⟨_,t,(Set.mem_singleton_iff.mp l).symm⟩
    exact ⟨Sum.inr a,m,rfl⟩
  rintro _ ⟨(x|a),m,rfl⟩
  · obtain ⟨y,v,t⟩ := (show f x ∈ k '' D x by rw [h]; exact rfl)
    exact ⟨Sum.inl y,⟨x,m,v⟩,t⟩
  exact ⟨Sum.inr a,m,rfl⟩

theorem possible_iff :
    Permits (closure F) (closure G) D ↔ ∀ j, ∃ i, ∀ x, G j '' D x = {F i x} := by
  constructor
  · intro h j
    obtain ⟨i,e⟩ := (h.acting.project j).global_reading
      (monotone_keeps _ (spread_mono _ _) j)
    exact ⟨i,(spread_report _).mp e⟩
  intro l
  apply preserves.mpr
  intro j
  obtain ⟨i,k⟩ := l j
  change Respects (closure F) (report (G j) ∘ spread Z D)
  rw [(spread_report _).mpr k]
  exact (available F i).2

#print axioms spread_pinned
#print axioms spread_actual
#print axioms spread_mono
#print axioms Permits.acting
#print axioms in_spread
#print axioms spread_report
#print axioms possible_iff

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
