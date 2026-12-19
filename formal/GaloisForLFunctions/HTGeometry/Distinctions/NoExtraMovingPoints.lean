import GaloisForLFunctions.HTGeometry.Distinctions.AgreementOneTestAtATime

/-!
# Unary realization without additional moving items

Add two reference items for each question. The permissible
pullbacks of a question have the same reference item. Testing
the full question at its two references prevents an ordinary
item from moving to a reference.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

abbrev Room (X : Type*) := X ⊕ (Bool × Set X)

def live (X : Type*) : Set (Room X) := Set.range Sum.inl

def extend (f : X → X) : Room X → Room X
  | .inl x => .inl (f x)
  | .inr i => .inr i

def labelled (i : Bool × Set X) (f : X → X) : Set (Room X) :=
  {z | Sum.elim (fun x => f x ∈ i.2) (fun j => j = i) z}

def family (M : Set (X → X)) := {D | ∃ i, ∃ f ∈ M, D = labelled i f}

variable {F : Room X → Room X} {i j : Bool × Set X}

theorem live_answer : Sum.inl x ∈ labelled i f ↔ f x ∈ i.2 := Iff.rfl
theorem reference : Sum.inr j ∈ labelled i f ↔ j = i := Iff.rfl

theorem here (i : Bool × Set X) (h : f ∈ M) : labelled i f ∈ family M :=
  ⟨i,_,h,rfl⟩

theorem extend_one : extend (id : X → X) = id := funext fun z => by cases z <;> rfl

theorem extend_comp (f g : X → X) : extend (f ∘ g) = extend f ∘ extend g :=
  funext fun z => by cases z <;> rfl

theorem extend_injective : Function.Injective (extend (X := X)) :=
  fun _ _ e => funext fun x => Sum.inl.inj (congrFun e (.inl x))

theorem remains (h : f ∈ closure M) (c : Closed M) :
    Within (family M) (live X) (extend f) := by
  constructor
  · rintro _ ⟨i,g,t,rfl⟩
    obtain ⟨k,m,e⟩ := same_questions.mp h (g ⁻¹' i.2)
    refine ⟨i,_,c.2 _ t _ m,Set.ext ?_⟩
    rintro (x|j)
    · exact e x
    rfl
  rintro (x|j) m
  · exact ⟨x,rfl⟩
  exact (m rfl).elim

theorem Within_label (a : Within (family M) (live X) F) (k : Closed M)
    (i : Bool × Set X) : ∃ f ∈ M, F ⁻¹' labelled i id = labelled i f := by
  obtain ⟨j,g,m,e⟩ := a.1 _ (here i k.1)
  have t : F (.inr i) = .inr i := a.outside (by rintro ⟨_,d⟩; contradiction)
  have q : Sum.inr i ∈ F ⁻¹' labelled i id := by
    rw [Set.mem_preimage,t,reference]
  have l : i = j := reference.mp (e ▸ q)
  exact ⟨g,m,l.symm ▸ e⟩

theorem cannot_escape (a : Within (family M) (live X) F) (k : Closed M)
    (x : X) : ∃ y, F (.inl x) = .inl y := by
  have l (b : Bool) : F (.inl x) ∈ labelled (b,Set.univ) id := by
    obtain ⟨f,_,e⟩ := Within_label a k (b,Set.univ)
    exact (Set.ext_iff.mp e (.inl x)).mpr (Set.mem_univ (f x))
  cases e : F (.inl x) with
  | inl y => exact ⟨_,rfl⟩
  | inr i =>
    have t := l false
    have s := l true
    rw [e,reference] at t s
    exact nomatch t.symm.trans s

theorem no_more (c : Closed M) :
    Within (family M) (live X) F ↔ ∃! f, f ∈ closure M ∧ F = extend f := by
  constructor
  · intro h
    choose f m using cannot_escape h c
    have e : F = extend f := by
      funext z
      cases z with
      | inl x => exact m x
      | inr i => exact h.outside (by rintro ⟨_,d⟩; contradiction)
    subst F
    refine ⟨f,⟨same_questions.mpr ?_,rfl⟩,fun _ t => extend_injective t.2.symm⟩
    intro D
    obtain ⟨g,l,t⟩ := Within_label h c (true,D)
    exact ⟨g,l,fun x => Set.ext_iff.mp t (.inl x)⟩
  rintro ⟨_,⟨m,rfl⟩,_⟩
  exact remains m c

#print axioms extend_comp
#print axioms extend_injective
#print axioms remains
#print axioms Within_label
#print axioms cannot_escape
#print axioms no_more

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
