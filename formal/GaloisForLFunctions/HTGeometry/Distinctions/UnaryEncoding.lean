import GaloisForLFunctions.HTGeometry.Distinctions.WhenCompositionIsForced

/-!
# Universal encoding by unary tests

Make a row for each input. Unary tests recognize the rows,
read one common column question in all rows, and mark the
allowed graphs. Each test has a reference item. No change
is prescribed by the encoding.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

inductive Marker (X : Type*)
  | data
  | row (x : X)
  | cylinder
  | graph

abbrev Carrier (X : Type*) := (X × X) ⊕ Marker X

def stamp (i : Marker X) (P : Set (X × X)) : Set (Carrier X) :=
  {z | Sum.elim (fun p => p ∈ P) (fun k => k = i) z}

def graphs (f : X → X) := {p : X × X | p.1 = f p.2}

def accepts (M : Set (X → X)) (i : Marker X) (P : Set (X × X)) :=
  match i with
  | .data => P = Set.univ
  | .row x => P = {p : X × X | p.1 = x}
  | .cylinder => ∃ A : Set X, P = Prod.snd ⁻¹' A
  | .graph => ∃ f ∈ M, P = graphs f

def table (M : Set (X → X)) : Set (Set (Carrier X)) :=
  {D | ∃ i P, accepts M i P ∧ D = stamp i P}

def action (f : X → X) : Carrier X → Carrier X
  | .inl (x,y) => .inl (x,f y)
  | .inr k => .inr k

def Anchored (F : Carrier X → Carrier X) :=
  ∀ k, F (.inr k) = .inr k

variable {F G : Carrier X → Carrier X} {i j : Marker X} {P Q : Set (X × X)}

theorem data_test : (Sum.inl (x,y) ∈ stamp i P) ↔ (x,y) ∈ P := Iff.rfl

theorem stamp_test : Sum.inr j ∈ stamp i P ↔ j = i := Iff.rfl

theorem stamped (k : accepts M i P) : stamp i P ∈ table M := ⟨_,_,k,rfl⟩

theorem action_id : action (id : X → X) = id := by
  funext z
  cases z <;> rfl

theorem action_comp (f g : X → X) : action (f ∘ g) = action f ∘ action g := by
  funext z
  cases z <;> rfl

theorem action_injective : Function.Injective (action (X := X)) := by
  intro f g t
  funext x
  exact congrArg Prod.snd (Sum.inl.inj (congrFun t (Sum.inl (x,x))))

theorem action_admissible (k : Closed M) (l : f ∈ M) : Admissible (table M) (action f) := by
  rintro _ ⟨i,P,h,rfl⟩
  refine ⟨i,(fun z : X × X => (z.1,f z.2)) ⁻¹' P,?_,?_⟩
  · cases i with
    | data => rw [show P = Set.univ from h]; exact rfl
    | row x => rw [show P = {p : X × X | p.1 = x} from h]; exact rfl
    | cylinder =>
      obtain ⟨A,rfl⟩ := h
      exact ⟨f ⁻¹' A,rfl⟩
    | graph =>
      obtain ⟨g,m,rfl⟩ := h
      exact ⟨_,k.2 _ m _ l,rfl⟩
  exact Set.ext fun z => by cases z <;> rfl

theorem inverse_test (a : Admissible (table M) F) (h : Anchored F) (k : accepts M i P) :
    ∃ Q, accepts M i Q ∧ F ⁻¹' stamp i P = stamp i Q := by
  obtain ⟨j,Q,l,e⟩ := a _ (stamped k)
  have b : Sum.inr i ∈ F ⁻¹' stamp i P := by
    change F (.inr i) ∈ stamp i P
    rw [h i,stamp_test]
  have t : i = j := stamp_test.mp (e ▸ b)
  subst j
  exact ⟨_,l,e⟩

#print axioms action_id
#print axioms action_comp
#print axioms action_injective
#print axioms action_admissible
#print axioms inverse_test

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
