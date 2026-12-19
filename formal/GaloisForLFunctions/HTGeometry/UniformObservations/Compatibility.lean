import Mathlib.Data.Set.Basic

/-!
# Simultaneous possibility from preservation of positive answers

A test family records which points can answer each question positively.
A change of points may identify alternatives and add positive answers.
The inclusion order on the nerves classifies existence of such changes.
Among rules that survive these changes, joint realization is the least
one that ever holds. A single minimally incompatible family characterizes
it without an order-minimization axiom.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations

universe u v

namespace Compatibility

variable {I : Type v} {X Y : Type u}

/-- Subfamilies of questions admitting a common positive answer. -/
def nerve (A : I → X → Prop) : Set (Set I) :=
  {s | ∃ x, ∀ i ∈ s, A i x}

/-- Only positive answers need survive. No injectivity or surjectivity. -/
def Simulates (A : I → X → Prop) (B : I → Y → Prop) : Prop :=
  ∃ f : X → Y, ∀ i x, A i x → B i (f x)

theorem simulates_iff (A : I → X → Prop) (B : I → Y → Prop) :
    Simulates A B ↔ nerve A ⊆ nerve B := by
  constructor
  · rintro ⟨f, h⟩ s ⟨x, hx⟩
    exact ⟨f x, fun i hi => h i x (hx i hi)⟩
  · intro h
    have lift (x : X) : ∃ y, ∀ i, A i x → B i y :=
      h (show {i | A i x} ∈ nerve A from ⟨x, fun _ hx => hx⟩)
    exact ⟨fun x => (lift x).choose, fun i x => (lift x).choose_spec i⟩

/-- An arbitrary decision about a family. No operations on answers are supplied. -/
abbrev Rule (I : Type v) := (X : Type u) → (I → X → Prop) → Prop

def Stable (P : Rule.{u,v} I) : Prop :=
  ∀ {X Y : Type u} {A : I → X → Prop} {B : I → Y → Prop},
    Simulates A B → P X A → P Y B

def Live (P : Rule.{u,v} I) : Prop := ∃ X A, P X A

/-- Every question matters in at least one rejected instance. -/
def Sensitive (P : Rule.{u,v} I) : Prop :=
  ∃ (X : Type u) (A : I → X → Prop), (¬ P X A) ∧
    ∀ i, ∃ x, ∀ j, j ≠ i → A j x

def Realized (X : Type u) (A : I → X → Prop) : Prop := ∃ x, ∀ i, A i x

theorem stable_realized : Stable (Realized.{u,v} (I := I)) := by
  rintro X Y A B ⟨f, h⟩ ⟨x, hx⟩
  exact ⟨f x, fun i => h i x (hx i)⟩

theorem live_realized : Live (Realized.{u,v} (I := I)) :=
  ⟨PUnit, fun _ _ => True, PUnit.unit, fun _ => trivial⟩

theorem Stable.depends_on_nerve {P : Rule.{u,v} I} (h : Stable P)
    {A : I → X → Prop} {B : I → Y → Prop} (e : nerve A = nerve B) :
    P X A ↔ P Y B :=
  ⟨h ((simulates_iff A B).mpr e.le), h ((simulates_iff B A).mpr e.ge)⟩

/-- No joint witness appears in the criterion on the right. -/
theorem forced (A : I → X → Prop) :
    Realized X A ↔ ∀ P : Rule.{u,v} I, Stable P → Live P → P X A := by
  constructor
  · rintro ⟨x, hx⟩ P keep ⟨Y, B, yes⟩
    exact keep ⟨fun _ => x, fun i _ _ => hx i⟩ yes
  · exact fun h => h _ stable_realized live_realized

theorem characterized {P : Rule.{u,v} I} (stable : Stable P) (live : Live P)
    (sensitive : Sensitive P) (A : I → X → Prop) :
    P X A ↔ Realized X A := by
  refine ⟨fun yes => ?_, fun r => (forced A).mp r P stable live⟩
  obtain ⟨Y, B, no, boundary⟩ := sensitive
  by_contra h
  apply no
  apply stable _ yes
  apply (simulates_iff A B).mpr
  rintro s ⟨x, hx⟩
  have missing : ∃ i, ¬ A i x := not_forall.mp (fun all => h ⟨x, all⟩)
  obtain ⟨i, hi⟩ := missing
  obtain ⟨y, hy⟩ := boundary i
  exact ⟨y, fun j hj => hy j (fun e => hi (e ▸ hx j hj))⟩

/-- In a common universe all arities have the required boundary family. -/
theorem unique_rule (I : Type u) :
    ∃! P : Rule.{u,u} I, Stable P ∧ Live P ∧ Sensitive P := by
  have boundary : Sensitive (Realized.{u,u} (I := I)) := by
    refine ⟨I, fun i j => i ≠ j, ?_, fun i => ⟨i, fun _ ne => ne⟩⟩
    rintro ⟨x, hx⟩
    exact hx x rfl
  refine ⟨Realized, ⟨stable_realized, live_realized, boundary⟩, ?_⟩
  rintro P ⟨s, l, b⟩
  funext X A
  exact propext (characterized s l b A)

#print axioms simulates_iff
#print axioms forced
#print axioms unique_rule

end Compatibility

end GaloisForLFunctions.HTGeometry.UniformObservations
