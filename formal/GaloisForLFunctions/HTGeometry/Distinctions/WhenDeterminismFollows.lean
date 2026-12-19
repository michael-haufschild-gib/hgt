import GaloisForLFunctions.HTGeometry.Distinctions.PossibleOutputs

/-!
# When determinism is forced by observations

For a nonempty domain, a single output is forced
for every permitted correspondence exactly when there
is at least one reading and the readings separate the
items.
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


def point (p : X → Y) := fun x => ({p x} : Set Y)

def Deterministic (L : Set (Sample X Z) → Set (Sample X Z)) :=
  ∀ D, Permits L L D → ∃ p, D = point p

def twins (F : I → X → Z) (x : X) := {y | ∀ i, F i x = F i y}

theorem point_injective : Function.Injective (point (X := X) (Y := Y)) :=
  fun _ _ e => funext fun x => Set.singleton_eq_singleton_iff.mp (congrFun e x)

theorem permits_point :
    Permits (closure F) (closure G) (point p) ↔ Sends F G p := by
  rw [possible_iff]
  constructor
  · intro h j
    obtain ⟨i,t⟩ := h j
    refine ⟨i,?_⟩
    funext x
    have k := t x
    rw [point,Set.image_singleton] at k
    exact (Set.singleton_eq_singleton_iff.mp k).symm
  intro h j
  obtain ⟨i,e⟩ := h j
  exact ⟨i,fun x => Set.image_singleton.trans (congrArg singleton (congrFun e x).symm)⟩

theorem Permits.determined [Nonempty J] (h : Permits (closure F) (closure G) D)
    (k : Faithful G) : ∃! p, D = point p ∧ Sends F G p := by
  obtain ⟨p,t,_⟩ := h.acting.unique k
  have l : D = point p := by
    funext x
    apply Set.ext
    intro y
    rw [← in_spread (Z := Z),t]
    exact ⟨fun r => Sum.inl_injective (Set.mem_singleton_iff.mp r),
      fun r => Set.mem_singleton_iff.mpr (congrArg Sum.inl (Set.mem_singleton_iff.mp r))⟩
  exact ⟨p,⟨l,permits_point.mp (l ▸ h)⟩,fun _ u => point_injective (u.1.symm.trans l)⟩

theorem allows_twins (F : I → X → Z) :
    Permits (closure F) (closure F) (twins F) := by
  apply possible_iff.mpr
  intro i
  refine ⟨i,fun x => Set.eq_singleton_iff_unique_mem.mpr ⟨⟨x,fun _ => rfl,rfl⟩,?_⟩⟩
  rintro _ ⟨y,t,rfl⟩
  exact (t i).symm

theorem deterministic :
    Deterministic (closure F) ↔ IsEmpty X ∨ Nonempty I ∧ Faithful F := by
  constructor
  · intro t
    rcases isEmpty_or_nonempty X with h|h
    · exact .inl h
    right
    constructor
    · rcases isEmpty_or_nonempty I with r|r
      · obtain ⟨x⟩ := h
        have a : Permits (closure F) (closure F) (fun _ => ∅) :=
          possible_iff.mpr fun i => isEmptyElim i
        obtain ⟨p,l⟩ := t _ a
        have m : p x ∈ (∅ : Set X) := (congrFun l x).symm ▸ (Set.mem_singleton (p x))
        exact m.elim
      exact r
    obtain ⟨p,e⟩ := t _ (allows_twins _)
    intro x y k
    have m : x ∈ twins F x := fun _ => rfl
    have n : y ∈ twins F x := k
    rw [e] at m n
    exact (Set.mem_singleton_iff.mp m).trans (Set.mem_singleton_iff.mp n).symm
  rintro (s|⟨r,k⟩) D h
  · exact ⟨id,funext fun x => s.elim x⟩
  obtain ⟨p,q,_⟩ := h.determined k
  exact ⟨p,q.1⟩

#print axioms point_injective
#print axioms permits_point
#print axioms Permits.determined
#print axioms allows_twins
#print axioms deterministic

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
