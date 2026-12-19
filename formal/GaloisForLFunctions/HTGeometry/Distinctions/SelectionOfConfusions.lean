import GaloisForLFunctions.HTGeometry.Distinctions.Spares

/-!
# A selection of confusions suffices at the last strict level

Choose any one confused distinction in every reading.
If even one such choice fails the covering condition,
recovery already fails on sets of sets. Conversely each
cover realizes a family at this level.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

variable {P Q : I → X}

def Mixed (g : X → Z) (P Q : I → X) := ∀ i, g (P i) ≠ g (Q i)

def Covers (g : X → Z) (P Q : I → X) :=
  Mixed g P Q ∧ ∀ A, ∃ i, Safe g A (P i) (Q i)

def NoCentre (P Q : I → X) := ∀ x, ∃ i, x ≠ P i ∧ x ≠ Q i

def merging (P Q : I → X) (i : I) := blur {P i,Q i}

theorem Breaks.select (h : Breaks n F g) :
    ∃ P Q : I → X, Mixed g P Q ∧ ∀ i, F i (P i) = F i (Q i) := by
  choose P Q a b using h.collision
  exact ⟨P,Q,a,b⟩

theorem no_centre (h : Depth 1 F g) (m : Mixed g P Q)
    (e : ∀ i, F i (P i) = F i (Q i)) : NoCentre P Q := by
  intro x
  obtain ⟨i,t⟩ := first.mp h x
  refine ⟨i,?_,?_⟩
  · rintro rfl
    exact m i (t _ (e i))
  rintro rfl
  exact m i (t _ (e i).symm).symm

theorem no_centre_suffices (h : NoCentre P Q) : Depth 1 (merging P Q) g := by
  apply first.mpr
  intro x
  obtain ⟨i,a,b⟩ := h x
  exact ⟨i,outside_pair a b⟩

theorem need_cover (h : Depth 2 F g) (m : Mixed g P Q)
    (e : ∀ i, F i (P i) = F i (Q i)) : Covers g P Q := by
  refine ⟨m,fun A => ?_⟩
  obtain ⟨i,t⟩ := second.mp h A
  exact ⟨i,safe_of_fixes t (m i) (e i)⟩

theorem Covers.breaks (h : Covers g P Q) : Breaks 2 (merging P Q) g := by
  refine ⟨second.mpr fun A => ?_,fun m => ?_⟩
  · obtain ⟨i,t⟩ := h.2 A
    exact ⟨i,(safe_iff (h.1 i)).mpr t⟩
  obtain ⟨i,t⟩ := third.mp m
  exact h.1 i (t _ _ (blur_merges _ _))

theorem cover_criterion :
    Occurs 2 g I ↔ ∃ P Q : I → X, Covers g P Q := by
  refine ⟨?_,fun ⟨P,Q,h⟩ => ⟨merging P Q,h.breaks⟩⟩
  rintro ⟨W,h⟩
  obtain ⟨P,Q,t,e⟩ := h.select
  exact ⟨P,Q,need_cover h.1 t e⟩

theorem one_construction (m : Mixed g P Q) (t : NoCentre P Q)
    (l : ¬Covers g P Q) : Occurs 1 g I :=
  ⟨merging P Q,no_centre_suffices t,fun k =>
    l (need_cover k m fun _ => blur_merges _ _)⟩

#print axioms Breaks.select
#print axioms no_centre
#print axioms no_centre_suffices
#print axioms need_cover
#print axioms Covers.breaks
#print axioms cover_criterion
#print axioms one_construction

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
