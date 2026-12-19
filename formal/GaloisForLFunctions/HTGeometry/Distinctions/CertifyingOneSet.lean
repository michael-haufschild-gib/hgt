import GaloisForLFunctions.HTGeometry.Distinctions.ThreeLevels

/-!
# Two conditions for certifying one collection

Every target answer present needs a witness whose whole
reading class gives that answer. No reading class meeting
the collection may introduce an absent target answer.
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

def Protects (f : X → Y) (g : X → Z) (A : Set X) :=
  ∀ x ∈ A, ∃ z ∈ A, g z = g x ∧ Fixes f g z

def Excludes (f : X → Y) (g : X → Z) (A : Set X) :=
  ∀ x ∈ A, ∀ y, f x = f y → g y ∈ reportSet g A

theorem fixes_excludes (h : Fixes (reportSet f) (reportSet g) A) : Excludes f g A := by
  intro x a y e
  have l := h (insert y A) (add_item.mpr (show f y ∈ reportSet f A from ⟨x,a,e⟩)).symm
  exact add_item.mp l.symm

theorem fixes_protects (h : Fixes (reportSet f) (reportSet g) A) : Protects f g A := by
  intro x a
  by_contra k
  let T := {y | f y ∈ reportSet f A ∧ g y ≠ g x}
  have same : reportSet f A = reportSet f T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,t,rfl⟩
      by_cases m : g z = g x
      · by_contra n
        apply k
        refine ⟨z,t,m,fun y l => by_contra fun r => n ⟨y,⟨⟨z,t,l⟩,?_⟩,l.symm⟩⟩
        exact fun b => r (m.trans b.symm)
      exact ⟨z,⟨⟨z,t,rfl⟩,m⟩,rfl⟩
    rintro _ ⟨y,r,rfl⟩
    exact r.1
  have b : g x ∈ reportSet g T := by rw [← h T same]; exact ⟨_,a,rfl⟩
  obtain ⟨y,t,e⟩ := b
  exact t.2 e

theorem fixes_iff :
    Fixes (reportSet f) (reportSet g) A ↔ Protects f g A ∧ Excludes f g A := by
  refine ⟨fun h => ⟨fixes_protects h,fixes_excludes h⟩,?_⟩
  rintro ⟨h,t⟩ D m
  apply Set.Subset.antisymm
  · rintro _ ⟨x,a,rfl⟩
    obtain ⟨z,b,e,q⟩ := h x a
    obtain ⟨y,l,r⟩ := (show f z ∈ reportSet f D by rw [← m]; exact ⟨_,b,rfl⟩)
    exact ⟨y,l,(q y r.symm).symm.trans e⟩
  rintro _ ⟨x,a,rfl⟩
  obtain ⟨z,b,e⟩ := (show f x ∈ reportSet f A by rw [m]; exact ⟨_,a,rfl⟩)
  exact t _ b _ e

theorem second_test :
    Depth 2 F g ↔ ∀ A : Set X, ∃ i, Protects (F i) g A ∧ Excludes (F i) g A :=
  second.trans (forall_congr' fun _ => exists_congr fun _ => fixes_iff)

#print axioms fixes_excludes
#print axioms fixes_protects
#print axioms fixes_iff
#print axioms second_test

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
