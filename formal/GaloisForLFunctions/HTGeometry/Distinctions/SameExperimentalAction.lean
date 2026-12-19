import GaloisForLFunctions.HTGeometry.Distinctions.ObservedComposition

/-!
# Identifying the missing information in two stages

On a representable recording the unresolved part of
an outcome consists precisely of the possible choices
inside one class of identical answer profiles.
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

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}


theorem Adequate.test (h : Adequate r) :
    SameAction r D E ↔ SameReports (family r) (spread Z D) (spread Z E) := by
  constructor
  · intro t j A
    have m := congrFun (h.same.mp (t {A})) j
    change report j.val '' (spread Z D '' {A}) = report j.val '' (spread Z E '' {A}) at m
    simp only [Set.image_singleton,Set.singleton_eq_singleton_iff] at m
    exact m
  intro t B
  apply h.same.mpr
  funext j
  change report (family r j) '' (spread Z D '' B) = report (family r j) '' (spread Z E '' B)
  rw [Set.image_image,Set.image_image]
  exact congrArg (fun a => a '' B) (funext (t j))

theorem same_on_items :
    SameReports F (spread Z D) (spread Z E) ↔ ∀ i x, F i '' D x = F i '' E x := by
  have input (D : X → Set X) (i : I) (x) :
      report (F i) (spread Z D {Sum.inl x}) = F i '' D x := by
    apply Set.Subset.antisymm
    · rintro _ ⟨(y|a),m,rfl⟩
      · exact ⟨y,in_spread.mp m,rfl⟩
      cases (show Sum.inr a = Sum.inl x from m)
    rintro _ ⟨y,m,rfl⟩
    exact ⟨_,in_spread.mpr m,rfl⟩
  refine ⟨fun t i x => (input D i x).symm.trans ((t i _).trans (input E i x)),fun t i A => ?_⟩
  have a {D E : X → Set X} (s : ∀ x, F i '' D x ⊆ F i '' E x) :
      report (F i) (spread Z D A) ⊆ report (F i) (spread Z E A) := by
    rintro _ ⟨(y|b),m,rfl⟩
    · obtain ⟨x,l,p⟩ := m
      obtain ⟨w,r,d⟩ := s x ⟨y,p,rfl⟩
      exact ⟨Sum.inl w,⟨x,l,r⟩,d⟩
    exact ⟨Sum.inr b,m,rfl⟩
  exact Set.Subset.antisymm (a fun x => (t i x).le) (a fun x => (t i x).ge)

theorem Adequate.action_iff (h : Adequate r) :
    SameAction r D E ↔ ∀ i x, family r i '' D x = family r i '' E x :=
  h.test.trans same_on_items

theorem Adequate.point_iff (h : Adequate r) :
    SameAction r (point p) (point q) ↔ ∀ x i, family r i (p x) = family r i (q x) := by
  rw [h.action_iff]
  simp only [point,Set.image_singleton,Set.singleton_eq_singleton_iff]
  exact ⟨fun t x i => t i x,fun t i x => t x i⟩

theorem SameAction.allows (t : SameAction r D E) (a : Allows r E) : Allows r D :=
  fun _ _ e => (t _).trans ((a _ _ e).trans (t _).symm)

#print axioms Adequate.test
#print axioms same_on_items
#print axioms Adequate.action_iff
#print axioms Adequate.point_iff
#print axioms SameAction.allows

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
