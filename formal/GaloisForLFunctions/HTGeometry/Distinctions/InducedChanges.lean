import GaloisForLFunctions.HTGeometry.Distinctions.ExtremeCoordinates

/-!
# Every symmetry of the full experiment order is linear

The two induced maps on the extreme levels preserve their incidence.
The two group laws follow from incidence, so the maps on changes
and on unnamed questions must both preserve addition.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

variable (h : Completes C) (a : C.Nonempty) (b : Completes B) (u : B.Nonempty)
  (f : FamilyOrder C ≃o FamilyOrder B)

def onQuestions : Bit I ≃ Bit J :=
  ((questions h a).trans (lowMap f)).trans (questions b u).symm

def onChanges : Change I ≃ Change J :=
  ((differences h a).trans (highMap f)).trans (differences b u).symm

theorem maps_question (p : Bit I) :
    ask b u (onQuestions h a b u f p) = f (ask h a p) := by
  have t := (questions b u).apply_symm_apply (lowMap f (questions h a p))
  exact congrArg Subtype.val t

theorem maps_change (d : Change I) :
    atChange b u (onChanges h a b u f d) = f (atChange h a d) := by
  have t := (differences b u).apply_symm_apply (highMap f (differences h a d))
  exact congrArg Subtype.val t

theorem naturality (x : FamilyOrder C) (d : Change I) :
    (onChanges h a b u f d).val ∈ (f x).val ↔ d.val ∈ x.val := by
  apply not_iff_not.mp
  rw [← read b u (f x).property,← read h a x.property]
  change f x ≤ atChange b u _ ↔ x ≤ atChange h a d
  rw [maps_change,f.le_iff_le]

theorem pairing (p : Bit I) (d : Change I) :
    (onChanges h a b u f d).val ∈ response (onQuestions h a b u f p) ↔
      d.val ∈ response p := by
  have t := naturality h a b u f (ask h a p) d
  rw [← maps_question h a b u f p] at t
  exact t

theorem additive_changes (x y : Change I) :
    onChanges h a b u f (x+y) = onChanges h a b u f x + onChanges h a b u f y := by
  let t := onChanges h a b u f
  apply Subtype.ext
  apply (separate_changes (t (x+y)).property (t x + t y).property).mpr
  intro w
  obtain ⟨p,rfl⟩ := (onQuestions h a b u f).surjective w
  rw [Change.add_val,response_change _ (t x).property (t y).property]
  unfold t
  rw [pairing,pairing,pairing,Change.add_val,response_change _ x.property y.property]

theorem additive_questions (p q : Bit I) :
    onQuestions h a b u f (p+q) = onQuestions h a b u f p + onQuestions h a b u f q := by
  apply response_injective
  ext D
  by_cases d : D ∈ evenFinite J
  · obtain ⟨x,v⟩ := (onChanges h a b u f).surjective ⟨D,d⟩
    have t : (onChanges h a b u f x).val = D := congrArg Subtype.val v
    rw [← t,pairing,response_add,mem_toggle,response_add,mem_toggle,pairing,pairing]
  exact iff_of_false (fun w => d (response_even _ w)) (fun w => d (response_even _ w))

def induced : Change I ≃+ Change J :=
  ⟨onChanges h a b u f,additive_changes h a b u f⟩

def inducedQuestions : Bit I ≃+ Bit J :=
  ⟨onQuestions h a b u f,additive_questions h a b u f⟩

def Acts (f : FamilyOrder C ≃o FamilyOrder B) (e : Change I ≃+ Change J) :=
  ∀ x : FamilyOrder C, ∀ d : Change I, (e d).val ∈ (f x).val ↔ d.val ∈ x.val

theorem action (x : FamilyOrder C) (d : Change I) :
    (induced h a b u f d).val ∈ (f x).val ↔ d.val ∈ x.val := naturality h a b u f x d

include b u in
theorem Acts.unique {e g : Change I ≃+ Change J} (z : Acts f e) (w : Acts f g) :
    e = g := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  apply (separate_changes (e x).property (g x).property).mpr
  intro p
  obtain ⟨m,t⟩ := f.surjective (ask b u p)
  have v := (z m x).trans (w m x).symm
  rw [t] at v
  exact v

include h a b u in
theorem exists_unique_action : ∃! e : Change I ≃+ Change J, Acts f e :=
  ⟨_,action h a b u f,fun _ z => Acts.unique b u f z (action h a b u f)⟩

#print axioms maps_question
#print axioms maps_change
#print axioms naturality
#print axioms pairing
#print axioms additive_changes
#print axioms additive_questions
#print axioms induced
#print axioms inducedQuestions
#print axioms Acts.unique
#print axioms exists_unique_action

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
