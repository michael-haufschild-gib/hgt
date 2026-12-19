import GaloisForLFunctions.HTGeometry.Distinctions.LostDifferences

/-!
# A universal object for simultaneous prediction

Keep exactly the answer patterns that actually occur on all
predicting questions. Each original change descends uniquely.
Every map of the original dynamics to any observable system
factors uniquely through this one.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {Y Z : Type*} {G : I → Y → Y} {L : I → Z → Z} {q : X → Y} {r : Y → Z}

/-- The actual patterns, with no completion or independence assumption. -/
def patterns (F : I → X → X) (A : Set I) := Set.range (answer F A)

def record (F : I → X → X) (A : Set I) (x : X) : patterns F A := ⟨_,x,rfl⟩

theorem record_eq : record F A x = record F A y ↔ lost F A x y :=
  ⟨fun e => congrArg Subtype.val e,fun h => Subtype.ext h⟩

theorem onto (F : I → X → X) (A : Set I) : Function.Surjective (record F A) :=
  fun t => ⟨_,Subtype.ext t.property.choose_spec⟩

def changeOn (F : I → X → X) (A : Set I) (i : I) (t : patterns F A) :=
  if i ∈ A then record F A (F i t.property.choose) else t

def Respects (F : I → X → X) (G : I → Y → Y) (A : Set I) (q : X → Y) :=
  ∀ i ∈ A, ∀ x, q (F i x) = G i (q x)

theorem Respects.comp (s : Respects F G A q) (t : Respects G L A r) :
    Respects F L A (r ∘ q) :=
  fun _ a _ => (congrArg r (s _ a _)).trans (t _ a _)

theorem records_changes (F : I → X → X) (A : Set I) :
    Respects F (changeOn F A) A (record F A) := by
  intro i a x
  rw [changeOn,if_pos a]
  apply record_eq.mpr
  exact evolves a (show answer F A x = answer F A (record F A x).property.choose from
    (record F A x).property.choose_spec.symm)

theorem Respects.pulls (s : Respects F G A q) {T : Set Y} (t : T ∈ questions G A) :
    q ⁻¹' T ∈ questions F A := by
  intro i a
  obtain ⟨u,k⟩ := t i a
  exact ⟨u,fun x => by rw [Set.mem_preimage,s _ a,k]; rfl⟩

def coordinate (p : questions F A) := {t : patterns F A | p ∈ t.val}

theorem coordinate_predicts (p : questions F A) :
    coordinate p ∈ questions (changeOn F A) A := by
  intro i a
  obtain ⟨u,t⟩ := p.property i a
  refine ⟨u,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := onto F A y
  rw [← records_changes F A i a]
  exact t x

theorem patterns_observable (F : I → X → X) (A : Set I) : Observable (changeOn F A) A :=
  observable_iff.mpr fun _ _ k => Subtype.ext (Set.ext fun p => k _ (coordinate_predicts p))

theorem Respects.identifies (s : Respects F G A q) (o : Observable G A)
    (h : lost F A x y) : q x = q y :=
  observable_iff.mp o _ _ fun T t => unavoidable (P := q ⁻¹' T) (x := x) (y := y) (s.pulls t) h

theorem universal (s : Respects F G A q) (o : Observable G A) :
    ∃! r : patterns F A → Y, Respects (changeOn F A) G A r ∧ r ∘ record F A = q := by
  let r : patterns F A → Y := fun t => q t.property.choose
  have e (x) : r (record F A x) = q x :=
    s.identifies o (show answer F A _ = answer F A x from (record F A x).property.choose_spec)
  refine ⟨r,⟨?_,funext e⟩,?_⟩
  · intro i a y
    obtain ⟨x,rfl⟩ := onto F A y
    rw [← records_changes F A i a,e,e,s i a]
  intro f h
  funext y
  obtain ⟨x,rfl⟩ := onto F A y
  exact (congrFun h.2 x).trans (e x).symm

theorem every_question : P ∈ questions F A ↔
    ∃! T ∈ questions (changeOn F A) A, record F A ⁻¹' T = P := by
  constructor
  · intro p
    refine ⟨coordinate ⟨P,p⟩,⟨coordinate_predicts _,rfl⟩,fun T t => Set.ext fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto F A y
    exact Set.ext_iff.mp t.2 x
  rintro ⟨T,⟨t,rfl⟩,_⟩
  exact (records_changes _ _).pulls t

#print axioms record_eq
#print axioms onto
#print axioms Respects.comp
#print axioms records_changes
#print axioms Respects.pulls
#print axioms patterns_observable
#print axioms Respects.identifies
#print axioms universal
#print axioms every_question

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
