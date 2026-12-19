import GaloisForLFunctions.HTGeometry.Distinctions.ErasedAnswer

/-!
# A fact which needs every reading at every outcome

Suppose all the readings together decide a fact. Omit any one,
and the fact is undecided at every attainable outcome. No weights,
independence, or bound on the number of answers are required.
Every finite pattern of disagreement can then be produced with
a prescribed truth value. At minimum population this determines
all the raw readings.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

open Observations
variable {I X : Type*} {F : I → Setoid X} {A : Set I} {o x y : X}
  {P : Set X} {D : Set A}

def Needs (F : I → Setoid X) (A : Set I) (P : Set X) :=
  Readable F A P ∧
  ∀ i : A, ∀ x, ∃ y ∈ block F (A \ {i.val}) x, (y ∈ P ↔ x ∉ P)

theorem anchor (F : I → Setoid X) (A : Set I) (o : X) : pattern F A o o = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun i p => p ((F i.val).refl _)

theorem same_remaining (i : A) (k : y ∈ block F (A \ {i.val}) x) (o : X) :
    SameExcept i (pattern F A o y) (pattern F A o x) := by
  intro j n
  have g := k _ ⟨j.property,fun e => n (Subtype.ext e)⟩
  exact not_congr ⟨fun u => (F _).trans u ((F _).symm g),fun u => (F _).trans u g⟩

theorem full_of_missing (i : A) (k : y ∈ block F (A \ {i.val}) x)
    (m : F i.val x y) : y ∈ block F A x := by
  intro j p
  by_cases e : j = i.val
  · rwa [e]
  exact k _ ⟨p,e⟩

theorem Needs.step (h : Needs F A P) (i : A) (t : i ∉ pattern F A o x) :
    ∃ y, pattern F A o y = insert i (pattern F A o x) ∧ (y ∈ P ↔ x ∉ P) := by
  obtain ⟨y,k,w⟩ := h.2 i x
  have b : i ∈ pattern F A o y := by
    intro r
    have a : F i.val o x := by_contra t
    have u := h.1 x y (full_of_missing i k ((F _).trans ((F _).symm a) r))
    tauto
  refine ⟨y,?_,w⟩
  rw [insert_toggle t]
  exact ((two_lifts i _ _).mp (same_remaining i k o)).resolve_left fun e => t (e ▸ b)

theorem Needs.realize (h : Needs F A P) (o : X) (d : D.Finite) :
    ∃ y, pattern F A o y = D ∧ ((y ∈ P ↔ o ∈ P) ↔ Even D.ncard) := by
  induction D,d using Set.Finite.induction_on with
  | empty =>
    exact ⟨o,anchor _ _ _,iff_of_true Iff.rfl (by rw [Set.ncard_empty]; exact ⟨0,rfl⟩)⟩
  | @insert i D a t ih =>
    obtain ⟨x,rfl,w⟩ := ih
    obtain ⟨y,g,p⟩ := h.step i a
    refine ⟨y,g,?_⟩
    rw [Set.ncard_insert_of_notMem a t,Nat.even_add_one]
    tauto

theorem Needs.onto (h : Needs F A P) (o : X) [Finite A] :
    Function.Surjective (pattern F A o) := by
  intro D
  obtain ⟨y,g,_⟩ := h.realize o (Set.toFinite D)
  exact ⟨y,g⟩

def Decoded (F : I → Setoid X) (A : Set I) (o : X) (P : Set X) :=
  ∀ x y, pattern F A o x = pattern F A o y → (x ∈ P ↔ y ∈ P)

theorem narrow_at (n : ∀ i : A, Narrow (F i.val)) (o x y : X) (i : A) :
    F i.val x y ↔ (i ∈ pattern F A o x ↔ i ∈ pattern F A o y) := by
  rw [Maps.narrow_triangle (n i) o x y]
  exact not_iff_not.symm

theorem Needs.decode (h : Needs F A P) (o : X) (n : ∀ i : A, Narrow (F i.val)) :
    Decoded F A o P := by
  intro x y e
  apply h.1
  intro i k
  exact (narrow_at n o x y ⟨i,k⟩).mpr (Set.ext_iff.mp e _)

theorem Needs.formula [Finite A] (h : Needs F A P) (g : Decoded F A o P) (x : X) :
    (x ∈ P ↔ o ∈ P) ↔ Even (pattern F A o x).ncard := by
  obtain ⟨y,k,w⟩ := h.realize o (Set.toFinite (pattern F A o x))
  rw [g _ _ k.symm]
  exact w

def reports (F : I → Setoid X) (A : Set I) (o : X) (P : Set X) :=
  {D | ∃ x, pattern F A o x = D ∧ (x ∈ P ↔ o ∈ P)}

theorem Needs.reports_eq [Finite A] (h : Needs F A P) (g : Decoded F A o P) :
    reports F A o P = evenReports A := by
  ext D
  constructor
  · rintro ⟨x,rfl,w⟩
    exact (h.formula g x).mp w
  intro t
  obtain ⟨y,p,r⟩ := h.realize o (Set.toFinite D)
  exact ⟨y,p,r.mpr t⟩

def opposite (F : I → Setoid X) (A : Set I) (o : X) (P : Set X) :=
  {D | ∃ x, pattern F A o x = D ∧ ¬(x ∈ P ↔ o ∈ P)}

theorem disjoint_iff :
    Disjoint (reports F A o P) (opposite F A o P) ↔ Decoded F A o P := by
  constructor
  · intro k x y e
    have rule (x y : X) (r : pattern F A o x = pattern F A o y)
        (a : x ∈ P ↔ o ∈ P) : y ∈ P ↔ o ∈ P :=
      by_contra fun v => Set.disjoint_left.mp k
        (show pattern F A o y ∈ reports F A o P from ⟨_,r,a⟩) ⟨y,rfl,v⟩
    have u := rule x y e
    have v := rule y x e.symm
    tauto
  intro h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl,g⟩ ⟨y,e,w⟩
  exact w ((h y x e).trans g)

theorem Needs.recover [Finite A] (h : Needs F A P) (g : Decoded F A o P) :
    Completes (reports F A o P) := by
  rw [h.reports_eq g]
  exact even_completes _

#print axioms Needs.realize
#print axioms Needs.onto
#print axioms Needs.decode
#print axioms Needs.formula
#print axioms Needs.reports_eq
#print axioms disjoint_iff
#print axioms Needs.recover

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
