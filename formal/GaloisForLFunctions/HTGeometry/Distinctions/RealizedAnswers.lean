import GaloisForLFunctions.HTGeometry.Distinctions.MedianChanges
import GaloisForLFunctions.HTGeometry.Distinctions.TwoPlaceTests

/-!
# Recovering the median from the realized answers

Orienting each question at a reference point gives a binary
description of the source. Which answers can occur simultaneously
determines whether all common intermediate points exist. This
condition is independent of the chosen reference.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Incidence

open Contrast.Margins

variable {X I : Type*} {F : I → X → X} {A : Set I}
  {M N : Set (X → X)} {B C : Set (Bit X)} {p q : Bit X}
  {f g : X → X} {x y z : X}
variable {m n : X → X → X → X} {a b c u v w : X}

def code (B : Set (Bit X)) (o x : X) : Set B := {p | ¬ p.val.obs o x}

def records (B : Set (Bit X)) (o : X) := Set.range (code B o)

theorem code_iff (o x y : X) (p : B) :
    (p ∈ code B o x ↔ p ∈ code B o y) ↔ p.val.obs x y :=
  not_iff_not.trans (Maps.narrow_triangle p.val.small o x y).symm

theorem code_same (o : X) (B : Set (Bit X)) : code B o o = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p n => n (p.val.obs.refl _)

theorem Separates.inj (h : Separates B) (o : X) : Function.Injective (code B o) :=
  fun _ _ e => h _ _ fun p b => (code_iff o _ _ ⟨p,b⟩).mp (Set.ext_iff.mp e _)

theorem separates_iff (o : X) : Separates B ↔ Function.Injective (code B o) :=
  ⟨fun h => h.inj o,fun t x y e => t (Set.ext fun p =>
    (code_iff o x y p).mpr (e _ p.property))⟩

theorem majority_iff (o : X) (p : B) :
    (p ∈ majority (code B o x) (code B o y) (code B o z) ↔ p ∈ code B o w) ↔
      ((p.val.obs x w ∧ p.val.obs y w) ∨ (p.val.obs x w ∧ p.val.obs z w) ∨
        (p.val.obs y w ∧ p.val.obs z w)) := by
  rw [majority_match,code_iff,code_iff,code_iff]

theorem middle_iff (o : X) : Middle B x y z w ↔
    majority (code B o x) (code B o y) (code B o z) = code B o w := by
  constructor
  · intro h
    apply Set.ext
    intro p
    apply (majority_iff o p).mpr
    have k {x y : X} (t : Between B x y w) (e : p.val.obs x y) :
        p.val.obs x w ∧ p.val.obs y w :=
      ⟨p.val.obs.symm (t _ p.property e),p.val.obs.symm (t.symm _ p.property (p.val.obs.symm e))⟩
    rcases p.val.small x y z with t|t|t
    · exact Or.inl (k h.1 t)
    · exact Or.inr (Or.inr (k h.2.2 t))
    exact Or.inr (Or.inl (k h.2.1 t))
  intro t
  have q (p : Bit X) (r : p ∈ B) := (majority_iff (x := x) (y := y)
    (z := z) (w := w) o ⟨p,r⟩).mp (Set.ext_iff.mp t _)
  refine ⟨fun p r u => ?_,fun p r u => ?_,fun p r u => ?_⟩
  · rcases q p r with ⟨v,_⟩|⟨v,_⟩|⟨v,_⟩
    · exact p.obs.symm v
    · exact p.obs.symm v
    exact p.obs.symm (p.obs.trans u v)
  · rcases q p r with ⟨v,_⟩|⟨v,_⟩|⟨_,v⟩
    · exact p.obs.symm v
    · exact p.obs.symm v
    exact p.obs.symm (p.obs.trans u v)
  rcases q p r with ⟨_,v⟩|⟨_,v⟩|⟨v,_⟩
  · exact p.obs.symm v
  · exact p.obs.symm (p.obs.trans u v)
  exact p.obs.symm v

theorem has_median (h : Separates B) (o : X) :
    (∃ m, Median B m) ↔ MajorityClosed (records B o) := by
  constructor
  · rintro ⟨m,k⟩ _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    exact ⟨_,((middle_iff o).mp (k.2 x y z)).symm⟩
  intro k
  have a (x y z : X) : ∃ w, Middle B x y z w := by
    obtain ⟨w,t⟩ := k _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    exact ⟨w,(middle_iff o).mpr t.symm⟩
  exact ⟨fun x y z => (a x y z).choose,h,fun x y z => (a x y z).choose_spec⟩

theorem finite_test (t : B.Finite) (h : Separates B) (o : X) :
    (∃ m, Median B m) ↔ stage (records B o) 2 = records B o := by
  letI : Finite B := t
  rw [has_median h o,pair_test]

theorem intervals_determine (t : B.Finite) (h : Separates B) (o : X)
    (k : stage (records B o) 2 = records B o) :
    Facet (maps B) ∧ ∃! m, Median B m ∧ ∀ f, f ∈ maps B ↔ Nonexpanding m f := by
  obtain ⟨m,v⟩ := (finite_test t h o).mpr k
  exact ⟨v.facet,m,⟨v,fun _ => v.map_iff⟩,fun _ l => l.1.unique v⟩

#print axioms separates_iff
#print axioms middle_iff
#print axioms has_median
#print axioms finite_test
#print axioms intervals_determine

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
