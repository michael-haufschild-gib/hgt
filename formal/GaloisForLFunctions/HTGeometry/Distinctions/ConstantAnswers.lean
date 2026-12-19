import GaloisForLFunctions.HTGeometry.Distinctions.PositiveGluing

/-!
# Removing constant answers from every observation

Fixed answers have no effect on gluing. The simultaneous
observation problem therefore descends exactly to the active
places, even when several views become identical.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

def trim (C H : Set (Set I)) := {B | ∃ A ∈ H, B = A ∩ active C}

omit [Fintype I] in
theorem trimmed (a : A ∈ H) : A ∩ active C ∈ trim C H := ⟨A,a,rfl⟩

omit [Fintype I] in
theorem trim_nonempty (C : Set (Set I)) (h : H.Nonempty) : (trim C H).Nonempty :=
  ⟨_,trimmed h.choose_spec⟩

omit [Fintype I] in
theorem trim_in : ⋃₀ (trim C H) ⊆ active C := by
  rintro i ⟨_,⟨A,_,rfl⟩,k⟩
  exact k.2

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem same_on_active (s : Supported C w) (t : Supported C v) (g : Agree w v B)
    (m : A ∩ active C ⊆ B) : Agree w v A :=
  (agree_test s t).mpr fun _ d l => g.sample (fun _ a => m ⟨l a,in_active d a⟩)

omit [IsOrderedAddMonoid R] in
theorem trim_glue : PositiveGlue C H R ↔ PositiveGlue C (trim C H) R := by
  constructor
  · intro g z k p
    let y := fun A => z (A ∩ active C)
    have t (A) (a : A ∈ H) : Supported C (y A) := k.1 _ (trimmed a)
    have m : Compatible C H y := by
      refine ⟨t,fun _ a _ b => same_on_active (t _ a) (t _ b) (k.2 _ (trimmed a) _ (trimmed b)) ?_⟩
      exact fun _ h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩
    obtain ⟨w,j,q⟩ := g y m (fun _ a => p _ (trimmed a))
    refine ⟨w,⟨j.1,?_⟩,q⟩
    rintro _ ⟨A,a,rfl⟩
    exact (j.2 _ a).mono Set.inter_subset_left
  intro g z k p
  have each (B : Set I) : ∃ A, B ∈ trim C H → A ∈ H ∧ B = A ∩ active C := by
    by_cases b : B ∈ trim C H
    · obtain ⟨A,e⟩ := b
      exact ⟨A,fun _ => e⟩
    exact ⟨B,fun n => (b n).elim⟩
  choose f e using each
  have m : Compatible C (trim C H) (fun B => z (f B)) := by
    refine ⟨fun _ b => k.1 _ (e _ b).1,fun A a B b => (k.2 _ (e _ a).1 _ (e _ b).1).mono ?_⟩
    intro i l
    exact ⟨(show i ∈ f A ∩ active C from (e _ a).2 ▸ l.1).1,
      (show i ∈ f B ∩ active C from (e _ b).2 ▸ l.2).1⟩
  obtain ⟨w,j,q⟩ := g _ m (fun _ a => p _ (e _ a).1)
  refine ⟨w,⟨j.1,fun A a => ?_⟩,q⟩
  have b := trimmed (C := C) a
  have l : A ∩ active C ⊆ f (A ∩ active C) := (e _ b).2.le.trans Set.inter_subset_left
  exact same_on_active j.1 (k.1 _ a) ((j.2 _ b).trans
    ((k.2 _ (e _ b).1 _ a).mono fun _ h => ⟨l h,h.1⟩)) Set.Subset.rfl

theorem subcube_glue [Nontrivial R] (a : active C ∈ shattered C) (h : H.Nonempty) :
    PositiveGlue C H R ↔ Decomposable (trim C H) := by
  rw [trim_glue,positive_regions (H := trim C H) (fun _ t =>
    downward a ((Set.subset_sUnion_of_mem t).trans trim_in)) (trim_nonempty _ h),
    and_iff_right (downward a trim_in)]

#print axioms trim_in
#print axioms same_on_active
#print axioms trim_glue
#print axioms subcube_glue

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
