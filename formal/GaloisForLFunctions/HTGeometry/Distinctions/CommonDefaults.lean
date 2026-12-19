import GaloisForLFunctions.HTGeometry.Distinctions.RecordErasures

/-!
# The shape of record families permitting every reset

A common default exists exactly when the records become a
lower family after reversing selected answers. For finitely
many places it suffices to forget one place at a time, with
no consistency requirement on the individual choices.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {o u : Set I} {f g : Set I → Set I} {P : Set I → Set I → Set I}

def Center (C : Set (Set I)) (o : Set I) := ∀ A, Allowed C A o

theorem oriented_ideal : Center C o ↔ ∀ S ∈ C, ∀ T, toggle T o ⊆ toggle S o → T ∈ C := by
  constructor
  · intro h S s T l
    have k : T = patch (toggle T o) o S := by
      apply patch_eq
      · refine match_iff.mpr fun i p => ?_
        have q := l p
        rw [mem_toggle] at p q
        tauto
      exact match_iff.mpr fun i m => not_not.mp m
    exact k.symm ▸ h _ S s
  intro h A S s
  apply h S s
  intro i m p
  by_cases n : i ∈ A
  · exact m ((match_iff.mp (patch_in _ _ _) _ n).trans p)
  exact m (match_iff.mp (patch_out _ _ _) _ n)

theorem Center.belongs (p : Center C o) (l : C.Nonempty) : o ∈ C := by
  obtain ⟨_,s⟩ := l
  exact oriented_ideal.mp p _ s o (by rw [toggle_same]; exact Set.empty_subset _)

theorem Allowed.change (h : Allowed C A o) (k : u ∈ block entry Aᶜ o) : Allowed C A u := by
  intro S s
  have e : patch A u S = patch A o S :=
    patch_eq (patch_in _ _ _) (fun i m => (entry _).trans (k i m) (patch_out _ _ _ i m))
  rw [e]; exact h _ s

theorem Allowed.meet (h : Allowed C A o) (k : Allowed C B o) : Allowed C (A ∩ B) o :=
  fun _ m => (patch_self A B o _) ▸ h _ (k _ m)

theorem single_center [Finite I] :
    Center C o ↔ ∀ i, Allowed C ({i} : Set I)ᶜ o := by
  refine ⟨fun h _ => h _,fun t A => ?_⟩
  have every (D : Set I) (s : D.Finite) : Allowed C Dᶜ o := by
    induction D,s using Set.Finite.induction_on with
    | empty =>
      intro S m
      rw [Set.compl_empty,show patch Set.univ o S = S by simp [patch]]
      exact m
    | @insert i D _ _ ih =>
      rw [show (insert i D)ᶜ = ({i} : Set I)ᶜ ∩ Dᶜ by ext; simp]
      exact (t i).meet ih
  simpa only [compl_compl] using every Aᶜ (Set.toFinite _)

theorem single_choices [Finite I] :
    (∀ i, ∃ o, Allowed C ({i} : Set I)ᶜ o) ↔ ∃ o, Center C o := by
  constructor
  · intro p
    choose u k using p
    refine ⟨{i | i ∈ u i},single_center.mpr fun i => (k i).change ?_⟩
    rw [compl_compl,match_iff]
    rintro _ rfl
    exact Iff.rfl
  rintro ⟨o,h⟩ i
  exact ⟨_,h _⟩

theorem deterministic_all [Finite I] :
    (∀ A, ∃ f, EraseOne C A f) ↔ ∃ o, Center C o := by
  constructor
  · intro k
    apply single_choices.mp
    intro i
    obtain ⟨f,t⟩ := k ({i} : Set I)ᶜ
    obtain ⟨o,p,_⟩ := deterministic.mp t
    exact ⟨_,p⟩
  rintro ⟨o,p⟩ A
  exact ⟨_,(p A).erase⟩

#print axioms oriented_ideal
#print axioms Center.belongs
#print axioms Allowed.change
#print axioms Allowed.meet
#print axioms single_center
#print axioms single_choices
#print axioms deterministic_all

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
