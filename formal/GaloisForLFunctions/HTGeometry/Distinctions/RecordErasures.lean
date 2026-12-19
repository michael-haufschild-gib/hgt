import GaloisForLFunctions.HTGeometry.Distinctions.LocalErasures

/-!
# Erasing individual records

The new answer to each question may use only that question's
retained input. On the retained questions all answers must be
preserved. This forces a common exterior on every output.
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

def Allowed (C : Set (Set I)) (A o : Set I) := ∀ S ∈ C, patch A o S ∈ C

def EraseOne (C : Set (Set I)) (A : Set I) (f : Set I → Set I) :=
  (∀ S ∈ C, f S ∈ C ∧ f S ∈ block entry A S) ∧
  ∀ B S T, S ∈ C → T ∈ C → T ∈ block entry (A ∩ B) S → f T ∈ block entry B (f S)

theorem patch_eq (s : T ∈ block entry A S) (o' : T ∈ block entry Aᶜ o) :
    T = patch A o S := by
  ext i
  by_cases m : i ∈ A
  · exact (match_iff.mp s i m).trans (match_iff.mp (patch_in _ _ _) i m).symm
  exact (match_iff.mp o' i m).trans (match_iff.mp (patch_out _ _ _) i m).symm

theorem patch_comp (A B o u S : Set I) :
    patch A o (patch B u S) = patch (A ∩ B) (patch A o u) S := by
  ext i
  simp only [patch,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

theorem patch_self (A B o S : Set I) :
    patch A o (patch B o S) = patch (A ∩ B) o S := by
  rw [patch_comp,show patch A o o = o by ext; simp [patch]]

theorem Allowed.erase (p : Allowed C A o) : EraseOne C A (patch A o) := by
  refine ⟨fun _ s => ⟨p _ s,patch_in _ _ _⟩,fun B S T _ _ t => match_iff.mpr fun i m => ?_⟩
  by_cases k : i ∈ A
  · exact (match_iff.mp (patch_in _ _ _) _ k).trans
      ((match_iff.mp t _ ⟨k,m⟩).trans (match_iff.mp (patch_in _ _ _) _ k).symm)
  exact (match_iff.mp (patch_out _ _ _) _ k).trans (match_iff.mp (patch_out _ _ _) _ k).symm

theorem EraseOne.at_record (t : EraseOne C A f) (s : S ∈ C) (b : T ∈ C) :
    f T = patch A (f S) T :=
  patch_eq (t.1 _ b).2 (t.2 Aᶜ S T s b (fun _ h => (h.2 h.1).elim))

theorem deterministic : EraseOne C A f ↔
    ∃ o, Allowed C A o ∧ ∀ S ∈ C, f S = patch A o S := by
  constructor
  · intro p
    by_cases t : C.Nonempty
    · obtain ⟨S,s⟩ := t
      exact ⟨_,fun T a => (p.at_record s a) ▸ (p.1 _ a).1,fun _ a => p.at_record s a⟩
    exact ⟨∅,fun _ a => (t ⟨_,a⟩).elim,fun _ a => (t ⟨_,a⟩).elim⟩
  rintro ⟨o,t,e⟩
  refine ⟨fun S m => ?_,fun B S T s b k => ?_⟩
  · rw [e _ m]; exact t.erase.1 _ m
  rw [e _ b,e _ s]
  exact t.erase.2 _ _ _ s b k

#print axioms patch_eq
#print axioms patch_comp
#print axioms patch_self
#print axioms Allowed.erase
#print axioms EraseOne.at_record
#print axioms deterministic

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
