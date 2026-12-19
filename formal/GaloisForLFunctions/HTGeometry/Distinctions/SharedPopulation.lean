import GaloisForLFunctions.HTGeometry.Distinctions.MovePopulation

/-!
# One population across all observations

For every retained set, an individual population witnesses the
reported totals. Ask for one population giving the same reports
everywhere. Equality on overlaps is sufficient for every family
exactly at the equality case of the shattering bounds.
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

def Compatible (C H : Set (Set I)) (z : Set I → Set I → R) :=
  (∀ A ∈ H, Supported C (z A)) ∧
  ∀ A ∈ H, ∀ B ∈ H, Agree (z A) (z B) (A ∩ B)

def Joint (C H : Set (Set I)) (z : Set I → Set I → R) (w : Set I → R) :=
  Supported C w ∧ ∀ A ∈ H, Agree w (z A) A

def Glues (C H : Set (Set I)) (R : Type*) [AddCommGroup R] :=
  ∀ z : Set I → Set I → R, Compatible C H z → ∃ w, Joint C H z w

def observed (H : Set (Set I)) := {T | ∃ A ∈ H, T ⊆ A}

variable {z : Set I → Set I → R}

theorem Joint.consistency (s : ∀ A ∈ H, Supported C (z A)) (j : Joint C H z w) :
    Compatible C H z :=
  ⟨s,fun _ a _ b => ((j.2 _ a).mono Set.inter_subset_left).symm.trans
    ((j.2 _ b).mono Set.inter_subset_right)⟩

def value (H : Set (Set I)) (z : Set I → Set I → R) (D : Set I) :=
  if t : D ∈ observed H then moment (z t.choose) D else 0

theorem Compatible.value_at (k : Compatible C H z) (a : A ∈ H) (l : D ⊆ A) :
    value H z D = moment (z A) D := by
  have t : D ∈ observed H := ⟨A,a,l⟩
  rw [value,dif_pos t]
  exact (k.2 _ t.choose_spec.1 _ a).sample fun _ u => ⟨t.choose_spec.2 u,l u⟩

theorem joint_iff (k : Compatible C H z) (s : Supported C w) :
    Joint C H z w ↔ ∀ D ∈ shattered C, D ∈ observed H → moment w D = value H z D := by
  constructor
  · rintro j D _ ⟨A,a,l⟩
    exact ((j.2 A a).sample l).trans (k.value_at a l).symm
  intro m
  exact ⟨s,fun A a => (agree_test s (k.1 _ a)).mpr
    fun _ d l => (m _ d ⟨A,a,l⟩).trans (k.value_at a l)⟩

theorem Independent.glues (h : Independent C) (H : Set (Set I)) :
    Glues C H R := by
  intro z k
  have t := reconstructs h (value H z)
  exact ⟨_,(joint_iff k t.1).mpr fun _ d _ => t.2 _ d⟩

/-- A single canonical collection of observations tests universal gluing. -/
theorem glue_test [Nontrivial R] :
    Glues C (shattered C) R ↔ Independent C := by
  refine ⟨fun h => ?_,fun k => k.glues _⟩
  apply (free_iff_independent (R := R)).mp
  intro g
  let m := expand g
  have choices (A : Set I) :
      ∃ v : Set I → R, A ∈ shattered C →
        Supported C v ∧ ∀ B ⊆ A, moment v B = m B := by
    by_cases t : A ∈ shattered C
    · obtain ⟨v,w⟩ := prescribe t m
      exact ⟨v,fun _ => w⟩
    exact ⟨0,fun u => (t u).elim⟩
  choose z k using choices
  have matched : Compatible C (shattered C) z := by
    refine ⟨fun _ a => (k _ a).1,fun A a B b => agree_complete.mpr fun D t => ?_⟩
    exact ((k _ a).2 D (t.trans Set.inter_subset_left)).trans
      ((k _ b).2 D (t.trans Set.inter_subset_right)).symm
  obtain ⟨w,u,v⟩ := h z matched
  refine ⟨fun S => w S.val,funext fun D => ?_⟩
  rw [samples,from_supported u,(v _ D.property).sample Set.Subset.rfl,
    (k _ D.property).2 _ Set.Subset.rfl]
  exact expand_apply g D

theorem all_gluing [Nontrivial R] :
    (∀ H, Glues C H R) ↔ C.ncard = (shattered C).ncard := by
  rw [exact_upper]
  exact ⟨fun k => glue_test.mp (k _),fun k => k.glues⟩

#print axioms Joint.consistency
#print axioms Compatible.value_at
#print axioms joint_iff
#print axioms Independent.glues
#print axioms glue_test
#print axioms all_gluing

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
