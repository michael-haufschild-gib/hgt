import GaloisForLFunctions.HTGeometry.Distinctions.MinimalObstructions

/-!
# All record restrictions from one collection of least reports

For fixed observations, restricting records discards exactly
the elementary patterns using a forbidden record. The remaining
patterns must be single valued and have a common realization.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] {E F : Set (Set I × Set I)}

def carriers (E : Set (Set I × Set I)) := Prod.snd '' E

theorem possible_restrict :
    E ∈ possible C H ℤ ↔ E ∈ possible Set.univ H ℤ ∧ carriers E ⊆ C := by
  constructor
  · intro h
    have l : carriers E ⊆ C := by
      rintro _ ⟨⟨A,T⟩,p,rfl⟩
      exact (possible_range h p).2
    obtain ⟨z,k,p,rfl⟩ := h
    exact ⟨⟨z,⟨fun _ _ => all_supported _,k.2⟩,p,rfl⟩,l⟩
  rintro ⟨⟨z,k,p,rfl⟩,l⟩
  exact ⟨z,⟨fun A a T n => by_contra fun q => n (l ⟨(A,T),⟨a,q⟩,rfl⟩),k.2⟩,p,rfl⟩

theorem atom_restrict :
    Atomic C H E ↔ Atomic Set.univ H E ∧ carriers E ⊆ C := by
  constructor
  · intro t
    obtain ⟨p,l⟩ := possible_restrict.mp t.1
    refine ⟨⟨p,t.2.1,fun F f n g => t.2.2 F (possible_restrict.mpr ⟨f,?_⟩) n g⟩,l⟩
    exact (Set.image_mono g).trans l
  rintro ⟨a,l⟩
  exact ⟨possible_restrict.mpr ⟨a.1,l⟩,a.2.1,
    fun F f => a.2.2 F (possible_restrict.mp f).1⟩

def forbidden (H : Set (Set I)) :=
  {L | ∃ E, Atomic Set.univ H E ∧ ¬SingleRows H E ∧ carriers E = L}

def Avoids (C H : Set (Set I)) := ∀ L ∈ forbidden H, ¬ L ⊆ C

theorem avoids_iff : Avoids C H ↔ ∀ E, Atomic C H E → SingleRows H E := by
  constructor
  · intro k E e
    obtain ⟨a,l⟩ := atom_restrict.mp e
    exact by_contra fun n => k _ ⟨E,a,n,rfl⟩ l
  rintro k _ ⟨E,e,n,rfl⟩ l
  exact n (k E (atom_restrict.mpr ⟨e,l⟩))

omit [Fintype I] in
theorem extension_all (H : Set (Set I)) : ExtendsRecords Set.univ H :=
  fun S _ => ⟨S,Set.mem_univ _,fun _ _ _ _ => (entry _).refl _⟩

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [Nontrivial R]

theorem all_record_families (h : H.Nonempty) :
    PositiveGlue C H R ↔ ExtendsRecords C H ∧ Avoids C H := by
  rw [split_test h,avoids_iff]

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [Nontrivial R] in
theorem no_forbidden (h : H.Nonempty) : forbidden H = ∅ ↔ Decomposable H := by
  rw [← full_gluing (R := ℤ) h,all_record_families h,and_iff_right (extension_all H)]
  exact ⟨fun e _ t => by rw [e] at t; exact t.elim,fun g =>
    Set.eq_empty_iff_forall_notMem.mpr fun _ l => g _ l (Set.subset_univ _)⟩

#print axioms possible_restrict
#print axioms atom_restrict
#print axioms avoids_iff
#print axioms all_record_families
#print axioms no_forbidden

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
