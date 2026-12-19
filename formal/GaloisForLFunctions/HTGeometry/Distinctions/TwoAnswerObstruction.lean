import GaloisForLFunctions.HTGeometry.Distinctions.DiagonalMinor

/-!
# An order-sensitive test with just two answers

After taking minors, all failures of witness order have the
same form. One order gives the full family, the other the
empty family. The criterion works without naming which
direction of dependence occurs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

theorem diagonal_allows (a : i ∈ toggle T S) (n : i ≠ j) :
    possible (diagonal i j S T) {j} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro U
  apply possible_iff.mpr
  rw [mem_toggle] at a
  by_cases t : i ∈ U ↔ i ∈ S
  · exact ⟨_,diagonal_iff.mpr (.inl
      ⟨(match_iff.mp (patch_out {j} U S) _ n).trans t,match_iff.mp (patch_in {j} U S) _ rfl⟩),
      patch_out _ _ _⟩
  exact ⟨_,diagonal_iff.mpr (.inr
    ⟨(match_iff.mp (patch_out {j} U T) _ n).trans (by tauto),
      match_iff.mp (patch_in {j} U T) _ rfl⟩),patch_out _ _ _⟩

theorem diagonal_excludes (b : j ∈ toggle T S) (n : i ≠ j) :
    rooms (diagonal i j S T) {i} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro U s
  have k := diagonal_iff.mp (contains s)
  have l := diagonal_iff.mp (room_iff.mp s (toggle {i} U) (by rw [return_diff]))
  simp only [mem_toggle,Set.mem_singleton_iff,n.symm] at l
  rw [mem_toggle] at b
  tauto

def Detect (C : Set (Set I)) (i j : I) :=
  rooms (possible C {j}) {i} = Set.univ ∧ possible (rooms C {i}) {j} = ∅

theorem detects_diagonal (a : i ∈ toggle T S) (b : j ∈ toggle T S) (n : i ≠ j) :
    Detect (diagonal i j S T) i j := by
  rw [Detect,diagonal_allows a n,diagonal_excludes b n]
  exact ⟨Set.eq_univ_of_forall fun _ _ _ => trivial,
    Set.eq_empty_iff_forall_notMem.mpr fun _ s => (possible_iff.mp s).choose_spec.1⟩

theorem Detect.failure (h : Detect C i j) (n : i ≠ j) : ¬Commuting C := by
  intro p
  have e := p {i} {j} (Set.disjoint_left.mpr (by rintro _ rfl k; exact n k))
  rw [h.1,h.2] at e
  exact (show (∅ : Set I) ∈ (∅ : Set (Set I)) from e.le (Set.mem_univ _)).elim

theorem two_answer_test [Finite I] :
    ¬Commuting C ↔ ∃ H, Minor C H ∧ ∃ i j, i ≠ j ∧ Detect H i j := by
  constructor
  · rw [finite_witness]
    intro h
    obtain ⟨S,T,i,a,j,b,n,m⟩ := forbidden h
    exact ⟨_,m,i,j,n,detects_diagonal a b n⟩
  rintro ⟨H,m,i,j,n,k⟩ h
  exact k.failure n (finite_witness.mpr (m.inherits (finite_witness.mp h)))

theorem diagonal_minor [Finite I] :
    ¬Independent C ↔
    ∃ S T, ∃ i ∈ toggle T S, ∃ j ∈ toggle T S, i ≠ j ∧ Minor C (diagonal i j S T) := by
  refine ⟨forbidden,?_⟩
  rintro ⟨S,T,i,a,j,b,n,m⟩ p
  exact (detects_diagonal a b n).failure n (finite_witness.mpr (m.inherits p))

#print axioms diagonal_allows
#print axioms diagonal_excludes
#print axioms detects_diagonal
#print axioms Detect.failure
#print axioms two_answer_test
#print axioms diagonal_minor

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
