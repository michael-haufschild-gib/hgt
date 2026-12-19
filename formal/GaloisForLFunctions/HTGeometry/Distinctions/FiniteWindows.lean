import GaloisForLFunctions.HTGeometry.Distinctions.TwoAnswerObstruction
import GaloisForLFunctions.HTGeometry.Distinctions.FiniteObstructions
import GaloisForLFunctions.HTGeometry.Distinctions.ForbiddenPatterns
import Mathlib.Order.Filter.Finite

/-!
# Independence on all finite windows

On an infinite set of questions the completion keeps every record
which passes all finite inspections. Cubes with an anchor in each
finite window lift to a global cube in the completion by taking an
ultralimit of their anchors. The fixed exterior can be infinite.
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

open Filter

def window (C : Set (Set I)) (D : Set I) := possible C Dᶜ

theorem window_iff : S ∈ window C D ↔ Possible C D S := by
  rw [window,possible_iff,compl_compl]
  rfl

theorem completion_window (d : D.Finite) : window (completion C) D = window C D := by
  ext S
  rw [window_iff,window_iff]
  exact ⟨fun ⟨T,t,k⟩ => (t _ d).transport k,
    fun ⟨T,t,k⟩ => ⟨T,original _ t,k⟩⟩

def inspect (I : Type*) := Ultrafilter.of (atTop : Filter (Finset I))

theorem inspect_large (d : D.Finite) : ∀ᶠ E in (inspect I).toFilter, D ⊆ (↑(E : Finset I) : Set I) := by
  have t : ∀ᶠ E in (inspect I).toFilter, d.toFinset ≤ E :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  exact t.mono fun _ h _ a => h (d.mem_toFinset.mpr a)

theorem inspect_close (p : Finset I → Set I) (d : D.Finite) :
    ∀ᶠ E in (inspect I).toFilter, p E ∈ block entry D (Dynamics.limitQuestion (inspect I) p) := by
  simp only [match_iff]
  exact (eventually_all_finite d).mpr fun i _ => Dynamics.near _ _ i

theorem lift_anchor (p : Finset I → Set I)
    (t : ∀ E : Finset I, p E ∈ rooms (window C ↑E) A) :
    Dynamics.limitQuestion (inspect I) p ∈ rooms (completion C) A := by
  intro T b D d
  obtain ⟨E,a,k⟩ := ((inspect_large d).and (inspect_close p d)).exists
  have e := window_iff.mp (t E (patch_out A (p E) T))
  refine (e.down a).transport (match_iff.mpr fun i l => ?_)
  by_cases n : i ∈ A
  · exact match_iff.mp (patch_in A (p E) T) _ n
  exact (match_iff.mp (patch_out A (p E) T) _ n).trans
    ((match_iff.mp k _ l).trans (match_iff.mp b _ n).symm)

theorem across_faces (h : ∀ D : Set I, D.Finite → Independent (window C D)) :
    Hereditary (completion C) := by
  intro B o A a
  have f (E : Finset I) : A ∈ fixedOutside (face (window C E) (B ∩ ↑E) o) := by
    apply face_inherits (h _ E.finite_toSet) (E.finite_toSet.inter_of_right _) o
    intro T
    obtain ⟨U,⟨u,g⟩,k⟩ := a T
    exact ⟨U,⟨window_iff.mpr (u _ E.finite_toSet),fun _ t => g _ t.1⟩,k⟩
  choose p t using f
  have r (E : Finset I) : p E ∈ rooms (face (window C E) (B ∩ ↑E) o) A := t E
  have b : Dynamics.limitQuestion (inspect I) p ∈ rooms (completion C) A :=
    lift_anchor p fun E _ e => (r E e).1
  refine ⟨_,fun T e => ⟨b e,match_iff.mpr fun i l => ?_⟩⟩
  obtain ⟨E,m,k⟩ := ((inspect_large (Set.finite_singleton i)).and
    (Dynamics.near (inspect I) p i)).exists
  exact (match_iff.mp e i (Set.disjoint_right.mp (avoids_fixed a) l)).trans
    (k.symm.trans (match_iff.mp (contains (r E)).2 i ⟨l,m rfl⟩))

theorem finite_windows :
    Independent (completion C) ↔ ∀ D : Set I, D.Finite → Independent (window C D) := by
  refine ⟨fun h D d => ?_,fun h => (across_faces h).global⟩
  rw [← completion_window d]
  exact possible_preserves h _

theorem completion_orders : Commuting (completion C) ↔ Independent (completion C) :=
  witness_orders.trans ⟨Hereditary.global,fun p => across_faces (finite_windows.mp p)⟩

theorem closed_orders (c : completion C = C) : Commuting C ↔ Independent C := by
  simpa only [c] using (completion_orders (C := C))

#print axioms completion_window
#print axioms inspect_close
#print axioms lift_anchor
#print axioms across_faces
#print axioms finite_windows
#print axioms completion_orders
#print axioms closed_orders

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
