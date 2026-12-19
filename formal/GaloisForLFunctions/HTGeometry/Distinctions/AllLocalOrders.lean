import GaloisForLFunctions.HTGeometry.Distinctions.LocalOrders

/-!
# Local tests determine the completed geometry

An event depending on a finite set of answers stays so after
either kind of quantification. Single-place interchanges on
its minors therefore imply the full law on every window and
then on the completion.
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

theorem forget_window (C : Set (Set I)) (D B : Set I) :
    possible (window C D) B = window (possible C B) D := by
  rw [window,window,merge,merge,Set.union_comm]

theorem require_inside (C : Set (Set I)) (D A : Set I) :
    rooms (window C D) A = rooms (window C D) (A ∩ D) := by
  have e : A \ Dᶜ = A ∩ D := by ext; simp
  exact (universal_project C A Dᶜ).trans (by rw [e]; rfl)

theorem window_rooms (C : Set (Set I)) (D A : Set I) :
    window (rooms (window C D) A) D = rooms (window C D) A := by
  ext S
  rw [window_iff]
  refine ⟨?_,fun h => ⟨S,h,fun _ _ => (entry _).refl _⟩⟩
  rintro ⟨T,t,m⟩ U u
  have k := t (patch_out A T U)
  apply window_iff.mpr
  apply (window_iff.mp k).transport
  refine match_iff.mpr fun i d => ?_
  by_cases a : i ∈ A
  · exact match_iff.mp (patch_in A T U) _ a
  exact (match_iff.mp (patch_out A T U) _ a).trans
    ((match_iff.mp m _ d).trans (match_iff.mp u _ a).symm)

theorem allow_inside (h : window H D = H) (B : Set I) :
    possible H B = possible H (B ∩ D) := by
  have e : Dᶜ ∪ B = Dᶜ ∪ (B ∩ D) := by
    ext i
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    tauto
  rw [← h,window,merge,merge,e]

theorem LocalOrders.window (p : LocalOrders C) (d : D.Finite) :
    Commuting (Cubes.window C D) := by
  intro A B n
  rw [forget_window,require_inside,← forget_window,require_inside C D A,
    allow_inside (window_rooms C D (A ∩ D))]
  have w : Cubes.window (Cubes.window C D) D = Cubes.window C D := by
    rw [Cubes.window,Cubes.window,merge,Set.union_self]
  rw [allow_inside w B]
  exact p.finite (Minor.self.some _) (d.inter_of_right _) (d.inter_of_right _)
    (Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp n a.1 b.1)

theorem LocalOrders.completion (p : LocalOrders C) : Commuting (Margins.completion C) :=
  completion_orders.mpr (finite_windows.mpr fun _ d => (witness_orders.mp (p.window d)).global)

theorem local_complete (c : completion C = C) :
    Commuting C ↔ LocalOrders C := by
  refine ⟨Commuting.localOrders,fun h => ?_⟩
  simpa only [c] using h.completion

#print axioms forget_window
#print axioms require_inside
#print axioms window_rooms
#print axioms allow_inside
#print axioms LocalOrders.window
#print axioms LocalOrders.completion
#print axioms local_complete

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
