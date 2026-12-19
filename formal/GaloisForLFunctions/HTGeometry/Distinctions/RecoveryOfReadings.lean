import GaloisForLFunctions.HTGeometry.Distinctions.ObservationLanguages
import GaloisForLFunctions.HTGeometry.Distinctions.AtomicFamilyRecovery

/-!
# How a family of readings recovers all events

Each input must be uniquely identified by at least one
reading. The identity of the reading may depend on the input.
This asks for more than distinguishing every two inputs by
some reading.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

theorem singleton_kept : u.Keeps {x} ↔ ∀ y, same u x y → y = x := by
  constructor
  · exact fun k y t => Set.mem_singleton_iff.mp ((t _ k).mp (Set.mem_singleton _))
  intro h
  apply fixed.mpr
  intro y a
  exact h y ((same u).symm (same_point.mpr a))

theorem kept_outside : u.Keeps {x} ↔ x ∉ u.support := by
  constructor
  · intro k h
    exact Set.disjoint_left.mp (exact_region.mp (atom_exact (Set.isAtom_singleton _) k))
      (Set.mem_singleton _) h
  intro t
  refine ((exact_region (u := u) (r := {x})).mpr ?_) _ le_rfl
  exact Set.disjoint_left.mpr (by rintro y (rfl : y = x); exact t)

theorem nonsingleton : x ∈ u.support ↔ ∃ y, same u x y ∧ y ≠ x := by
  rw [← not_iff_not,← kept_outside,singleton_kept]
  exact ⟨fun h ⟨y,a,n⟩ => n (h _ a),fun h y k => by_contra fun n => h ⟨y,k,n⟩⟩

theorem fiber_support : x ∈ (read f).support ↔ ∃ y, f x = f y ∧ y ≠ x := by
  simp only [nonsingleton,equality]

theorem recovery_by_inputs {S : Set (Loss (Set X))} :
    Recovers S ↔ ∀ x : X, ∃ u ∈ S, u.Keeps {x} := by
  rw [Profiles.Cuts.atoms_suffice]
  refine ⟨fun k x => k _ (Set.isAtom_singleton x),fun h A k => ?_⟩
  obtain ⟨x,rfl⟩ := Set.isAtom_iff.mp k
  exact h x

theorem readings (F : I → X → Y) :
    Recovers (Set.range fun i => read (F i)) ↔
      ∀ x, ∃ i, ∀ y, F i x = F i y → y = x := by
  rw [recovery_by_inputs]
  constructor
  · intro h x
    obtain ⟨_,⟨i,rfl⟩,t⟩ := h x
    exact ⟨i,fun y k => singleton_kept.mp t y (equality.mpr k)⟩
  intro h x
  obtain ⟨i,l⟩ := h x
  exact ⟨_,⟨i,rfl⟩,singleton_kept.mpr fun y t => l y (equality.mp t)⟩

theorem complementary :
    u.Apart v ↔ ∀ x : X, u.Keeps {x} ∨ v.Keeps {x} := by
  rw [← recovery,recovery_by_inputs]
  exact ⟨fun h x => by
    obtain ⟨_,(rfl|rfl),k⟩ := h x
    · exact .inl k
    exact .inr k,fun h x =>
      (h x).elim (fun t => ⟨u,.inl rfl,t⟩) (fun t => ⟨v,.inr rfl,t⟩)⟩

theorem two_readings :
    Recovers {read f,read g} ↔
    ∀ x, (∀ y, f x = f y → y = x) ∨ (∀ y, g x = g y → y = x) := by
  simp only [recovery,complementary,singleton_kept,equality]

#print axioms singleton_kept
#print axioms kept_outside
#print axioms nonsingleton
#print axioms fiber_support
#print axioms recovery_by_inputs
#print axioms readings
#print axioms complementary
#print axioms two_readings

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
