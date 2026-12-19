import GaloisForLFunctions.HTGeometry.Distinctions.FiniteDifferences

/-!
# All finite changes visible to some question about a report

An experiment is any property of reports. The measurements are the
finite differences on which it can distinguish two reports. When
each occurring difference is possible everywhere, the invisible
differences form a subspace. All subspaces occur, including for
an infinite space of reports with many unrelated components.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

def seen (C P : Set (Set I)) :=
  {D : Set I | D.Finite ∧ ∃ S ∈ C, ∃ T ∈ C, toggle S T = D ∧ ¬(S ∈ P ↔ T ∈ P)}

def periods (C P : Set (Set I)) :=
  {D ∈ motions C | ∀ S ∈ C, toggle D S ∈ P ↔ S ∈ P}

def Homogeneous (C : Set (Set I)) := changes C = motions C

theorem seen_subset : seen C P ⊆ changes C := by
  rintro _ ⟨d,S,a,T,b,rfl,_⟩
  exact ⟨d,S,a,T,b,rfl⟩

theorem motion_linear (C : Set (Set I)) : Linear (motions C) := by
  refine ⟨⟨Set.finite_empty,fun S => by rw [zero_toggle]⟩,?_⟩
  rintro D E ⟨d,t⟩ ⟨e,u⟩
  exact ⟨toggle_finite d e,fun S => by rw [toggle_assoc,t,u]⟩

theorem period_linear (C P : Set (Set I)) : Linear (periods C P) := by
  refine ⟨⟨(motion_linear C).1,fun S _ => by rw [zero_toggle]⟩,?_⟩
  rintro D E ⟨d,t⟩ ⟨e,u⟩
  refine ⟨(motion_linear C).2 d e,fun S k => ?_⟩
  rw [toggle_assoc,t _ ((e.2 S).mpr k),u _ k]

theorem period_iff (d : D ∈ motions C) :
    D ∈ periods C P ↔ D ∉ seen C P := by
  constructor
  · rintro h ⟨_,S,a,T,b,rfl,n⟩
    have k := h.2 T b
    rw [return_diff] at k
    exact n k
  intro h
  exact ⟨d,fun S a => by_contra fun n => h
    ⟨d.1,_,(d.2 S).mpr a,S,a,return_diff D S,n⟩⟩

theorem homogeneous (h : Completes C) (a : C.Nonempty) : Homogeneous C :=
  (h.changes_eq a).trans h.motions_eq.symm

theorem Homogeneous.seen_eq (h : Homogeneous C) (P : Set (Set I)) :
    seen C P = motions C \ periods C P := by
  ext D
  constructor
  · intro k
    have d : D ∈ motions C := by rw [← show changes C = motions C from h]; exact seen_subset k
    exact ⟨d,fun t => (period_iff d).mp t k⟩
  exact fun k => by_contra fun n => k.2 ((period_iff k.1).mpr n)

def test (S : Set I) (K : Set (Set I)) := {T | toggle T S ∈ K}

theorem realize (a : S ∈ C) (k : Linear K) (l : K ⊆ motions C) :
    periods C (test S K) = K := by
  ext D
  constructor
  · intro h
    have u : S ∈ test S K := by
      change toggle S S ∈ K
      rw [toggle_same]
      exact k.1
    have t : toggle (toggle D S) S ∈ K := (h.2 S a).mpr u
    rwa [return_diff] at t
  intro v
  refine ⟨l v,fun T _ => ?_⟩
  change toggle (toggle D T) S ∈ K ↔ toggle T S ∈ K
  rw [toggle_assoc,k.shift v]

def Catalog (C : Set (Set I)) := Set.range (seen C)

theorem all_seen (h : Homogeneous C) (a : C.Nonempty) :
    M ∈ Catalog C ↔ ∃ K, Linear K ∧ K ⊆ motions C ∧ M = motions C \ K := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨_,period_linear C P,fun _ d => d.1,h.seen_eq P⟩
  rintro ⟨K,k,l,rfl⟩
  obtain ⟨S,t⟩ := a
  exact ⟨test S K,by rw [h.seen_eq,realize t k l]⟩

theorem classification (h : Completes C) (a : C.Nonempty) :
    M ∈ Catalog C ↔ ∃ K, Linear K ∧ K ⊆ evenFinite I ∧ M = evenFinite I \ K := by
  rw [all_seen (homogeneous h a) a,h.motions_eq]

theorem unique_kernel {V : Set (Set I)} (_k : K ⊆ V) (l : L ⊆ V) :
    V \ K ⊆ V \ L ↔ L ⊆ K := by
  exact ⟨fun h _ u => by_contra fun n => (h ⟨l u,n⟩).2 u,fun h _ u => ⟨u.1,mt (@h _) u.2⟩⟩

#print axioms motion_linear
#print axioms period_linear
#print axioms Homogeneous.seen_eq
#print axioms realize
#print axioms all_seen
#print axioms classification
#print axioms unique_kernel

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
