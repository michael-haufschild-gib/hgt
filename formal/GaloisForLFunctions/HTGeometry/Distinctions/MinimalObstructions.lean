import GaloisForLFunctions.HTGeometry.Distinctions.AtomicReports

/-!
# Two independent conditions on arbitrary records

There are just two ways joint realization can fail as a universal
rule. A least consistent report can require multiple records at one
view. Or single records can fit together locally with no admissible
global extension.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] {E : Set (Set I × Set I)}

def collect (H : Set (Set I)) (E : Set (Set I × Set I)) :=
  {i | ∃ A ∈ H, ∃ T, (A,T) ∈ E ∧ i ∈ A ∧ i ∈ T}

theorem SingleRows.matches (e : SingleRows H E) (h : E ∈ possible C H ℤ)
    (p : (A,S) ∈ E) : S ∈ block entry A (collect H E) := by
  have a := (possible_range h p).1
  refine match_iff.mpr fun i m => ⟨fun t => ⟨A,a,S,p,m,t⟩,?_⟩
  rintro ⟨B,b,T,q,n,u⟩
  obtain ⟨U,v,k⟩ := possible_match h p b
  have d : U = T := (e B b).unique v q
  exact (match_iff.mp k _ ⟨m,n⟩).mp (d.symm ▸ u)

theorem SingleRows.extend (e : SingleRows H E) (h : E ∈ possible C H ℤ)
    (g : ExtendsRecords C H) : CommonPoint C H E := by
  have u (A) (a : A ∈ H) : ∃ T ∈ C, T ∈ block entry A (collect H E) := by
    obtain ⟨T,t,_⟩ := e _ a
    exact ⟨T,(possible_range h t).2,e.matches h t⟩
  obtain ⟨S,s,v⟩ := g _ u
  refine ⟨S,s,fun A a => ?_⟩
  obtain ⟨T,t,_⟩ := e _ a
  exact ⟨T,t,fun i k => (entry i).trans ((entry i).symm (v _ a i k)) (e.matches h t i k)⟩

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [Nontrivial R]

theorem glue_atoms : PositiveGlue C H R ↔ ∀ E, Atomic C H E → CommonPoint C H E := by
  rw [same_groups,meets_iff]
  constructor
  · intro g E h
    obtain ⟨z,k,p,rfl⟩ := h.1
    exact g z k p h.2.1
  intro g z k p u
  obtain ⟨F,h,l⟩ := atomic_below (show footprint H z ∈ possible C H ℤ from ⟨z,k,p,rfl⟩) u
  exact (g F h).mono l

theorem split_test (h : H.Nonempty) :
    PositiveGlue C H R ↔ ExtendsRecords C H ∧ ∀ E, Atomic C H E → SingleRows H E :=
  ⟨fun g => ⟨g.extends_records h,fun E e => e.single (glue_atoms.mp g E e)⟩,fun k =>
    glue_atoms.mpr fun _ e => (k.2 _ e).extend e.1 k.1⟩

#print axioms SingleRows.matches
#print axioms SingleRows.extend
#print axioms glue_atoms
#print axioms split_test

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
