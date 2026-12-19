import GaloisForLFunctions.HTGeometry.Distinctions.SeparateMonotonicity

/-!
# A dense counterexample invisible to every two-place reduction

An infinite set of markers can be used only finitely often.
A present marker releases two infinite regions. Without markers
their occupancies must be finite together or infinite together.
This dependence survives every finite modification.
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

def guarded (A B M : Set I) : Set (Set I) :=
  {S | (S ∩ M).Finite ∧ ((S ∩ M).Nonempty ∨ ((S ∩ A).Finite ↔ (S ∩ B).Finite))}

theorem finite_stable (h : T ∈ block entry ({i} : Set I)ᶜ S) :
    (T ∩ A).Finite ↔ (S ∩ A).Finite := by
  have f {V W : Set I} (e : V ∈ block entry ({i} : Set I)ᶜ W)
      (k : (W ∩ A).Finite) : (V ∩ A).Finite := by
    apply (k.insert i).subset
    intro l t
    by_cases a : l = i
    · exact .inl a
    exact .inr ⟨(match_iff.mp e l a).mp t.1,t.2⟩
  exact ⟨f (fun _ a => (entry _).symm (h _ a)),f h⟩

theorem guarded_unate (A B M : Set I) : Unate (guarded A B M) := by
  intro i
  refine ⟨Set.univ,fun S s T t a => ⟨(finite_stable t).mpr s.1,?_⟩⟩
  rcases s.2 with ⟨k,y,m⟩|h
  · refine .inl ⟨k,?_,m⟩
    by_cases u : k = i
    · rw [u]; exact a.mpr (Set.mem_univ _)
    exact (match_iff.mp t _ u).mpr y
  exact .inr ((finite_stable t).trans (h.trans (finite_stable t).symm))

theorem guarded_cube (m : M.Infinite) (d : (D ∩ M).Finite) :
    D ∈ fixedOutside (guarded A B M) := by
  obtain ⟨k,y,n⟩ : ∃ k ∈ M, k ∉ D := by
    by_contra h
    exact m (d.subset fun k u => ⟨by_contra fun w => h ⟨k,u,w⟩,u⟩)
  refine ⟨{k},fun U e => ⟨(d.insert k).subset ?_,.inl ⟨k,(match_iff.mp e k n).mpr rfl,y⟩⟩⟩
  intro l t
  by_cases a : l ∈ D
  · exact .inr ⟨a,t.2⟩
  exact .inl ((match_iff.mp e _ a).mp t.1)

theorem guarded_independent (A B : Set I) (m : M.Infinite) :
    Independent (guarded A B M) := by
  intro D d
  obtain ⟨T,t,k⟩ := d Set.univ
  exact guarded_cube m (t.1.subset fun _ y => ⟨(match_iff.mp k _ y.1).mpr (Set.mem_univ _),y.2⟩)

theorem guarded_dense (A B : Set I) (m : M.Infinite) :
    completion (guarded A B M) = Set.univ :=
  Set.eq_univ_of_forall fun S _ d => fixed_shatters (guarded_cube m (d.inter_of_left _)) S

#print axioms finite_stable
#print axioms guarded_unate
#print axioms guarded_cube
#print axioms guarded_independent
#print axioms guarded_dense

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
