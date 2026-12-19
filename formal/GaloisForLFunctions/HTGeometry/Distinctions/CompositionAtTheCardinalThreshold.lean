import GaloisForLFunctions.HTGeometry.Distinctions.AllOutputsAtInfiniteRank

/-!
# Exactly when cardinal minimality forces a law

The criterion for a unique three-copy extension is precisely that for a unique outer record. Finitely many observable states force both. For infinitely many states every minimum output occurs and there are at least as many choices as subsets of the state space.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {N₃ : Triple X}
  {U₃ V₃ : Set (Option Bool × X)} {W : Set (Bool × X)}

theorem many_outside (m : ¬Few M) (b : LeastRank M B) (c : LeastRank M C) :
    ∃ F : Set (States M) → Set (Set (Bool × X)),
      Function.Injective F ∧ ∀ Z, Outside M B C (F Z) := by
  obtain ⟨F,h,t⟩ := independent_recodings m
  exact ⟨F,h,fun Z => (all_outputs m).mpr ⟨b,c,t Z⟩⟩

/-- Complete dichotomy for arbitrary samples and bits. -/
theorem output_criterion (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    (∃! D, Outside M B C D) ↔ Few M ∧ LeastRank M B ∧ LeastRank M C := by
  constructor
  · intro t
    obtain ⟨D,a⟩ := t.exists
    have b := a.least
    refine ⟨?_,b.1,b.2.1⟩
    by_contra m
    obtain ⟨F,l,w⟩ := many_outside m b.1 b.2.1
    have h := l (t.unique (w ∅) (w Set.univ))
    exact Set.notMem_empty _ (h.ge (Set.mem_univ (state M ∅)))
  exact fun h => (unique_outside h.1).mp h.2

theorem extension_criterion (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    (∃! N, Economical M B C N) ↔ Few M ∧ LeastRank M B ∧ LeastRank M C := by
  refine ⟨fun h => (output_criterion _ _ _).mp ?_,fun t => (finite_rank_extension t.1).mp t.2⟩
  obtain ⟨N,t,l⟩ := h
  refine ⟨_,⟨N,t,rfl⟩,?_⟩
  rintro _ ⟨L,u,rfl⟩
  rw [l _ u]

/-- A single operational experiment on two identity observations tests
whether there are finitely many distinguishable states. -/
theorem identity_test (M : Set (Set X)) :
    (∃! D, Outside M (eraseIndex M) (eraseIndex M) D) ↔ Few M := by
  have u : LeastRank M (eraseIndex M) := (copy_projection M Bool).least false
  rw [output_criterion]
  exact ⟨And.left,fun t => ⟨t,u,u⟩⟩

/-- The alternatives outside the finite case. The existence of even a
single admissible continuation forces both input records to be minimum. -/
theorem all_or_one (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    (∃ D, Outside M B C D) ↔
      ((Few M ∧ ∃! D, Outside M B C D) ∨
       (¬Few M ∧ (∀ D, Outside M B C D ↔ LeastRank M D) ∧
        ∃ F : Set (States M) → Set (Set (Bool × X)),
          Function.Injective F ∧ ∀ Z, Outside M B C (F Z))) := by
  constructor
  · rintro ⟨D,a⟩
    have b := a.least
    by_cases m : Few M
    · exact .inl ⟨m,(unique_outside m).mp ⟨b.1,b.2.1⟩⟩
    exact .inr ⟨m,fun _ => ⟨fun t => t.least.2.2,
      fun t => (all_outputs m).mpr ⟨b.1,b.2.1,t⟩⟩,many_outside m b.1 b.2.1⟩
  rintro (⟨_,h⟩|⟨_,_,F,_,p⟩)
  · exact h.exists
  exact ⟨_,p ∅⟩

#print axioms many_outside
#print axioms output_criterion
#print axioms extension_criterion
#print axioms identity_test
#print axioms all_or_one

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
