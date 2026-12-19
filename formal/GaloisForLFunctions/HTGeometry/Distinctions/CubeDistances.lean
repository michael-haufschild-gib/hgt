import GaloisForLFunctions.HTGeometry.Distinctions.CubeGeometry

/-!
# Distance and the effect of erasing arbitrary parts

Each step changes exactly one answer. Geodesic distance equals
the number of differing answers on every space of parallel cubes
exactly when arbitrary signed populations permit local erasure.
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

inductive Walk (C : Set (Set I)) : Set I → Set I → ℕ → Prop
  | here {S : Set I} : S ∈ C → Walk C S S 0
  | step {S T : Set I} {n : ℕ} {i : I} : S ∈ C → Walk C (toggle {i} S) T n → Walk C S T (n+1)

def Isometric (C : Set (Set I)) :=
  ∀ S ∈ C, ∀ T ∈ C, Walk C S T (toggle T S).ncard

theorem exact_step [Finite I] (d : i ∈ toggle T S) :
    (toggle T S).ncard = (toggle T (toggle {i} S)).ncard + 1 := by
  rw [closer d]
  have h : i ∉ toggle T S \ {i} := fun t => t.2 rfl
  rw [← Set.ncard_insert_of_notMem h]
  congr 1
  ext j
  by_cases e : j = i <;> simp [e,d]

theorem away [Finite I] (d : i ∉ toggle T S) :
    (toggle T (toggle {i} S)).ncard = (toggle T S).ncard + 1 := by
  have h : i ∈ toggle T (toggle {i} S) := by
    rw [mem_toggle] at d
    simp only [mem_toggle,Set.mem_singleton_iff]
    tauto
  rw [exact_step h,toggle_twice]

theorem Walk.bound [Finite I] {n : ℕ} (p : Walk C S T n) : (toggle T S).ncard ≤ n := by
  induction p with
  | here => rw [toggle_same,Set.ncard_empty]
  | @step S T n i _ _ h =>
    by_cases d : i ∈ toggle T S
    · rw [exact_step d]; exact Nat.succ_le_succ h
    rw [away d] at h
    omega

theorem Walk.start {n : ℕ} (p : Walk C S T n) : S ∈ C := by
  cases p with
  | here h => exact h
  | step h _ => exact h

theorem Walk.first [Finite I] {n : ℕ} (p : Walk C S T n) (e : n = (toggle T S).ncard)
    (d : S ≠ T) : ∃ i ∈ toggle T S, toggle {i} S ∈ C := by
  cases p with
  | here => exact (d rfl).elim
  | @step _ _ k i _ w =>
    refine ⟨i,?_,w.start⟩
    by_contra h
    have g := w.bound
    rw [away h] at g
    omega

theorem Greedy.walk [Finite I] (p : Greedy C) : Isometric C := by
  intro S s T t
  suffices a : ∀ n : ℕ, ∀ U ∈ C, (toggle T U).ncard < n →
      Walk C U T (toggle T U).ncard from a _ S s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro U u h
    by_cases e : U = T
    · subst U; rw [toggle_same,Set.ncard_empty]; exact .here t
    obtain ⟨i,d,r⟩ := p U u T t e
    rw [exact_step d] at h ⊢
    exact .step u (ih _ r (Nat.lt_of_succ_lt_succ h))

theorem distance [Finite I] : Greedy C ↔ Isometric C :=
  ⟨Greedy.walk,fun p _ s _ t d => (p _ s _ t).first rfl d⟩

theorem parallel_distances [Finite I] :
    Independent C ↔ ∀ A, Isometric (rooms C A) := by
  simp only [geometry,AllParallel,distance]

theorem erasure_geometry [Fintype I] [AddCommGroup R] [Nontrivial R] :
    (∃ F : Set I → (Set I → R) → Set I → R, Erasures.Stable C F) ↔
      ∀ A, Isometric (rooms C A) :=
  Erasures.stable_exists.trans parallel_distances

#print axioms exact_step
#print axioms away
#print axioms Walk.bound
#print axioms Walk.first
#print axioms Greedy.walk
#print axioms distance
#print axioms parallel_distances
#print axioms erasure_geometry

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
