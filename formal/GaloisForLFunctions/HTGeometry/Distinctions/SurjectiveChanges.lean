import GaloisForLFunctions.HTGeometry.Distinctions.AllOrbitQuestions

/-!
# Simultaneous prediction for all onto changes

A family of surjections is observable precisely when it consists
of commuting involutions and no product fixes only part of the state
space. Equivalently all orbits have the same stabilizer. No group
operation or independence of the changes is prescribed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

theorem observable_onto (r : Surjections F A) :
    Observable F A ↔ CommutingInvolutions F A ∧ NoPartial F A := by
  refine ⟨fun h => ⟨h.involutions r,h.no_partial r⟩,?_⟩
  rintro ⟨h,t⟩ x y e
  have m : localLoops F A ⊆ identities F A := by
    rintro D ⟨d,z,p⟩
    exact ⟨d,t D d z p⟩
  obtain ⟨D,u,k⟩ := (all_lost h).mp (show lost F A x y from e)
  have v : move F D = id := (hull_le h.all_linear m u).2
  exact k.symm.trans (congrFun v y)

theorem stabilizer_test (h : CommutingInvolutions F A) :
    Observable F A ↔ ∀ x y, stabilizer F A x = stabilizer F A y := by
  rw [observable_onto h.onto,and_iff_right h]
  constructor
  · intro t x y
    rw [no_partial_iff.mp t x,no_partial_iff.mp t y]
  intro t D d x e
  exact funext fun y => (show D ∈ stabilizer F A y from (t x y).le ⟨d,e⟩).2

theorem obstruction_iff (h : CommutingInvolutions F A) :
    ¬Observable F A ↔
      ∃ D ∈ parts A, ∃ x y, move F D x = x ∧ move F D y ≠ y := by
  rw [observable_onto h.onto,and_iff_right h]
  constructor
  · intro n
    by_contra t
    exact n (fun _ d x a => funext fun y => by_contra fun b => t ⟨_,d,x,y,a,b⟩)
  rintro ⟨D,d,x,y,a,b⟩ t
  exact b (congrFun (t D d x a) y)

theorem empty (F : I → X → X) : Observable F ∅ := by
  apply observable_iff.mpr
  intro x y t
  exact (t {y} (fun _ h => h.elim)).mpr rfl

theorem Obstruction.nonempty (k : Obstruction F A) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun e => k.1 (e.symm ▸ empty F)

theorem Obstruction.small_subsets (k : Obstruction F A) (h : 2 < A.ncard)
    (i j : I) (a : i ∈ A) (b : j ∈ A) : Observable F {i,j} := by
  have l : ({i,j} : Set I) ⊆ A := Set.pair_subset_iff.mpr ⟨a,b⟩
  refine k.2 _ ⟨l,fun t => ?_⟩
  have v := Set.ncard_le_ncard t (by exact (Set.finite_singleton j).insert i)
  by_cases e : i = j
  · subst j; simp at v; omega
  rw [Set.ncard_pair e] at v
  exact h.not_ge v

theorem Obstruction.higher (k : Obstruction F A) (r : Surjections F A) (h : 2 < A.ncard) :
    CommutingInvolutions F A := by
  have e (i j : I) (a : i ∈ A) (b : j ∈ A) :=
    (k.small_subsets h i j a b).involutions (r.down (Set.pair_subset_iff.mpr ⟨a,b⟩))
  exact ⟨fun i a => (e i i a a).1 i (Or.inl rfl),
    fun i a j b => (e i j a b).2 i (Or.inl rfl) j (Or.inr rfl)⟩

#print axioms observable_onto
#print axioms stabilizer_test
#print axioms obstruction_iff
#print axioms empty
#print axioms Obstruction.nonempty
#print axioms Obstruction.higher

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
