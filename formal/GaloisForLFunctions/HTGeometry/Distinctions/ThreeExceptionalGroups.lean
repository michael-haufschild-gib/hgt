import GaloisForLFunctions.HTGeometry.Distinctions.OneOrbitOrTwo
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# The cyclic groups of orders three, four and five

Express the obstruction to realization on one orbit by
group type and size. Inversion is invisible to the tests
in exactly the three exceptional cyclic groups.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

namespace Regular

variable {G : Type*} [Group G] {a b c d : G} {φ ψ : G → G} {A : Set G}

theorem Five.cyclic (k : Five a) : IsCyclic G := by
  refine ⟨a,fun b => Subgroup.mem_zpowers_iff.mp ?_⟩
  have m := Subgroup.mem_zpowers a
  have n := (Subgroup.zpowers a).inv_mem m
  rcases k b with t|t|t|t|t <;> rw [t]
  · exact (Subgroup.zpowers _).one_mem
  · exact m
  · exact n
  · exact (Subgroup.zpowers _).mul_mem m m
  exact (Subgroup.zpowers _).mul_mem n n

theorem Five.at_least_three (k : Five a) (n : a⁻¹ ≠ a) : 3 ≤ Nat.card G := by
  haveI := k.small.1
  have d : a ≠ 1 := fun t => n (by rw [t,inv_one])
  have m : a⁻¹ ∉ ({a,1} : Set G) := fun t =>
    Or.elim t n (fun e => d (inv_eq_one.mp e))
  have t := Set.ncard_le_ncard (Set.subset_univ ({a⁻¹,a,1} : Set G))
  rwa [Set.ncard_insert_of_notMem m,Set.ncard_pair d,Set.ncard_univ] at t

def Exceptional (G : Type*) [Group G] :=
  IsCyclic G ∧ Finite G ∧ 3 ≤ Nat.card G ∧ Nat.card G ≤ 5

theorem Exceptional.failure (k : Exceptional G) : ¬ Complete (translations G) := by
  haveI := k.1
  haveI := k.2.1
  obtain ⟨g,e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have c (a b : G) : Commute a b := (IsCyclic.commGroup (α := G)).mul_comm a b
  intro h
  have p := trivial_normalization.mpr (h (inversion c k.2.2.2))
  have t := congrFun p g
  rw [normalize,inv_one,inv_one,one_mul] at t
  have q : g ^ 2 = 1 := (pow_two g).trans (mul_eq_one_iff_inv_eq.mpr t)
  have l := orderOf_le_of_pow_eq_one (show 0 < (2 : ℕ) by decide) q
  exact (show ¬ (3 : ℕ) ≤ 2 by decide) (k.2.2.1.trans (e.ge.trans l))

theorem exceptions (G : Type*) [Group G] :
    Complete (translations G) ↔ ¬Exceptional G := by
  refine ⟨fun m k => k.failure m,fun t => (regular_criterion _).mpr ?_⟩
  rintro ⟨a,n,k⟩
  exact t ⟨k.cyclic,k.small.1,k.at_least_three n,k.small.2⟩

theorem exactly_one (n : ∃ a : G, a ≠ 1) :
    (∃ H : Set (Set (Room G)), ∃ σ, Separates H ∧ Single G H Sum.inl σ) ↔
      ¬ Exceptional G := (one_iff n).trans ((regular_criterion _).symm.trans (exceptions _))

theorem no_transitive {ρ : G → X → X} (p : Presents G H S ρ) (k : Exceptional G)
    (l : x ∈ S) : ∃ y ∈ S, ∀ g, ρ g x ≠ y := by
  by_contra t
  exact k.failure (transitive p l (fun y m => by_contra fun r =>
    t ⟨y,m,fun g e => r ⟨g,e⟩⟩)).model.complete

#print axioms Five.cyclic
#print axioms Five.at_least_three
#print axioms Exceptional.failure
#print axioms exceptions
#print axioms exactly_one
#print axioms no_transitive

end Regular

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
