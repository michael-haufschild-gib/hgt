import GaloisForLFunctions.HTGeometry.Distinctions.DisjointRefinements
import Mathlib.Order.Zorn

/-!
# Disjoint refinement with identical upper bounds

Take a maximal family of disjoint submovements. It fixes
exactly the same statements as the original family and has
the same upper bounds, including nonbinary upper bounds.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Unions

variable {f : B → B}

theorem maximal_refinement (S : Set (Loss B)) : ∃ T, Maximal (fun T => Refines T S) T := by
  apply zorn_subset {T | Refines T S}
  intro c l k
  refine ⟨⋃₀ c,⟨(Set.pairwise_sUnion k.directedOn).mpr (fun t m => (l m).1),?_⟩,
    fun _ m => Set.subset_sUnion_of_mem m⟩
  rintro v ⟨t,m,p⟩
  exact (l m).2 _ p

theorem same_fixed (a : Coherent S) (r : Maximal (fun T => Refines T S) T) (x : B) :
    (∀ u ∈ S, u.Keeps x) ↔ ∀ v ∈ T, v.Keeps x := by
  constructor
  · intro m v t
    obtain ⟨u,k,l⟩ := r.1.2 _ t
    exact weaker.mp l _ (m _ k)
  intro n u m
  have b := r.le_of_ge (r.1.insert a m n) (Set.subset_insert _ _)
  have k : piece u x ∈ T := b (Set.mem_insert _ _)
  exact (piece_reports u x).symm.trans (n _ k).eq

theorem same_bounds (a : Coherent S) (r : Maximal (fun T => Refines T S) T) :
    upperBounds T = upperBounds S := by
  refine Set.Subset.antisymm ?_ r.1.below
  intro w m u k
  exact weaker.mpr fun x b => (same_fixed a r x).mpr
    (fun _ g => weaker.mp (m g) _ b) u k

theorem disjoint_reduction (a : Coherent S) : ∃ T : Set (Loss B),
    T.Pairwise Apart ∧ (∀ v ∈ T, v.Binary) ∧ upperBounds T = upperBounds S ∧
      ∀ x, (∀ u ∈ S, u.Keeps x) ↔ ∀ v ∈ T, v.Keeps x := by
  obtain ⟨T,m⟩ := maximal_refinement S
  refine ⟨T,m.1.1,?_,same_bounds a m,same_fixed a m⟩
  intro v t
  obtain ⟨u,k,g⟩ := m.1.2 v t
  exact (a.binary k).down g

theorem apart_cross (a : u.Apart v) : Cross u v := by
  intro x y _
  rw [range,range v,inf_sup_left,inf_sup_right,inf_sup_right,(a x y).eq_bot,sup_bot_eq]
  exact sup_le (sup_le (le_sup_of_le_right inf_le_right) (le_sup_of_le_right inf_le_right))
    (le_sup_of_le_left inf_le_left)

theorem disjoint_coherence (p : T.Pairwise Apart) (a : ∀ v ∈ T, v.Binary) : Coherent T := by
  intro u m v n
  rcases eq_or_ne u v with rfl|d
  · exact monotone_two.mp (Loss.binary.mpr (a _ m))
  exact apart_cross (p m n d)

theorem universal (B : Type*) [BooleanAlgebra B] :
    Joins B ↔ ∀ T : Set (Loss B), T.Pairwise Apart → (∀ v ∈ T, v.Binary) →
      ∃ w, MinimalUpper T w := by
  refine ⟨fun h T k l => h T (disjoint_coherence k l),fun m S a => ?_⟩
  obtain ⟨T,k,l,e,_⟩ := disjoint_reduction a
  obtain ⟨w,s⟩ := m T k l
  exact ⟨w,s.1,e ▸ s.2.1,fun v p q => s.2.2 v p (e.symm ▸ q)⟩

#print axioms maximal_refinement
#print axioms same_fixed
#print axioms same_bounds
#print axioms disjoint_reduction
#print axioms disjoint_coherence
#print axioms universal

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
