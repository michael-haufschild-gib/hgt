import GaloisForLFunctions.HTGeometry.Distinctions.CanonicalFactors

/-!
# All admissible groups from the canonical factors

Each admissible group is inside one factor or is the full
inverse image of a group in the outer law. In the latter case
a proper union of several factors is possible only in the flat
case, where the factors must be consecutive.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I J : Type u} {T : Good I} {V : Good J} {π : J → I} {U : Local π}
  {A B : Set I} {X Y : Set J} {i j : I} {x y : J}

theorem inside_group (T : Good I) (U : Local π) (i : I)
    (l : ∀ x ∈ X, π x = i) : Block (substitute T U) X ↔
      Block (U i) {a | a.val ∈ X} := by
  constructor
  · intro t a m b n c w
    exact (view_within T U a c).symm.trans
      ((t _ m _ n _ w).trans (view_within T U b c))
  intro t x m y n z r
  by_cases k : π z = i
  · let a : fibre π i := ⟨x,l x m⟩
    let b : fibre π i := ⟨y,l y n⟩
    let c : fibre π i := ⟨z,k⟩
    exact (view_within T U a c).trans ((t a m b n c r).trans (view_within T U b c).symm)
  exact substituted T U i x (l _ m) y (l _ n) z k

theorem saturated (t : Block V X) (r : ∀ i, Strong V {a | π a = i})
    (n : ¬ (π '' X).Subsingleton) : X = π ⁻¹' (π '' X) := by
  refine Set.Subset.antisymm (fun a p => ⟨a,p,rfl⟩) ?_
  rintro x ⟨y,u,e⟩
  have l := ((r (π x)).fits t).chain ⟨y,e,u⟩
  rcases l with a|b
  · exact a rfl
  apply False.elim
  apply n
  rintro _ ⟨i,v,rfl⟩ _ ⟨j,w,rfl⟩
  exact (show π i = π x from b v).trans (show π j = π x from b w).symm

variable [Nontrivial I]

theorem owner_strong (T : Good I) (V : Factors T) : Strong T {i | owner T i = V} := by
  rw [factor_set]; exact V.property.1

theorem across_factors (t : ¬ (owner T '' A).Subsingleton) :
    Block T A ↔ A = owner T ⁻¹' (owner T '' A) ∧ Block (rootLaw T) (owner T '' A) := by
  constructor
  · intro h
    refine ⟨saturated h (owner_strong T) t,?_⟩
    apply group_image (U := innerLaws T) (owner_onto T)
    rw [rebuild]; exact h
  rintro ⟨e,u⟩
  have h := group_preimage u (innerLaws T)
  rw [rebuild,← e] at h
  exact h

theorem proper_union (t : ¬ (owner T '' A).Subsingleton) (a : A ⊂ Set.univ) :
    Block T A ↔ A = owner T ⁻¹' (owner T '' A) ∧
      Flat (rootLaw T) ∧ Interval (rootLaw T) (owner T '' A) := by
  rw [across_factors t]
  constructor
  · rintro ⟨e,k⟩
    have l : owner T '' A ⊂ Set.univ :=
      ⟨Set.subset_univ _,fun n => a.2 fun i _ => e.ge (n (Set.mem_univ (owner T i)))⟩
    have f := (root_reduced T).dichotomy.resolve_left fun p => t (p _ k l)
    exact ⟨e,f,f.blocks.mp k⟩
  rintro ⟨e,f,v⟩
  exact ⟨e,f.blocks.mpr v⟩

theorem one_factor (V : Factors T) (l : A ⊆ V.val) :
    Block T A ↔ Block (innerLaws T V) {a | a.val ∈ A} := by
  have k := inside_group (rootLaw T) (innerLaws T) V
    (X := A) (fun _ a => owner_iff.mpr (l a))
  rwa [rebuild] at k

#print axioms inside_group
#print axioms saturated
#print axioms owner_strong
#print axioms across_factors
#print axioms proper_union
#print axioms one_factor

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
