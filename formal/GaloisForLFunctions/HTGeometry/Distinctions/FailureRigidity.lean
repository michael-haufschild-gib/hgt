import GaloisForLFunctions.HTGeometry.Distinctions.SmallestFailure

/-!
# Rigidity at the minimum size

All equality cases of the state bound are the same up to
relabelling. Each has exactly one orbit with a trivial stabilizer
and exactly one with the full selection acting trivially.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

theorem region_type (h : CommutingInvolutions F A) (x : X) :
    types F A (region F A x) = stabilizer F A x :=
  (stable_along h (h.same_region.mpr (region_origin _))).symm

namespace Obstruction

theorem moved_type (k : Obstruction F A) (h : CommutingInvolutions F A) (q : move F A y ≠ y) :
    types F A (region F A y) = twoTypes A false := by
  rw [region_type h]
  ext D
  constructor
  · rintro ⟨d,e⟩
    exact Or.inl ((k.exact_loop h d e).resolve_right fun t => q (by rw [← t]; exact e))
  intro t
  have e : D = ∅ := (show D ∈ line ∅ from t).elim id id
  rw [e]
  exact (h.stabilizer_linear _).1

theorem fixed_type (k : Obstruction F A) (h : CommutingInvolutions F A) (p : move F A x = x) :
    types F A (region F A x) = twoTypes A true := by
  rw [region_type h]
  ext D
  constructor
  · exact fun t => k.exact_loop h t.1 t.2
  rintro (rfl|rfl)
  · exact (h.stabilizer_linear _).1
  exact ⟨whole k.finite,p⟩

theorem sharp_coordinates [Finite X] (k : Obstruction F A) (h : CommutingInvolutions F A)
    (e : Nat.card X = 2 ^ A.ncard + 2 ^ (A.ncard - 1)) :
    ∃ t : Bool ≃ orbits F A, ∀ b, types F A (t b) = twoTypes A b := by
  obtain ⟨x,y,p,q⟩ := k.partial_product h
  have n : region F A y ≠ region F A x :=
    fun r => Set.disjoint_left.mp (k.disjoint_shapes h p q) (self _ _ y) (h.same_region.mpr r)
  let t := fun b : Bool => if b then region F A x else region F A y
  have m : Function.Bijective t := by
    constructor
    · intro i j u
      cases i <;> cases j
      · rfl
      · exact (n u).elim
      · exact (n (Eq.symm u)).elim
      rfl
    intro v
    have a := (sharp_bound k h p q).mp e
    rcases a.ge (Set.mem_univ (origin v)) with s|s
    · exact ⟨false,(h.same_region.mp s).symm.trans (region_origin _)⟩
    exact ⟨true,(h.same_region.mp s).symm.trans (region_origin _)⟩
  refine ⟨Equiv.ofBijective t m,?_⟩
  rintro (_|_)
  · exact k.moved_type h q
  exact k.fixed_type h p

theorem rigidity [Finite X] (k : Obstruction F A) (h : CommutingInvolutions F A) :
    Nat.card X = 2 ^ A.ncard + 2 ^ (A.ncard - 1) ↔
    ∃ e : X ≃ Bundle A (twoTypes A), Respects F (exampleSystem A) A e := by
  constructor
  · intro m
    obtain ⟨t,v⟩ := k.sharp_coordinates h m
    apply (classification h (example_laws A)).mpr
    refine ⟨t.symm.trans (bundleOrbits A _),fun u => ?_⟩
    have l : twoTypes A (t.symm u) ⊆ parts A := by
      rw [← v,t.apply_symm_apply]
      exact fun _ p => p.1
    have w := v (t.symm u)
    rw [t.apply_symm_apply] at w
    exact w.trans (model_types (types_linear A _) l).symm
  rintro ⟨e,_⟩
  exact (Nat.card_congr e).trans (sharp_size k.finite k.nonempty)

end Obstruction

#print axioms region_type
#print axioms Obstruction.moved_type
#print axioms Obstruction.fixed_type
#print axioms Obstruction.sharp_coordinates
#print axioms Obstruction.rigidity

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
