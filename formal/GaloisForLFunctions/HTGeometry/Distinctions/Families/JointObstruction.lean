import GaloisForLFunctions.HTGeometry.Distinctions.Families.AtomicReports

/-!
# A simultaneous obstruction for all choices of unary tests

For every finite union table, either an abundant column exists or a
single principal restriction forces three kinds of loss at the same
pair. Each position of every surviving atom has such a partner. The
tests of different pairs may use different collections of legal rows.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I J : Type*} [Finite I] {C : Set (Set I)} {R S K : Set I} {x y : I}

theorem principal_costs (u : UnionClosed C) (e : ∅ ∈ C)
    (n : ∀ i, ¬ Abundant (below C R) i) (a : Abundant (negative (below C R) x) y) :
    2 * gain (below C R) x y + shortfall (below C R) y < meetLoss C x y ∧
    (∀ K ∈ below C R, x ∈ K → 2 ≤ unionLoss C x y K) ∧
    (meetLoss C x y ≤ 3 →
      (negative (below C R) x).ncard = 2 * (bothNo (below C R) x y).ncard ∧
      shortfall (below C R) y ≤ 2 ∧
      ∀ z, frequency (below C R) z ≤ frequency (below C R) y) := by
  have l := below_loss C R x y
  exact ⟨lt_of_lt_of_le (tie_cost (u.below R) (below_empty e R) (n x) (n y) a) l,
    fun K k v => (two_union_collisions (u.below R) n a k v).trans
      (unionLoss_mono (below_sub C R) x y K),
    fun h => low_loss_parity (u.below R) (below_empty e R) n a (l.trans h)⟩

/-- Every test collection in the ambient table is covered simultaneously. -/
theorem principal_dual_cost (u : UnionClosed C) (e : ∅ ∈ C)
    (n : ∀ i, ¬ Abundant (below C R) i) (a : Abundant (negative (below C R) x) y)
    (k : K ∈ atoms C) (b : K ⊆ R) (v : x ∈ K) :
    ∀ P ⊆ C, Set.InjOn (report P) (opposite C x y) →
      Set.InjOn (report P) (opposite C y x) → 2 ≤ dualLoss C P x y := by
  intro P p i j
  exact (atom_dual_cost (u.below R) (below_empty e R) n a ((atoms_below b).mpr k)
    v Set.inter_subset_right (restrict_report p R i) (restrict_report p R j)).trans
    (dualLoss_below p R x y)

/-- A single minimal row answers all quantifiers over positions and
over changes of the report coordinates. -/
theorem joint_obstruction (u : UnionClosed C) (e : ∅ ∈ C)
    (s : S ∈ C) (m : S.Nonempty) (n : ∀ i, ¬ Abundant C i) :
    ∃ K ∈ atoms C, ∀ x ∈ K, ∃ y, y ≠ x ∧ 2 ≤ meetLoss C x y ∧
      2 ≤ unionLoss C x y K ∧
      ∀ P ⊆ C, Set.InjOn (report P) (opposite C x y) →
        Set.InjOn (report P) (opposite C y x) → 2 ≤ dualLoss C P x y := by
  obtain ⟨R,r,p,w,h⟩ := least_restriction u e s m n
  obtain ⟨K,k,b⟩ := atom_subset r p
  refine ⟨K,k,fun x v => ?_⟩
  obtain ⟨y,_,q,a⟩ := h x (b v)
  obtain ⟨l,d,_⟩ := principal_costs u e w a
  have g := (shortfall_eq (w y)).1
  exact ⟨y,q,by omega,d K ⟨k.1,b⟩ v,principal_dual_cost u e w a k b v⟩

/-- No assumptions on incidence or separation. Empty generators,
abundance, or a common obstruction to all separating reports. -/
theorem joint_alternatives (G : J → Set I) :
    (∀ j, G j = ∅) ∨ (∃ i, Abundant (generated G) i) ∨
    ∃ K ∈ atoms (generated G), ∀ x ∈ K, ∃ y, y ≠ x ∧
      2 ≤ meetLoss (generated G) x y ∧ 2 ≤ unionLoss (generated G) x y K ∧
      ∀ P ⊆ generated G, Set.InjOn (report P) (opposite (generated G) x y) →
        Set.InjOn (report P) (opposite (generated G) y x) →
          2 ≤ dualLoss (generated G) P x y := by
  refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun n => ?_
  have a : ∃ j, (G j).Nonempty := by
    by_contra w
    exact h (fun j => Set.not_nonempty_iff_eq_empty.mp fun p => w ⟨j,p⟩)
  obtain ⟨j,p⟩ := a
  exact joint_obstruction (generated_closed G) (empty_generated G) (generator G j)
    p (fun i v => n ⟨i,v⟩)

/-- A finite test using only the supplied generators as report coordinates. -/
theorem generator_obstruction (G : J → Set I) :
    (∀ j, G j = ∅) ∨ (∃ i, Abundant (generated G) i) ∨
    ∃ K ∈ atoms (generated G), ∀ x ∈ K, ∃ y, y ≠ x ∧
      2 ≤ meetLoss (generated G) x y ∧ 2 ≤ unionLoss (generated G) x y K ∧
      2 ≤ dualLoss (generated G) (Set.range G) x y := by
  rcases joint_alternatives G with h|h|⟨K,k,t⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have l : Set.range G ⊆ generated G := by
    rintro _ ⟨j,rfl⟩
    exact generator G j
  have i (x y : I) : Set.InjOn (report (Set.range G)) (opposite (generated G) x y) :=
    fun _ s _ t => generator_reports G s.1.1 t.1.1
  refine Or.inr (Or.inr ⟨K,k,fun x v => ?_⟩)
  obtain ⟨y,a,b,c,d⟩ := t x v
  exact ⟨y,a,b,c,d _ l (i _ _) (i _ _)⟩

#print axioms principal_costs
#print axioms principal_dual_cost
#print axioms joint_obstruction
#print axioms joint_alternatives
#print axioms generator_obstruction

end GaloisForLFunctions.HTGeometry.Distinctions.Families
