import GaloisForLFunctions.HTGeometry.Distinctions.CopyingOrExchanging

/-!
# No disagreement properly contains another

If renaming by a transposition preserves possible profiles,
the disagreement sets form an antichain. Shared endpoints
already distinguish these sets. Only disjoint endpoint pairs
can give a genuine coincidence.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem flip (a : Q → Set X) (i j : Q) : split a i j = split a j i :=
  Set.ext fun _ => not_congr (iff_comm)

theorem exchange_order (h : Valid a s) (l : split a i j ⊆ split a p q) :
    split a (s i) (s j) ⊆ split a (s p) (s q) := by
  obtain ⟨f,k⟩ := valid.mp h
  intro x m b
  apply l (show f x ∈ split a i j by
    change ¬ (_ ↔ _)
    rwa [k.rows,k.rows])
  rw [k.rows,k.rows]
  exact b

theorem split_injective (d : Reduced a) (e : split a i j = split a i l) : j = l := by
  apply d.1
  apply Set.ext
  intro x
  have b := Set.ext_iff.mp e x
  change (¬ (x ∈ a i ↔ x ∈ a j)) ↔ ¬ (x ∈ a i ↔ x ∈ a l) at b
  by_cases t : x ∈ a i
  · simpa only [t,true_iff] using (not_iff_not.mp b)
  simpa only [t,false_iff,not_not] using b

theorem same_end (d : Reduced a) (h : Symmetric a) (u : i ≠ j) (v : i ≠ l)
    (k : split a i j ⊆ split a i l) : j = l := by
  have m := exchange_order (h j l) k
  rw [swap_apply_of_ne_of_ne u v,swap_apply_left,swap_apply_right] at m
  exact split_injective d (Set.Subset.antisymm k m)

def Separate (i j p q : Q) :=
  i ≠ j ∧ p ≠ q ∧ i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q

theorem opposite_order (h : Symmetric a) (b : Separate i j p q)
    (l : split a i j ⊆ split a p q) : split a p q ⊆ split a i j := by
  obtain ⟨d,e,_,k,n,_⟩ := b
  have m := exchange_order (h i p) l
  rw [swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne d.symm n,
    swap_apply_of_ne_of_ne k.symm e.symm] at m
  have w := exchange_order (h j q) m
  rw [swap_apply_of_ne_of_ne n.symm e,swap_apply_of_ne_of_ne d k,
    swap_apply_left,swap_apply_right] at w
  exact w

theorem endpoints (d : Reduced a) (h : Symmetric a) (u : i ≠ j) (v : p ≠ q)
    (l : split a i j ⊆ split a p q) :
    (i = p ∧ j = q) ∨ (i = q ∧ j = p) ∨
      (Separate i j p q ∧ split a i j = split a p q) := by
  rcases eq_or_ne i p with rfl|m
  · exact .inl ⟨rfl,same_end d h u v l⟩
  rcases eq_or_ne i q with rfl|n
  · rw [flip a p] at l
    exact .inr (.inl ⟨rfl,same_end d h u v.symm l⟩)
  rcases eq_or_ne j p with rfl|k
  · rw [flip a i] at l
    exact .inr (.inl ⟨same_end d h u.symm v l,rfl⟩)
  rcases eq_or_ne j q with rfl|t
  · rw [flip a i,flip a p] at l
    exact .inl ⟨same_end d h u.symm v.symm l,rfl⟩
  have b : Separate i j p q := ⟨u,v,m,n,k,t⟩
  exact .inr (.inr ⟨b,Set.Subset.antisymm l (opposite_order h b l)⟩)

#print axioms flip
#print axioms exchange_order
#print axioms split_injective
#print axioms same_end
#print axioms opposite_order
#print axioms endpoints

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
