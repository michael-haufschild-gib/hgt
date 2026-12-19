import GaloisForLFunctions.HTGeometry.Distinctions.EveryUnionOfFibres

/-!
# Counting attainable sizes of unions of fibres

Grow a family in which the attainable counts have no gap.
At the first obstruction every remaining fibre has size at
least two more than the number of points already covered.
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

def Covers (s : Q → Q) (U : Set Q) :=
  ∀ n ≤ (s ⁻¹' U).ncard, ∃ V ⊆ U, (s ⁻¹' V).ncard = n

theorem Covers.empty (s : Q → Q) : Covers s ∅ := by
  intro n l
  simp only [Set.preimage_empty,Set.ncard_empty] at l
  exact ⟨∅,Set.Subset.rfl,by rw [Set.preimage_empty,Set.ncard_empty,Nat.eq_zero_of_le_zero l]⟩

variable [Finite Q]

theorem count_more (s : Q → Q) (m : i ∉ U) :
    (s ⁻¹' insert i U).ncard = (s ⁻¹' U).ncard + (s ⁻¹' {i}).ncard := by
  rw [← Set.union_singleton,Set.preimage_union]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun x p t => m ((show s x = i from t) ▸
    (show s x ∈ U from p)))

theorem Covers.more (c : Covers s U) (m : i ∉ U)
    (k : (s ⁻¹' {i}).ncard ≤ (s ⁻¹' U).ncard + 1) : Covers s (insert i U) := by
  intro n l
  rw [count_more s m] at l
  by_cases b : n ≤ (s ⁻¹' U).ncard
  · obtain ⟨V,e,v⟩ := c n b
    exact ⟨_,fun _ t => .inr (e t),v⟩
  obtain ⟨V,e,v⟩ := c (n - (s ⁻¹' {i}).ncard) (by omega)
  refine ⟨insert i V,?_,?_⟩
  · rintro z (rfl|p)
    · exact .inl rfl
    exact .inr (e p)
  rw [count_more s (fun t => m (e t)),v]
  omega

theorem maximal_cover (s : Q → Q) :
    ∃ U ⊆ Set.range s, Covers s U ∧ ∀ i ∈ Set.range s \ U,
      (s ⁻¹' U).ncard + 2 ≤ (s ⁻¹' {i}).ncard := by
  let M := {U : Set Q | U ⊆ Set.range s ∧ Covers s U}
  have t : M.Nonempty := ⟨∅,Set.empty_subset _,Covers.empty s⟩
  have f : M.Finite := Set.finite_univ.subset (Set.subset_univ _)
  obtain ⟨U,⟨l,c⟩,k⟩ := f.exists_maximal t
  refine ⟨U,l,c,fun i m => ?_⟩
  by_contra! n
  have p : insert i U ⊆ Set.range s := by
    rintro z (rfl|b)
    · exact m.1
    exact l b
  have v := k (y := insert i U) ⟨p,c.more m.2 (by omega)⟩ (fun _ a => .inr a)
  exact m.2 (v (.inl rfl))

theorem count_large (s : Q → Q) (n : ℕ) (k : ∀ i ∈ U, n ≤ (s ⁻¹' {i}).ncard) :
    n * U.ncard ≤ (s ⁻¹' U).ncard := by
  have p : U.Finite := Set.finite_univ.subset (Set.subset_univ _)
  induction U,p using Set.Finite.induction_on with
  | empty => rw [Set.ncard_empty,Nat.mul_zero]; exact Nat.zero_le _
  | @insert i V m _ ih =>
    rw [count_more s m,Set.ncard_insert_of_notMem m,Nat.mul_succ]
    exact Nat.add_le_add (ih (fun _ b => k _ (.inr b))) (k _ (.inl rfl))

#print axioms Covers.empty
#print axioms count_more
#print axioms Covers.more
#print axioms maximal_cover
#print axioms count_large

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
