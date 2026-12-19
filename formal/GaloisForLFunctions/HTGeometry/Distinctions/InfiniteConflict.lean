import GaloisForLFunctions.HTGeometry.Distinctions.ForcedPrefixes

/-!
# All finite selections can work while the entire chain fails

Add the observation that forgets everything to the increasing
chain of prefix erasures. Its constant output would have to
contain every mark. The finite support condition forbids it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

namespace Marks

def chain := insert (⊤ : Setoid State) (Set.range tail)

theorem ordered {K L : Setoid State} (k : K ∈ chain) (l : L ∈ chain) :
    K ≤ L ∨ L ≤ K := by
  have m {i j : ℕ} (s : i ≤ j) : tail i ≤ tail j :=
    Setoid.le_def.mpr fun {_ _} h => ⟨h.1,fun _ r => h.2 _ (s.trans r)⟩
  rcases k with rfl|⟨i,rfl⟩
  · exact Or.inr le_top
  rcases l with rfl|⟨j,rfl⟩
  · exact Or.inl le_top
  exact (Nat.le_total i j).imp m m

theorem refines : Refines chain := by
  intro K k L l
  rcases ordered k l with p|p
  · rw [inf_eq_left.mpr p]; exact k
  rw [inf_eq_right.mpr p]; exact l

theorem individual : ∀ K ∈ chain, Splits readings K := by
  rintro K (rfl|⟨n,rfl⟩)
  · exact ⟨fun _ => none,⟨fun J _ _ _ _ => J.refl _,fun _ _ _ _ _ => rfl,fun _ => rfl⟩,
      Setoid.ext fun _ _ => iff_of_true rfl trivial⟩
  exact ⟨_,lift n⟩

theorem no_choice : ¬∃ F, Family readings chain F := by
  rintro ⟨F,p⟩
  let x := F ⊤ none
  have e : (Set.univ : Set ℕ) ⊆ x.marks := by
    intro i _
    have m : tail (i+1) ∈ chain := Or.inr ⟨i+1,rfl⟩
    have t : F (tail (i+1)) x = x := p.nested (Or.inl rfl) m le_top none
    exact t ▸ forced (p.1 _ m) x (Nat.lt_succ_self i)
  exact Set.infinite_univ (x.finite.subset e)

theorem boundary :
    (∀ U ⊆ chain, U.Finite → ∃ F, Family readings U F) ∧
      ¬∃ F, Family readings chain F :=
  ⟨fun _ => finite_tests refines individual,no_choice⟩

end Marks

#print axioms Marks.ordered
#print axioms Marks.refines
#print axioms Marks.individual
#print axioms Marks.no_choice
#print axioms Marks.boundary

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
