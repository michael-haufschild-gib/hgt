import GaloisForLFunctions.HTGeometry.Distinctions.TwoInfiniteCutoffs

/-!
# Closedness and uniqueness of the cutoffs

A rejected pattern has a finite witness. Preserve just
enough affirmative and negative answers to exceed the two
cutoffs. The smallest rejected counts recover the cutoffs.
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

variable {b c n : ℕ}

theorem extract (h : ↑b ≤ U.encard) : ∃ V ⊆ U, V.Finite ∧ V.ncard = b := by
  rcases U.finite_or_infinite with k|k
  · rw [← k.cast_ncard_eq,ENat.coe_le_coe] at h
    obtain ⟨V,t,u⟩ := Set.exists_subset_card_eq h
    exact ⟨V,t,k.subset t,u⟩
  exact k.exists_subset_ncard_eq b

theorem Cutoffs.closed (h : Cutoffs a b c) : ClosedPatterns a := by
  intro U k
  rw [h]
  by_contra! d
  obtain ⟨V,v,p,t⟩ := extract d.1
  obtain ⟨W,w,q,r⟩ := extract d.2
  obtain ⟨R,m,l⟩ := k _ (p.union q)
  have y : V ⊆ R := fun _ e => (l _ (.inl e)).mpr (v e)
  have z : W ⊆ Rᶜ := fun i e m => w e ((l _ (.inr e)).mp m)
  rcases (h R).mp m with e|e
  · exact (lt_irrefl _ (show (↑b : ℕ∞) < ↑b by
      calc
        _ = V.encard := t ▸ p.cast_ncard_eq
        _ ≤ _ := Set.encard_le_encard y
        _ < _ := e))
  exact (lt_irrefl _ (show (↑c : ℕ∞) < ↑c by
    calc
      _ = W.encard := r ▸ q.cast_ncard_eq
      _ ≤ _ := Set.encard_le_encard z
      _ < _ := e))

theorem Cutoffs.symmetric (k : Cutoffs a b c) : Symmetric a := by
  intro i j U m
  have r (V : Set Q) : ((swap i j) ⁻¹' V).encard = V.encard := by
    have t : Set.InjOn (swap i j) V := fun _ _ _ _ e => (swap _ _).injective e
    have g := t.encard_image
    rw [image_eq_preimage_symm] at g
    exact g
  rw [k,r,← Set.preimage_compl,r]
  exact (k _).mp m

variable [Infinite Q]

theorem Cutoffs.finite (k : Cutoffs a b c) (u : U.Finite) :
    Pattern a U ↔ U.ncard < b := by
  rw [k,← u.cast_ncard_eq,ENat.coe_lt_coe]
  exact or_iff_left (fun t => u.infinite_compl (Set.finite_of_encard_le_coe t.le))

theorem Cutoffs.cofinite (k : Cutoffs a b c) (u : U.Finite) :
    Pattern a Uᶜ ↔ U.ncard < c := by
  rw [k,compl_compl,← u.cast_ncard_eq,ENat.coe_lt_coe]
  exact or_iff_right (fun t => u.infinite_compl (Set.finite_of_encard_le_coe t.le))

theorem Cutoffs.missing (k : Cutoffs a b c) : ¬ Function.Surjective (row a) := by
  obtain ⟨V,_,u,t⟩ := (Set.infinite_univ (α := Q)).exists_subset_ncard_eq b
  exact fun m => (Nat.lt_irrefl _ (t ▸ ((k.finite u).mp (m _))))

theorem Cutoffs.unique {m n : ℕ} (k : Cutoffs a b c) (l : Cutoffs a m n) : b = m ∧ c = n := by
  have e (p : ℕ) : (p < b ↔ p < m) ∧ (p < c ↔ p < n) := by
    obtain ⟨V,_,u,rfl⟩ := (Set.infinite_univ (α := Q)).exists_subset_ncard_eq p
    exact ⟨(k.finite u).symm.trans (l.finite u),(k.cofinite u).symm.trans (l.cofinite u)⟩
  have := e m
  have := e b
  have := e n
  have := e c
  omega

#print axioms extract
#print axioms Cutoffs.closed
#print axioms Cutoffs.symmetric
#print axioms Cutoffs.finite
#print axioms Cutoffs.cofinite
#print axioms Cutoffs.missing
#print axioms Cutoffs.unique

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
