import GaloisForLFunctions.HTGeometry.Distinctions.OrderErasures

/-!
# Recovering the order, intervals and their obstruction

The full list of lower records remembers the order by unary
implication. Which regions admit resets then remembers every
closed interval. A strict three point chain is the precise
obstruction to having positive erasures everywhere.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

namespace OrderRecords

variable {I R : Type*} [PartialOrder I] {A B S T o : Set I} {i j k : I}

theorem implication : i ≤ j ↔ ∀ S ∈ ideals I, j ∈ S → i ∈ S :=
  ⟨fun p _ s => fun t => s p t,fun q => q _ (isLowerSet_Iic j) le_rfl⟩

theorem enclosed : (i ≤ j ∧ j ≤ k) ∨ (k ≤ j ∧ j ≤ i) ∨ j = i ∨ j = k ↔
    ∀ A, (∃ o, Allowed (ideals I) A o) → i ∈ A → k ∈ A → j ∈ A := by
  constructor
  · intro t A h a b
    have v := convex_iff.mp h
    rcases t with l|l|rfl|rfl
    · exact v.out a b l
    · exact v.out b a l
    · exact a
    exact b
  intro h
  by_cases p : i ≤ k
  · have u : (Set.Icc i k).OrdConnected :=
      ⟨fun _ a _ b _ l => ⟨a.1.trans l.1,l.2.trans b.2⟩⟩
    exact .inl (h _ (convex_iff.mpr u) ⟨le_rfl,p⟩ ⟨p,le_rfl⟩)
  by_cases q : k ≤ i
  · have u : (Set.Icc k i).OrdConnected :=
      ⟨fun _ a _ b _ l => ⟨a.1.trans l.1,l.2.trans b.2⟩⟩
    exact .inr (.inl (h _ (convex_iff.mpr u) ⟨q,le_rfl⟩ ⟨le_rfl,q⟩))
  have u : ({i,k} : Set I).OrdConnected := by
    constructor
    rintro x (rfl|rfl) y (rfl|rfl) z l
    · exact .inl (le_antisymm l.2 l.1)
    · exact (p (l.1.trans l.2)).elim
    · exact (q (l.1.trans l.2)).elim
    exact .inr (le_antisymm l.2 l.1)
  exact .inr (.inr (h _ (convex_iff.mpr u) (Or.inl rfl) (Or.inr rfl)))

theorem all_regions :
    (∀ A, ∃ o, Allowed (ideals I) A o) ↔ ¬∃ i j k : I, i < j ∧ j < k := by
  constructor
  · rintro h ⟨i,j,k,p,q⟩
    have l := (convex_iff.mp (h {i,k})).out
      (show i ∈ ({i,k} : Set I) from .inl rfl) (show k ∈ ({i,k} : Set I) from .inr rfl)
      (show j ∈ Set.Icc i k from ⟨p.le,q.le⟩)
    exact l.elim p.ne.symm q.ne
  intro n A
  apply convex_iff.mpr
  refine ⟨fun i a k b j l => ?_⟩
  by_contra t
  exact n ⟨i,j,k,lt_of_le_of_ne l.1 (fun e => t (e ▸ a)),
    lt_of_le_of_ne l.2 (fun e => t (e.symm ▸ b))⟩

theorem separation [Fintype I] [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    [Nontrivial R] :
    (∃ F : Set I → (Set I → R) → Set I → R, Stable (ideals I) F) ∧
    ((∀ A, PositiveAt (ideals I) A R) ↔ ¬∃ i j k : I, i < j ∧ j < k) :=
  ⟨stable_exists.mpr (independent _),
    (forall_congr' fun A => positive_at (C := ideals I) (A := A) (R := R)).trans all_regions⟩

theorem three_places :
    (∃ F : Set (Fin 3) → (Set (Fin 3) → ℤ) → Set (Fin 3) → ℤ,
      Stable (ideals (Fin 3)) F) ∧ ¬PositiveAt (ideals (Fin 3)) {0,2} ℤ := by
  refine ⟨stable_exists.mpr (independent _),fun h => ?_⟩
  have t := (positive.mp h).out
    (show (0 : Fin 3) ∈ ({0,2} : Set (Fin 3)) from .inl rfl)
    (show (2 : Fin 3) ∈ ({0,2} : Set (Fin 3)) from .inr rfl)
    (show (1 : Fin 3) ∈ Set.Icc 0 2 from ⟨by decide,by decide⟩)
  exact t.elim (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)

#print axioms implication
#print axioms enclosed
#print axioms all_regions
#print axioms separation
#print axioms three_places

end OrderRecords

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
