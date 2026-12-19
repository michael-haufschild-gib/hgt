import GaloisForLFunctions.HTGeometry.Distinctions.MatchingFinitePatterns

/-!
# A numerical recognition test for the symmetry

A finite table permits all transpositions exactly when
any pattern with the same number of affirmative answers as
an existing pattern also occurs. Each swap needed to reach
it decreases the number of missing answers.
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

def Layers (a : Q → Set X) :=
  ∀ U V, Pattern a U → U.ncard = V.ncard → Pattern a V

theorem swap_size (U : Set Q) (i j : Q) :
    ((swap i j) ⁻¹' U).ncard = U.ncard := by
  have e := Set.ncard_image_of_injective U (swap i j).injective
  rw [image_eq_preimage_symm] at e
  exact e

theorem Layers.symmetric (k : Layers a) : Symmetric a :=
  fun i j U t => k _ _ t (swap_size U i j).symm

theorem smaller {i j : Q} (l : i ∈ V \ U) (m : j ∈ U \ V) :
    V \ ((swap i j) ⁻¹' U) ⊂ V \ U := by
  constructor
  · intro p t
    refine ⟨t.1,fun n => t.2 ?_⟩
    have b : p ≠ i := fun e => l.2 (e ▸ n)
    have c : p ≠ j := fun e => m.2 (e ▸ t.1)
    rw [Set.mem_preimage,swap_apply_of_ne_of_ne b c]
    exact n
  intro h
  have k := (h l).2
  exact k (by rw [Set.mem_preimage,swap_apply_left]; exact m.1)

theorem Symmetric.layers [Finite Q] (h : Symmetric a) : Layers a := by
  intro U V m t
  suffices r : ∀ n : ℕ, ∀ W : Set Q, Pattern a W → W.ncard = V.ncard →
      (V \ W).ncard ≤ n → Pattern a V from r _ U m t le_rfl
  intro n
  induction n with
  | zero =>
    intro W p l b
    have e := (Set.ncard_eq_zero (s := V \ W)).mp (Nat.eq_zero_of_le_zero b)
    have k : V ⊆ W := fun z v => by_contra fun w =>
      Set.notMem_empty z (e.le (show z ∈ V \ W from ⟨v,w⟩))
    exact Set.eq_of_subset_of_ncard_le k l.le ▸ p
  | succ n ih =>
    intro W p l b
    by_cases t : V ⊆ W
    · exact Set.eq_of_subset_of_ncard_le t l.le ▸ p
    have d : ¬ W ⊆ V := fun k => t (Set.eq_of_subset_of_ncard_le k l.ge).ge
    obtain ⟨i,x,y⟩ := Set.not_subset.mp t
    obtain ⟨j,u,w⟩ := Set.not_subset.mp d
    have v := smaller (i := i) (j := j) (V := V) (U := W) ⟨x,y⟩ ⟨u,w⟩
    exact ih _ (h i j _ p) ((swap_size W i j).trans l)
      (Nat.le_of_lt_succ ((Set.ncard_lt_ncard v).trans_le b))

theorem layers [Finite Q] : Symmetric a ↔ Layers a :=
  ⟨Symmetric.layers,Layers.symmetric⟩

#print axioms swap_size
#print axioms Layers.symmetric
#print axioms smaller
#print axioms Symmetric.layers
#print axioms layers

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
