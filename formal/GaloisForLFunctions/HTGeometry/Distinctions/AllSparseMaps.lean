import GaloisForLFunctions.HTGeometry.Distinctions.ReversibleFirstChanges

/-!
# All maps between the least question sets

Every admissible map extends uniquely to an implication
embedding of the original logics obtained by taking inverse
images along a surjection of their atoms.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Bases

open Loss Elementary Incidence Incidence.Changes
open Incidence.Unions
open Incidence.Unions.Atoms (inclusion points)

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
  {x y : B} {i j : Item B} {p q r : Point B} {σ τ : Item B → Item B}
  {α : Item B → Item C} {f : Point C → Point B} {g : Point B → Point B}

def Names (f : Point C → Point B) :=
  ∀ x : B, Atoms.Represented (f ⁻¹' points x)

theorem Transposes.names (h : Ample B) (k : Transposes α f) : Names f := by
  intro x
  have r (i : Item B) : points (α i).val = f ⁻¹' points i.val :=
    Set.ext fun p => k i p
  by_cases a : IsAtom x
  · have m := Atoms.Represented.negate (show Atoms.Represented (f ⁻¹' points xᶜ) from
      ⟨_,r (missing h a)⟩)
    rw [Atoms.neg,Set.preimage_compl,compl_compl] at m
    exact m
  by_cases n : x = ⊥
  · subst x
    refine ⟨⊥,Set.ext fun p => iff_of_false ?_ ?_⟩
    · exact fun m => p.property.1 (le_bot_iff.mp m)
    exact fun m => (f p).property.1 (le_bot_iff.mp m)
  by_cases q : x = ⊤
  · subst x
    exact ⟨⊤,Set.ext fun _ => iff_of_true le_top le_top⟩
  exact ⟨_,r ⟨x,⟨n,a⟩,q⟩⟩

def ActsOnAtoms (f : Point C → Point B) (e : B ↪o C) :=
  ∀ x, points (e x) = f ⁻¹' points x

theorem embedding [IsAtomic B] [IsAtomic C] (m : Names f) (p : Function.Surjective f) :
    ∃! e, ActsOnAtoms f e := by
  choose F k using m
  have d (x y) : F x ≤ F y ↔ x ≤ y := by
    rw [← inclusion,k,k,Set.preimage_subset_preimage_iff (fun z _ => p z),inclusion]
  refine ⟨OrderEmbedding.ofMapLEIff F d,k,?_⟩
  intro g h
  ext x
  exact Atoms.injective ((h x).trans (k x).symm)

theorem embeddable (e : B ↪o C) (i : Item B) : Wide (e i.val) ∧ e i.val ≠ ⊤ := by
  obtain ⟨p,b,t,_⟩ := portion (i := i) (y := ⊥)
    (fun r => i.property.1.1 (le_bot_iff.mp r))
  have m : e p ≠ ⊥ := fun l => b (le_bot_iff.mp (e.le_iff_le.mp (l.le.trans bot_le)))
  exact ⟨bigger m (e.lt_iff_lt.mpr t),fun l => i.property.2
    (top_unique (e.le_iff_le.mp (le_top.trans l.ge)))⟩

theorem represents [IsAtomic B] [IsAtomic C] (h : Ample B) (f : Point C → Point B) :
    (∃! α, Transposes α f) ↔ Function.Surjective f ∧ Names f := by
  refine ⟨fun ⟨_,k,_⟩ => ⟨k.onto h,k.names h⟩,fun ⟨p,m⟩ => ?_⟩
  obtain ⟨e,l,_⟩ := embedding m p
  let α : Item B → Item C := fun i => ⟨_,embeddable e i⟩
  have a : Transposes α f := fun i q => Set.ext_iff.mp (l i.val) q
  exact ⟨α,a,fun β b => b.unique a⟩

theorem Transposes.one_to_one (a : Ample C) (k : Transposes α f)
    (p : Function.Surjective α) : Function.Injective f := by
  intro x y e
  obtain ⟨i,t⟩ := p (missing a x.property)
  by_contra n
  have d : y.val ≤ (α i).val := by rw [t]; exact (at_missing a).mpr (Ne.symm n)
  have g := (k i x).mpr (e.symm ▸ (k i y).mp d)
  rw [t] at g
  exact (at_missing (p := x) (q := x) a).mp g rfl

#print axioms Transposes.names
#print axioms embedding
#print axioms embeddable
#print axioms represents
#print axioms Transposes.one_to_one

end Statements.Readings.Bases

end GaloisForLFunctions.HTGeometry.Distinctions
