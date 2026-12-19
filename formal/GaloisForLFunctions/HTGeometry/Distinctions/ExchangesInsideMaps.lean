import GaloisForLFunctions.HTGeometry.Distinctions.SparseMaps

/-!
# Every change still contains an ordinary exchange

The direct map may miss some items. Its transpose cannot miss
an atom. Whenever the transpose changes one atom, every fixed
item agrees on that atom and its image. Their exchange thus
moves a subset of the originally moved items.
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

theorem Transposes.unique [IsAtomic C] {β : Item B → Item C}
    (k : Transposes α f) (l : Transposes β f) : α = β := by
  funext i
  apply Subtype.ext
  apply Atoms.injective
  exact Set.ext fun p => (k i p).trans (l i p).symm

theorem sparse_rename (f : B ≃o C) : Preserves (basic B) (basic C) (rename f) := by
  rintro _ ⟨p,rfl⟩
  let q : Point B := ⟨_,(f.symm.isAtom_iff _).mpr p.property⟩
  exact ⟨q,Set.ext fun _ => f.symm_apply_le⟩

theorem restrict (m : Admissible (family B) σ) : Admissible (basic B) σ := by
  by_cases h : Ample B
  · obtain ⟨l,rfl⟩ := realize h m
    exact sparse_rename l
  have k : σ = id := by_contra fun n => h (ample_of_move n)
  rw [k]
  exact fun _ t => t

theorem Transposes.active [IsAtomic B] (k : Transposes σ g) (n : σ ≠ id) :
    ∃ p, g p ≠ p := by
  by_contra m
  apply n
  exact k.unique (β := id) fun i p => by rw [show g p = p from by_contra fun q => m ⟨p,q⟩]; rfl

theorem Transposes.near (h : Ample B) (k : Transposes σ g) (z : p ≠ g p) :
    ∃ τ, FirstMove (family B) τ ∧ moved τ ⊆ moved σ ∧
      ∀ i, τ i = i ↔ (p.val ≤ i.val ↔ (g p).val ≤ i.val) := by
  have a := pair_loss p.property (g p).property (fun e => z (Subtype.ext e))
  let b := elementary_binary a
  let τ := rename b.orderIso
  have t (i : Item B) : τ i = i ↔ (p.val ≤ i.val ↔ (g p).val ≤ i.val) := by
    rw [Subtype.ext_iff]
    exact stationary.trans (pair_keeps p.property (g p).property)
  refine ⟨τ,(first_move h).mpr ⟨_,b,a,rfl⟩,fewer.mpr ?_,t⟩
  intro i l
  apply (t i).mpr
  have f := k i p
  rwa [l] at f

theorem below [IsAtomic B] (m : Admissible (basic B) σ) (n : σ ≠ id) :
    ∃ τ, FirstMove (family B) τ ∧ moved τ ⊆ moved σ := by
  have h := ample_of_move n
  obtain ⟨g,k,_⟩ := (sparse_maps h).mp m
  obtain ⟨p,t⟩ := k.active n
  obtain ⟨τ,a,l,_⟩ := k.near h (Ne.symm t)
  exact ⟨_,a,l⟩

theorem first_still [IsAtomic B] (m : FirstMove (family B) σ) :
    FirstMove (basic B) σ := by
  refine ⟨restrict m.1,m.2.1,fun τ a n k => ?_⟩
  obtain ⟨γ,l,e⟩ := below a n
  exact (m.2.2 _ l.1 l.2.1 (e.trans k)).trans e

#print axioms Transposes.unique
#print axioms sparse_rename
#print axioms restrict
#print axioms Transposes.active
#print axioms Transposes.near
#print axioms below
#print axioms first_still

end Statements.Readings.Bases

end GaloisForLFunctions.HTGeometry.Distinctions
