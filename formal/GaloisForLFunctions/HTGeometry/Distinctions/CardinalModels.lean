import GaloisForLFunctions.HTGeometry.Distinctions.TwoExtensionFailures
import Mathlib.Order.BooleanSubalgebra
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Realizing every infinite threshold

Consider subsets of size below an infinite cardinal and
their complements. The singletons are exactly the atoms.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

namespace Sizes

open Cardinal

variable {X : Type u} {κ : Cardinal.{u}} {A D : Set X}

def Allowed (κ : Cardinal.{u}) (A : Set X) := #A < κ ∨ #(Aᶜ : Set X) < κ

theorem Allowed.negate (h : Allowed κ A) : Allowed κ Aᶜ := by
  unfold Allowed
  rw [compl_compl]
  exact Or.symm h

theorem Allowed.unite (h : Allowed κ A) (k : Allowed κ D) (b : ℵ₀ ≤ κ) :
    Allowed κ (A ∪ D) := by
  unfold Allowed
  rw [Set.compl_union]
  rcases h with p|p
  · rcases k with q|q
    · exact .inl ((mk_union_le _ _).trans_lt (add_lt_of_lt b p q))
    exact .inr ((mk_le_mk_of_subset Set.inter_subset_right).trans_lt q)
  exact .inr ((mk_le_mk_of_subset Set.inter_subset_left).trans_lt p)

def model (X : Type u) (b : ℵ₀ ≤ κ) : BooleanSubalgebra (Set X) where
  carrier := {A | Allowed κ A}
  supClosed' := fun _ h _ k => Allowed.unite h k b
  infClosed' := by
    intro A h D k
    have t := ((Allowed.negate h).unite (Allowed.negate k) b).negate
    rw [← Set.compl_inter,compl_compl] at t
    exact t
  compl_mem' := fun h => Allowed.negate h
  bot_mem' := .inl (by
    change #(∅ : Set X) < κ
    rw [mk_eq_zero]
    exact aleph0_pos.trans_le b)

variable {b : ℵ₀ ≤ κ}

def single (b : ℵ₀ ≤ κ) (x : X) : model X b :=
  ⟨{x},.inl (by rw [mk_singleton]; exact one_lt_aleph0.trans_le b)⟩

theorem single_le {x : X} {a : model X b} : single b x ≤ a ↔ x ∈ a.val :=
  Set.singleton_subset_iff

theorem single_atom (b : ℵ₀ ≤ κ) (x : X) : IsAtom (single b x) := by
  refine ⟨fun h => ?_,fun a l => ?_⟩
  · have t : x ∈ (single b x).val := Set.mem_singleton _
    rw [h] at t
    exact t
  rcases Set.subset_singleton_iff_eq.mp (show a.val ⊆ {x} from l.le) with h|h
  · exact Subtype.ext h
  exact (l.ne (Subtype.ext h)).elim

theorem has_atom {a : model X b} (h : a ≠ ⊥) : ∃ x, single b x ≤ a := by
  obtain ⟨x,t⟩ := Set.nonempty_iff_ne_empty.mpr
    (show a.val ≠ ∅ from fun k => h (Subtype.ext k))
  exact ⟨x,single_le.mpr t⟩

theorem atomic (X : Type u) (b : ℵ₀ ≤ κ) : IsAtomic (model X b) := by
  apply (isAtomic_iff _).mpr
  intro a
  rcases eq_or_ne a ⊥ with r|r
  · exact .inl r
  obtain ⟨x,k⟩ := has_atom r
  exact .inr ⟨_,single_atom b x,k⟩

def labels (X : Type u) (b : ℵ₀ ≤ κ) : X ≃ Point (model X b) :=
  Equiv.ofBijective (fun x => ⟨_,single_atom b x⟩) (by
    constructor
    · intro x y e
      have k : single b x = single b y := congrArg Subtype.val e
      exact Set.mem_singleton_iff.mp (single_le.mp k.le)
    intro i
    obtain ⟨x,h⟩ := has_atom i.property.1
    exact ⟨x,Subtype.ext ((i.property.le_iff_eq (single_atom b x).1).mp h)⟩)

#print axioms Allowed.unite
#print axioms single_atom
#print axioms has_atom
#print axioms atomic
#print axioms labels

end Sizes

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
