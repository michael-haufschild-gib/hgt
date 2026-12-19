import GaloisForLFunctions.HTGeometry.Distinctions.AutomaticReversibility

/-!
# Exact classification of functions preserving the predicates

The available unary predicates determine every change of
presentation. Its inverse can be read from the pullbacks.
When there are items it uniquely extends to the full logic.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Changes

variable {X : Type*} {H : Set (Set X)} {P D : Set X} {φ ψ : X → X}

variable {A : Set (Item B)} {σ τ : Item B → Item B}

variable {Y : Type*} {K : Set (Set Y)} {α : Item B → Item C} {β : Item C → Item B}

theorem Dual.as_order (k : Dual α β) :
    ∃! e : Item B ≃o Item C, ∀ i, e i = α i := by
  let l := k.equiv.toOrderIso k.monotone k.symm.monotone
  exact ⟨l,fun _ => rfl,fun j r => OrderIso.ext (funext r)⟩

theorem dual_rename (f : B ≃o C) : Dual (rename f) (rename f.symm) := by
  intro i j
  rw [member,member]
  change j.valᶜ < f i.val ↔ (f.symm j.val)ᶜ < i.val
  rw [← map_not,← f.symm.lt_iff_lt,f.symm_apply_apply]

theorem Dual.preserves (k : Dual α β) : Preserves (family B) (family C) α := by
  intro D t
  rw [← rows] at t
  obtain ⟨j,rfl⟩ := t
  rw [show α ⁻¹' row j = row (β j) from Set.ext fun i => k i j]
  exact row_mem _

theorem restore_function (h : Ample B) :
    Preserves (family B) (family C) α ↔ ∃! f : B ≃o C, ∀ i, f i.val = (α i).val := by
  constructor
  · intro m
    obtain ⟨β,k,_⟩ := dual_iff.mp m
    exact restore (e := k.equiv) h k.isomorphism
  rintro ⟨f,p,_⟩
  have e : α = rename f := funext fun i => Subtype.ext (p i).symm
  rw [e]
  exact (dual_rename f).preserves

theorem precisely (α : Item B → Item C) :
    Preserves (family B) (family C) α ↔
      ∃! g : Item B ≃o Item C, ∀ i, g i = α i := by
  constructor
  · intro m
    obtain ⟨β,k,_⟩ := dual_iff.mp m
    exact k.as_order
  rintro ⟨g,m,_⟩
  by_cases h : Ample B
  · apply (restore_function h).mpr
    have z : α = g := funext fun i => (m i).symm
    rw [z]
    exact restore (e := g.toEquiv) h (fun _ _ => g.le_iff_le)
  intro D t
  rw [← rows] at t
  obtain ⟨j,_⟩ := t
  exact (h ⟨_,(g.symm j).property⟩).elim

theorem reversible (m : Preserves (family B) (family C) α) :
    ∃! β, Preserves (family C) (family B) β ∧
      Function.LeftInverse β α ∧ Function.RightInverse β α := by
  obtain ⟨β,k,_⟩ := dual_iff.mp m
  refine ⟨β,⟨k.symm.preserves,k.left,k.right⟩,fun s r => funext fun j => ?_⟩
  exact (congrArg s (k.right j).symm).trans (r.2.1 (β j))

theorem exchanges_iff (m : Admissible (family B) σ) :
    Function.Involutive σ ↔ Dual σ σ := by
  obtain ⟨τ,k,_⟩ := dual_iff.mp (show Preserves (family B) (family B) σ from m)
  refine ⟨fun r => ?_,fun d => d.left⟩
  have e : τ = σ := funext fun i => (automatic k.preserves).1 ((k.right i).trans (r i).symm)
  exact e ▸ k

#print axioms Dual.as_order
#print axioms dual_rename
#print axioms restore_function
#print axioms precisely
#print axioms reversible
#print axioms exchanges_iff

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
