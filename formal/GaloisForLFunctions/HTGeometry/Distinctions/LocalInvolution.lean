import GaloisForLFunctions.HTGeometry.Distinctions.AllPredicateMaps

/-!
# A smaller involution inside any nonidentity motion

Transfer a displaced part to its image and transfer the
image back. This fixes everything outside their union and
every statement already fixed by the original motion.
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

def transfer (l : B ≃o B) (p x : B) :=
  l (x ⊓ p) ⊔ l.symm (x ⊓ l p) ⊔ x ⊓ (p ⊔ l p)ᶜ

theorem monotone_transfer (l : B ≃o B) (p : B) : Monotone (transfer l p) :=
  fun _ _ k => sup_le_sup (sup_le_sup (l.monotone (inf_le_inf_right _ k))
    (l.symm.monotone (inf_le_inf_right _ k))) (inf_le_inf_right _ k)

theorem in_left (d : Disjoint p (l p)) (x : B) :
    transfer l p x ⊓ p = l.symm (x ⊓ l p) := by
  have t : l.symm (x ⊓ l p) ≤ p := (l.symm.monotone inf_le_right).trans
    (l.symm_apply_apply _).le
  rw [transfer,inf_sup_right,inf_sup_right,
    (Disjoint.mono (l.monotone inf_le_right) le_rfl d.symm).eq_bot,
    inf_eq_left.mpr t,(Disjoint.mono inf_le_right le_sup_left disjoint_compl_left).eq_bot,
    bot_sup_eq,sup_bot_eq]

theorem in_right (d : Disjoint p (l p)) (x : B) :
    transfer l p x ⊓ l p = l (x ⊓ p) := by
  have t : l.symm (x ⊓ l p) ≤ p := (l.symm.monotone inf_le_right).trans
    (l.symm_apply_apply _).le
  rw [transfer,inf_sup_right,inf_sup_right,
    (Disjoint.mono t le_rfl d).eq_bot,inf_eq_left.mpr (l.monotone inf_le_right),
    (Disjoint.mono inf_le_right le_sup_right disjoint_compl_left).eq_bot,
    sup_bot_eq,sup_bot_eq]

theorem exterior (l : B ≃o B) (p x : B) :
    transfer l p x ⊓ (p ⊔ l p)ᶜ = x ⊓ (p ⊔ l p)ᶜ := by
  have t : l.symm (x ⊓ l p) ≤ p := (l.symm.monotone inf_le_right).trans
    (l.symm_apply_apply _).le
  have r : l (x ⊓ p) ⊔ l.symm (x ⊓ l p) ≤ p ⊔ l p :=
    sup_le (le_sup_of_le_right (l.monotone inf_le_right)) (le_sup_of_le_left t)
  rw [transfer,inf_sup_right,(Disjoint.mono r le_rfl disjoint_compl_right).eq_bot,
    bot_sup_eq,inf_assoc,inf_idem]

theorem twice (d : Disjoint p (l p)) : Function.Involutive (transfer l p) := by
  intro x
  change l (transfer l p x ⊓ p) ⊔ l.symm (transfer l p x ⊓ l p) ⊔
    transfer l p x ⊓ (p ⊔ l p)ᶜ = x
  rw [in_left d,in_right d,exterior,l.apply_symm_apply,l.symm_apply_apply,
    sup_comm (x ⊓ l p),← inf_sup_left,split_at]

theorem preserves_fixed (e : l x = x) (p : B) : transfer l p x = x := by
  have g : l.symm x = x := l.symm_apply_eq.mpr e.symm
  rw [transfer,l.map_inf,l.symm.map_inf,e,g,l.symm_apply_apply,
    sup_comm (x ⊓ l p),← inf_sup_left,split_at]

theorem transfer_moves (n : p ≠ ⊥) (d : Disjoint p (l p)) : transfer l p p ≠ p := by
  intro r
  have t := in_right d p
  rw [r,d.eq_bot,inf_idem] at t
  exact n (l.injective (t.symm.trans l.map_bot.symm))

def swapRegion (d : Disjoint p (l p)) : B ≃o B :=
  ((twice d).toPerm _).toOrderIso (monotone_transfer l p) (monotone_transfer l p)

theorem localized (n : p ≠ ⊥) (d : Disjoint p (l p)) :
    ∃ u : Loss B, u.Binary ∧ u ≠ ⊥ ∧ ¬u.Keeps p ∧ ∀ x, l x = x → u.Keeps x := by
  obtain ⟨u,e,_⟩ := (order_involution (swapRegion d)).mp (twice d)
  have k : ¬u.Keeps p := fun r => transfer_moves n d
    ((congrFun e p).symm.trans (stationary.mpr r))
  exact ⟨u,binary.mp (e.symm ▸ (swapRegion d).monotone),fun z => k (exact_iff.mp z _),k,
    fun x t => stationary.mp ((congrFun e x).trans (preserves_fixed t _))⟩

#print axioms in_left
#print axioms in_right
#print axioms exterior
#print axioms twice
#print axioms preserves_fixed
#print axioms transfer_moves
#print axioms localized

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
