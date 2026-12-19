import GaloisForLFunctions.HTGeometry.Distinctions.SizeOfTheCore
import Mathlib.Order.Completion

/-!
# Classical logic survives order completion

Every cut is determined by its principal lower bounds and
also by its principal upper bounds. Removing a principal
upper bound from a join proves distributivity. Complement
is recovered by reversing the opposite bounds.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

theorem from_below :
    P ≤ Q ↔ ∀ x, principal x ≤ P → principal x ≤ Q := by
  simp only [principal_le_iff]
  exact Concept.extent_subset_extent_iff.symm.trans
    ⟨fun h _ a => h a,fun h _ => h _⟩

theorem from_above :
    P ≤ Q ↔ ∀ x, Q ≤ principal x → P ≤ principal x := by
  simp only [le_principal_iff]
  exact Concept.intent_subset_intent_iff.symm.trans
    ⟨fun h _ a => h a,fun h _ => h _⟩

theorem prime_zero : principal (⊥ : B) = ⊥ :=
  bot_unique (from_above.mpr fun _ _ => principal_le_principal.mpr bot_le)

theorem prime_top : principal (⊤ : B) = ⊤ :=
  top_unique (from_below.mpr fun _ _ => principal_le_principal.mpr le_top)

theorem prime_sup (x y : B) : principal (x ⊔ y) = principal x ⊔ principal y :=
  le_antisymm (from_above.mpr fun _ l => principal_le_principal.mpr (sup_le
    (principal_le_principal.mp (le_sup_left.trans l))
    (principal_le_principal.mp (le_sup_right.trans l))))
    (sup_le (principal_le_principal.mpr le_sup_left) (principal_le_principal.mpr le_sup_right))

theorem prime_inf (x y : B) : principal (x ⊓ y) = principal x ⊓ principal y :=
  le_antisymm (le_inf (principal_le_principal.mpr inf_le_left)
    (principal_le_principal.mpr inf_le_right))
    (from_below.mpr fun _ l => principal_le_principal.mpr (le_inf
      (principal_le_principal.mp (l.trans inf_le_left))
      (principal_le_principal.mp (l.trans inf_le_right))))

theorem remove_part (l : principal x ≤ P ⊔ Q) (m : P ≤ principal y) :
    principal (x ⊓ yᶜ) ≤ Q := by
  apply from_above.mpr
  intro z h
  apply principal_le_principal.mpr
  apply with_alternative.mp
  rw [← principal_le_principal,prime_sup]
  exact l.trans (sup_le_sup m h)

theorem distribute (P Q R : DedekindCut B) : (P ⊔ Q) ⊓ (P ⊔ R) ≤ P ⊔ Q ⊓ R := by
  apply from_below.mpr
  intro x l
  apply from_above.mpr
  intro y m
  have g := le_sup_left.trans m
  have t := le_inf (remove_part (l.trans inf_le_left) g) (remove_part (l.trans inf_le_right) g)
  apply principal_le_principal.mpr
  exact without.mpr (bot_unique ((le_inf (principal_le_principal.mp
    (t.trans (le_sup_right.trans m))) inf_le_right).trans inf_compl_eq_bot.le))

def oppositeCut (P : DedekindCut B) : DedekindCut B :=
  ⨅ x : B, ⨅ _ : principal x ≤ P, principal xᶜ

theorem at_opposite : principal x ≤ oppositeCut P ↔ P ≤ principal xᶜ := by
  rw [oppositeCut,le_iInf₂_iff,from_below (P := P)]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    principal_le_principal.trans (le_compl_iff_le_compl.trans principal_le_principal.symm)

theorem annihilate (P : DedekindCut B) : P ⊓ oppositeCut P ≤ ⊥ := by
  apply from_below.mpr
  intro x h
  have t := principal_le_principal.mp ((h.trans inf_le_left).trans
    (at_opposite.mp (h.trans inf_le_right)))
  rw [← prime_zero,principal_le_principal]
  exact (le_inf le_rfl t).trans inf_compl_eq_bot.le

theorem exhaustive (P : DedekindCut B) : ⊤ ≤ P ⊔ oppositeCut P := by
  apply from_above.mpr
  intro x h
  have l : principal xᶜ ≤ oppositeCut P := at_opposite.mpr (by
    rw [compl_compl]; exact le_sup_left.trans h)
  have k := principal_le_principal.mp (l.trans (le_sup_right.trans h))
  rw [← prime_top,principal_le_principal]
  exact (sup_compl_eq_top (x := x)).ge.trans (sup_le le_rfl k)

scoped instance complete : CompleteBooleanAlgebra (DedekindCut B) where
  toCompleteLattice := inferInstance
  le_sup_inf := distribute
  compl := oppositeCut
  inf_compl_le_bot := annihilate
  top_le_sup_compl := exhaustive
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

#print axioms from_below
#print axioms from_above
#print axioms prime_zero
#print axioms prime_top
#print axioms prime_sup
#print axioms prime_inf
#print axioms distribute
#print axioms at_opposite
#print axioms complete

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
