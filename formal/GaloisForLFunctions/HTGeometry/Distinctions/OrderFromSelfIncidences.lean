import GaloisForLFunctions.HTGeometry.Distinctions.ThreeMatchings

/-!
# Partial agreement on self-incidences orders all symmetric assignments

Retain an assigned predicate only when it marks its own item.
Extension of these partial assignments is exactly the order of
the corresponding losses. The test compares no other entries.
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

/-- Extension on the part visible from the diagonal. -/
def ExtendsMarks {X : Type*} {H : Set (Set X)} (t s : X ≃ H) :=
  ∀ i ∈ diagonal t, t i = s i

theorem ExtendsMarks.inclusion (k : ExtendsMarks t t') :
    diagonal t ⊆ diagonal t' := by
  intro i a
  change i ∈ (t' i).val
  rw [← k i a]
  exact a

theorem entry_eq : assign f₁ i = assign f₂ i ↔ f₁ (i.valᶜ) = f₂ (i.valᶜ) := by
  change (matching B) (rename f₁ i) = (matching B) (rename f₂ i) ↔ _
  rw [(matching B).injective.eq_iff,Subtype.ext_iff,map_not,map_not,compl_inj_iff]
  rfl

theorem marked_agreement : ExtendsMarks (assign f₁) (assign f₂) ↔
    ∀ x, Mark f₁ x → f₁ x = f₂ x := by
  constructor
  · intro h x a
    have e := entry_eq.mp (h _ (diagonal_mem a))
    change f₁ (xᶜᶜ) = f₂ (xᶜᶜ) at e
    rwa [compl_compl] at e
  exact fun h _ k => entry_eq.mpr (h _ (self_incidence.mp k))

theorem below_image (l : u ≤ v) (d : Disjoint x (u.turn x)) : u.turn x ≤ v.turn x := by
  have a := le_sup_left.trans ((u.turn_join x).le.trans (order.mp l _))
  rw [← v.turn_join,sup_comm,with_alternative,inf_eq_left.mpr d.le_compl_left] at a
  exact a

theorem same_image (l : u ≤ v) (b : v.Binary) (d : Disjoint x (u.turn x)) :
    u.turn x = v.turn x := by
  have g := below_image l (show Disjoint (u.turn x) (u.turn (u.turn x)) by
    rw [u.reversal]; exact d.symm)
  rw [u.reversal] at g
  have k := binary.mpr b g
  rw [v.reversal] at k
  exact le_antisymm (below_image l d) k

theorem marked_order (h : Ample B) (a : u.Binary) (b : v.Binary) :
    ExtendsMarks (assign a.orderIso) (assign b.orderIso) ↔ u ≤ v := by
  rw [marked_agreement,weaker]
  refine ⟨fun g x k => stationary.mp ?_,fun l _ d =>
    same_image (weaker.mpr l) b d.disjoint⟩
  by_contra n
  have p : x ⊓ (u.turn x)ᶜ ≠ ⊥ := by
    intro e
    have z := without.mpr e
    have i := binary.mpr a z
    rw [u.reversal] at i
    exact n (le_antisymm i z)
  have t : Disjoint (x ⊓ (u.turn x)ᶜ) (a.orderIso (x ⊓ (u.turn x)ᶜ)) :=
    Disjoint.mono inf_le_right (binary.mpr a inf_le_left) disjoint_compl_left
  obtain ⟨q,m,r⟩ := small_mark h p t
  have e : u.turn q = v.turn q := g q r
  have y := binary.mpr b (m.trans inf_le_left)
  rw [← e,stationary.mpr k] at y
  have z := binary.mpr a (m.trans inf_le_right)
  rw [turn_neg,u.reversal] at z
  exact r.image.1 (le_bot_iff.mp ((le_inf y z).trans inf_compl_eq_bot.le))

theorem order_from_marks (h : Ample B) (a : Acts t u) (b : Acts t' v) :
    ExtendsMarks t t' ↔ u ≤ v := by
  obtain ⟨k,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact marked_order h k j

#print axioms entry_eq
#print axioms marked_agreement
#print axioms same_image
#print axioms marked_order
#print axioms order_from_marks

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
