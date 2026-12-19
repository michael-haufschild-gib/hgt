import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingProfileOrders

/-!
# Recovering the predicates from the order alone

Two given labels produce a yes answer exactly when they
cover truth and have a common nonzero part. Both tests can
be made solely on reconstructed labels.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

open Label

variable {l : Label R ≃ B}

theorem contact {a b : B} : aᶜ < b ↔ a ⊔ b = ⊤ ∧ a ⊓ b ≠ ⊥ := by
  have m : aᶜ ≤ b ↔ a ⊔ b = ⊤ := by
    rw [← top_le_iff,Loss.with_alternative,top_inf_eq]
  rw [lt_iff_le_not_ge,m,le_compl_iff_disjoint_left,disjoint_iff]

theorem Realizes.cover (k : Realizes R e l) :
    (∀ p : Label R, le (given x) p → le (given y) p → p = top) ↔
      (e x).val ⊔ (e y).val = ⊤ := by
  constructor
  · intro c
    obtain ⟨p,t⟩ := l.surjective ((e x).val ⊔ (e y).val)
    have w := c p ((k.1 _ _).mpr (by rw [k.2.2.2,t]; exact le_sup_left))
      ((k.1 _ _).mpr (by rw [k.2.2.2,t]; exact le_sup_right))
    rw [← t,w,k.2.2.1]
  intro m p a b
  have g := sup_le ((k.1 _ _).mp a) ((k.1 _ _).mp b)
  rw [k.2.2.2,k.2.2.2,m] at g
  exact l.injective ((top_unique g).trans k.2.2.1.symm)

theorem Realizes.overlap (k : Realizes R e l) :
    (∃ p : Label R, p ≠ bottom ∧ le p (given x) ∧ le p (given y)) ↔
      (e x).val ⊓ (e y).val ≠ ⊥ := by
  constructor
  · rintro ⟨p,n,a,b⟩ t
    have g := le_inf ((k.1 _ _).mp a) ((k.1 _ _).mp b)
    rw [k.2.2.2,k.2.2.2,t] at g
    exact n (l.injective ((bot_unique g).trans k.2.1.symm))
  intro n
  obtain ⟨p,t⟩ := l.surjective ((e x).val ⊓ (e y).val)
  exact ⟨p,fun a => n (t.symm.trans ((congrArg l a).trans k.2.1)),
    (k.1 _ _).mpr (by rw [k.2.2.2,t]; exact inf_le_left),
    (k.1 _ _).mpr (by rw [k.2.2.2,t]; exact inf_le_right)⟩

theorem Realizes.test_eq (k : Realizes R e l) (x : X) :
    e '' predicted R x = row (e x) := by
  ext i
  obtain ⟨y,rfl⟩ := e.surjective i
  rw [e.injective.mem_set_image,predicted,Set.mem_setOf_eq,member,contact,k.cover,k.overlap]

theorem Realizes.reports (k : Realizes R e l) :
    Blocks.Carries e H (family B) ↔ H = Set.range (predicted R) := by
  have a (D : Set X) : e '' D ∈ family B ↔ D ∈ Set.range (predicted R) := by
    rw [← rows]
    constructor
    · rintro ⟨i,g⟩
      obtain ⟨x,rfl⟩ := e.surjective i
      exact ⟨x,e.injective.image_injective ((k.test_eq _).trans g)⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,(k.test_eq x).symm⟩
  exact ⟨fun m => Set.ext fun D => (m D).symm.trans (a D),by rintro rfl; exact a⟩

#print axioms contact
#print axioms Realizes.cover
#print axioms Realizes.overlap
#print axioms Realizes.test_eq
#print axioms Realizes.reports

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
