import GaloisForLFunctions.HTGeometry.Distinctions.CanonicalTestIndex
import GaloisForLFunctions.HTGeometry.Distinctions.Normalization

/-!
# Recognizing additional readings

Truth and atoms have been removed from the observed list.
An atom can report yes only when all proper divisible items
do. Restoring these extreme readings gives a complete test
for extending the table by one arbitrary loss.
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

variable {J : Set (Set Y)} {D P : Set X} {v : X ≃ Y} {φ ψ ξ : X → X}

open Feasible

def restoreAnswers (D : Set (Item B)) : Set B :=
  {x | x = ⊤ ∨ (D = Set.univ ∧ IsAtom x) ∨ ∃ i ∈ D, i.val = x}

theorem retain (D : Set (Item B)) (i : Item B) :
    i.val ∈ restoreAnswers D ↔ i ∈ D := by
  constructor
  · rintro (m|⟨_,p⟩|⟨j,k,e⟩)
    · exact (i.property.2 m).elim
    · exact (i.property.1.2 p).elim
    exact (show j = i from Subtype.ext e) ▸ k
  exact fun p => .inr (.inr ⟨_,p,rfl⟩)

theorem restore_yes (a : Ample B) (u : Loss B) : restoreAnswers (yes u) = full u := by
  ext x
  constructor
  · rintro (rfl|⟨m,p⟩|⟨i,k,rfl⟩)
    · exact Feasible.top u
    · exact (on_atom p).mpr ((all_true a).mp m)
    exact k
  intro k
  by_cases n : x = ⊤
  · exact .inl n
  by_cases p : IsAtom x
  · exact .inr (.inl ⟨(all_true a).mpr ((on_atom p).mp k),p⟩)
  have v : x ≠ ⊥ := by
    rintro rfl
    exact n (u.keeps_bot.eq.symm.trans k)
  exact .inr (.inr ⟨⟨x,⟨v,p⟩,n⟩,k,rfl⟩)

/-- The membership test is independent of the choice of representation. -/
def Additional (D : Set (Item B)) :=
  Bounds (Free (restoreAnswers D)) ∧ restoreAnswers D = normalize (restoreAnswers D)

theorem additional (a : Ample B) (D : Set (Item B)) :
    Additional D ↔ ∃! u : Loss B, D = yes u := by
  rw [Additional,← normalized]
  constructor
  · rintro ⟨u,k⟩
    have m : D = yes u := Set.ext fun i => (retain D i).symm.trans
      (show i.val ∈ restoreAnswers D ↔ i.val ∈ full u by rw [k])
    exact ⟨_,m,fun v e => Readings.injective a (e.symm.trans m)⟩
  rintro ⟨u,rfl,_⟩
  exact ⟨_,restore_yes a u⟩

theorem finite_additional [Finite B] (D : Set (Item B)) :
    Additional D ↔ restoreAnswers D = normalize (restoreAnswers D) :=
  and_iff_right (free_bounds _)

theorem representation_independent {C : Type*} [BooleanAlgebra C] {g : X ≃ Item C}
    (n : Nonempty X) (a : Blocks.Carries e H (family B)) (b : Blocks.Carries g H (family C))
    (P : Set X) : Additional (e '' P) → Additional (g '' P) := by
  intro t
  obtain ⟨u,r,_⟩ := (additional (inhabited.mp (n.map e)) _).mp t
  obtain ⟨f,m,_⟩ := unique_extension n a b
  have k : Extends (e.symm.trans g) f := by
    intro i
    obtain ⟨x,rfl⟩ := e.surjective i
    rw [m,Equiv.trans_apply,e.symm_apply_apply]
  have w := k.read u
  rw [← r] at w
  have l : g '' P = yes (liftOrder f u) := by
    rw [← w]
    change g '' P = (g ∘ e.symm) '' (e '' P)
    rw [Set.image_comp,e.symm_image_image]
  rw [Additional,← normalized,l]
  exact ⟨_,restore_yes (inhabited.mp (n.map g)) _⟩

#print axioms restore_yes
#print axioms additional
#print axioms finite_additional
#print axioms representation_independent

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
