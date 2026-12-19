import GaloisForLFunctions.HTGeometry.Distinctions.UniversalGluing

/-!
# Exact presentation by subsets of the atoms

In an atomic algebra the membership sets of the atoms
capture all comparisons. The represented subsets need not
exhaust the power set.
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

namespace Unions

variable {f : B → B}

namespace Atoms

open Elementary

variable {P Q : Set (Point B)} {i j : Point B}

abbrev points (x : B) := Elementary.truth x

def Represented (P : Set (Point B)) := ∃ x, points x = P

theorem contains : i ∈ points x ↔ i.val ≤ x := Iff.rfl

theorem neg (x : B) : points xᶜ = (points x)ᶜ := by
  ext i
  rw [contains,Set.mem_compl_iff,contains]
  refine ⟨fun h k => i.property.1 (le_bot_iff.mp ((le_inf k h).trans inf_compl_eq_bot.le)),
    fun h => (atom_test i.property x).resolve_left h⟩

theorem join (x y : B) : points (x ⊔ y) = points x ∪ points y :=
  Set.ext fun i => atom_alternative i.property

theorem meet (x y : B) : points (x ⊓ y) = points x ∩ points y :=
  Set.ext fun _ => le_inf_iff

theorem singleton (i : Point B) : points i.val = {i} := by
  ext j
  rw [contains,i.property.le_iff_eq j.property.1,← Subtype.ext_iff]
  rfl

theorem represented (x : B) : Represented (points x) := ⟨x,rfl⟩

theorem Represented.negate (m : Represented P) : Represented Pᶜ := by
  obtain ⟨x,rfl⟩ := m
  exact ⟨_,neg x⟩

theorem Represented.union (k : Represented P) (l : Represented Q) :
    Represented (P ∪ Q) := by
  obtain ⟨x,rfl⟩ := k
  obtain ⟨y,rfl⟩ := l
  exact ⟨_,join x y⟩

theorem Represented.inter (k : Represented P) (l : Represented Q) :
    Represented (P ∩ Q) := by
  obtain ⟨x,rfl⟩ := k
  obtain ⟨y,rfl⟩ := l
  exact ⟨_,meet x y⟩

theorem inclusion [IsAtomic B] : points x ⊆ points y ↔ x ≤ y := by
  refine ⟨fun k => by_contra fun n => ?_,fun l _ t => (contains.mp t).trans l⟩
  obtain ⟨p,a,b⟩ := find_atom (mt without.mpr n)
  have c : p ≤ y := k (show (⟨p,a⟩ : Point B) ∈ points x from b.trans inf_le_left)
  exact a.1 (le_bot_iff.mp ((le_inf c (b.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem injective [IsAtomic B] : Function.Injective (points (B := B)) :=
  fun _ _ m => le_antisymm (inclusion.mp m.le) (inclusion.mp m.ge)

/-- A subset on one side of a represented cut can be named
whenever it embeds into the other side. -/
def Transferable (B : Type*) [BooleanAlgebra B] :=
  ∀ (x : B) (P : Set (Point B)), P ⊆ (points x)ᶜ → (P ↪ points x) → Represented P

#print axioms neg
#print axioms join
#print axioms meet
#print axioms singleton
#print axioms Represented.union
#print axioms inclusion
#print axioms injective

end Atoms

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
