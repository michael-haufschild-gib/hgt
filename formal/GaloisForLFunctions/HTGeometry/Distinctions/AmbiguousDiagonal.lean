import GaloisForLFunctions.HTGeometry.Distinctions.DisplacedRegion

/-!
# Only a partition into four atoms can be ambiguous

For a witness x take x together with its second image. The
second involution preserves this union. The first moves it
completely away. Agreement of the marks forces it to use up
the whole complement. The same argument for every smaller
nonzero part forces x to be an atom.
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

theorem Fork.opposite (a : Function.Involutive f₁) (b : Function.Involutive f₂)
    (m : ∀ z, Mark f₁ z ↔ Mark f₂ z) (k : Fork f₁ f₂ x) :
    f₁ (x ⊔ f₂ x) = (x ⊔ f₂ x)ᶜ := by
  have d : Disjoint (f₁ x) (f₂ x) := k.2.2
  have g := d.map_orderIso f₁
  rw [a x] at g
  have u := (m (f₂ x)).mpr k.2.1.image
  have w : Disjoint (x ⊔ f₂ x) (f₁ (x ⊔ f₂ x)) := by
    rw [f₁.map_sup]
    exact disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨k.1.disjoint,g⟩,
      disjoint_sup_right.mpr ⟨d.symm,u.disjoint⟩⟩
  apply (eq_or_lt_of_le w.le_compl_left).resolve_right
  intro t
  have n := fun e : x ⊔ f₂ x = ⊥ => k.1.1 (bot_unique (le_sup_left.trans e.le))
  exact ((m _).mp ⟨n,t⟩).different (by rw [f₂.map_sup,b x,sup_comm])

theorem Fork.atom (a : Function.Involutive f₁) (b : Function.Involutive f₂)
    (m : ∀ z, Mark f₁ z ↔ Mark f₂ z) (k : Fork f₁ f₂ x) : IsAtom x := by
  refine ⟨k.1.1,fun y l => by_contra fun n => ?_⟩
  have t := (k.down n l.le).opposite a b m
  have e := k.opposite a b m
  have i := f₁.monotone (sup_le_sup l.le (f₂.monotone l.le))
  rw [t,e,compl_le_compl_iff_le] at i
  have j := le_inf le_rfl (le_sup_left.trans i)
  rw [inf_sup_left,(Disjoint.mono le_rfl (f₂.monotone l.le) k.2.1.disjoint).eq_bot,
    sup_bot_eq] at j
  exact l.not_ge (j.trans inf_le_right)

/-- Two atoms whose images are the two atoms on the other side. -/
def Paired (l : B ≃o B) :=
  ∃ x y, IsAtom x ∧ IsAtom y ∧ x ≠ y ∧ l (x ⊔ y) = (x ⊔ y)ᶜ

theorem paired (h : Ample B) (a : Function.Involutive f₁) (b : Function.Involutive f₂)
    (m : ∀ z, Mark f₁ z ↔ Mark f₂ z) (e : f₁ ≠ f₂) : Paired f₁ := by
  obtain ⟨p,k⟩ := witness h a b m e
  have i := k.atom a b m
  exact ⟨_,_,i,(f₂.isAtom_iff _).mpr i,k.2.1.different.symm,k.opposite a b m⟩

theorem Paired.partition (k : Paired l) :
    ∃ x y z w : B, IsAtom x ∧ IsAtom y ∧ IsAtom z ∧ IsAtom w ∧ x ≠ y ∧ z ≠ w ∧
      (x ⊔ y)ᶜ = z ⊔ w := by
  obtain ⟨x,y,p,q,n,t⟩ := k
  rw [l.map_sup] at t
  exact ⟨_,_,_,_,p,q,(l.isAtom_iff _).mpr p,(l.isAtom_iff _).mpr q,n,
    fun h => n (l.injective h),t.symm⟩

#print axioms Fork.opposite
#print axioms Fork.atom
#print axioms paired
#print axioms Paired.partition

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
