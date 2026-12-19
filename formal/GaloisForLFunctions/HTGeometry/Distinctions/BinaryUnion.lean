import GaloisForLFunctions.HTGeometry.Distinctions.AgreementOnTheDiagonal

/-!
# Two compatible partial assignments have a binary union

Agreement rules out crossing propagation from disjoint
inputs. The two upper bounds then have a pointwise union
which is already closed, and remains binary.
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

theorem transferred (a : u.Binary) (k : x ≤ u.may y) (d : Disjoint x y) :
    u.turn x ≤ y := by
  have t : x ≤ u.turn y := by
    rw [← turn_join,sup_comm,with_alternative,inf_eq_left.mpr d.le_compl_right] at k
    exact k
  exact (binary.mpr a t).trans (u.reversal y).le

def Cross (u v : Loss B) := ∀ x y, Disjoint x y → u.may x ⊓ v.may y ≤ x ⊔ y

theorem SameWhereMoved.cross (m : SameWhereMoved u v) (a : u.Binary) (b : v.Binary) :
    Cross u v := by
  intro x y d
  apply without.mpr
  let z := u.may x ⊓ v.may y ⊓ (x ⊔ y)ᶜ
  have g : Disjoint z (x ⊔ y) := Disjoint.mono inf_le_right le_rfl disjoint_compl_left
  obtain ⟨p,q⟩ := disjoint_sup_right.mp g
  have k := transferred a (inf_le_left.trans inf_le_left) p
  have l := transferred b (inf_le_left.trans inf_le_right) q
  rw [m _ (Disjoint.mono le_rfl k p) (Disjoint.mono le_rfl l q)] at k
  have t : v.turn z = ⊥ := le_bot_iff.mp ((le_inf k l).trans d.le_bot)
  exact b.orderIso.injective (t.trans b.orderIso.map_bot.symm)

theorem Cross.symm (m : Cross u v) : Cross v u := by
  intro x y d
  rw [inf_comm,sup_comm]
  exact m _ _ d.symm

theorem Cross.both (m : Cross u v) (x : B) :
    u.may (v.may x) = u.may x ⊔ v.may x := by
  refine le_antisymm ?_ (sup_le (u.mono (v.above _)) (u.above _))
  let z := (u.may x ⊔ v.may x)ᶜ
  have a : Disjoint z (u.may x) := Disjoint.mono le_rfl le_sup_left disjoint_compl_left
  have b : Disjoint z (v.may x) := Disjoint.mono le_rfl le_sup_right disjoint_compl_left
  have k := (u.slide _ _).mpr a
  have t := m z x (Disjoint.mono le_rfl (v.above x) b)
  have d : Disjoint (u.may z ⊓ v.may x) (z ⊔ x) :=
    disjoint_sup_right.mpr ⟨Disjoint.mono inf_le_right le_rfl b.symm,
      Disjoint.mono inf_le_left le_rfl k⟩
  have s : Disjoint (u.may z) (v.may x) := disjoint_iff.mpr (d.eq_bot_of_le t)
  exact without.mpr ((u.slide _ _).mpr s.symm).eq_bot

theorem Cross.permutes (m : Cross u v) : Permutes u v := by
  intro x
  rw [m.both,m.symm.both,sup_comm]

theorem Cross.binary (m : Cross u v) (a : u.Binary) (b : v.Binary) :
    m.permutes.joint.Binary := by
  rw [← Loss.binary,monotone_two]
  intro x y k
  change u.may (v.may x) ⊓ u.may (v.may y) ≤ x ⊔ y
  rw [m.both,m.both,inf_sup_left,inf_sup_right,inf_sup_right]
  exact sup_le (sup_le (monotone_two.mp (Loss.binary.mpr a) _ _ k) (m.symm _ _ k))
    (sup_le (m _ _ k) (monotone_two.mp (Loss.binary.mpr b) _ _ k))

theorem upper_binary (a : u.Binary) (b : v.Binary) :
    SameWhereMoved u v ↔ ∃ w : Loss B, w.Binary ∧ u ≤ w ∧ v ≤ w := by
  constructor
  · intro m
    have t := m.cross a b
    exact ⟨_,t.binary a b,t.permutes.least.mp le_rfl⟩
  rintro ⟨w,g,p,q⟩ x i j
  exact (same_image p g i).trans (same_image q g j).symm

#print axioms transferred
#print axioms SameWhereMoved.cross
#print axioms Cross.both
#print axioms Cross.permutes
#print axioms Cross.binary
#print axioms upper_binary

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
