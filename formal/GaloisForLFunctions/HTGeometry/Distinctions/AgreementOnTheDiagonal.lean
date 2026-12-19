import GaloisForLFunctions.HTGeometry.Distinctions.CommutingAssignments

/-!
# Agreement where both motions displace a region

Two partial assignments agree on every common self-mark
exactly when their reversals agree on every region disjoint
from both its images, including a region with no room left.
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

def Agree {X : Type*} {H : Set (Set X)} (t s : X ≃ H) :=
  ∀ i ∈ diagonal t, i ∈ diagonal s → t i = s i

theorem overlaps : Agree (assign f₁) (assign f₂) ↔
    ∀ x, Mark f₁ x → Mark f₂ x → f₁ x = f₂ x := by
  constructor
  · intro k x m n
    have d : itemOf m = itemOf n := rfl
    have e := entry_eq.mp (k _ (diagonal_mem m) (d.symm ▸ diagonal_mem n))
    change f₁ xᶜᶜ = f₂ xᶜᶜ at e
    rwa [compl_compl] at e
  exact fun k _ a b => entry_eq.mpr (k _ (self_incidence.mp a) (self_incidence.mp b))

theorem common_piece (h : Ample B) (p : x ≠ ⊥)
    (a : Disjoint x (f₁ x)) (b : Disjoint x (f₂ x)) :
    ∃ y ≤ x, Mark f₁ y ∧ Mark f₂ y := by
  by_cases k : IsAtom x
  · exact ⟨x,le_rfl,(atom_mark h k).mpr fun t => p (a.eq_bot_of_le t.ge),
      (atom_mark h k).mpr fun t => p (b.eq_bot_of_le t.ge)⟩
  obtain ⟨u,v,c,d,r,t⟩ := Profiles.divisible.mp (show Wide x from ⟨p,k⟩)
  have l : u < x := lt_of_le_of_ne (le_sup_left.trans t.le)
    (fun e => d (r.symm.eq_bot_of_le (le_sup_right.trans (t.le.trans e.ge))))
  have j : xᶜ < uᶜ := compl_lt_compl_iff_lt.mpr l
  exact ⟨_,l.le,⟨c,lt_of_le_of_lt ((f₁.monotone l.le).trans a.le_compl_left) j⟩,
    c,lt_of_le_of_lt ((f₂.monotone l.le).trans b.le_compl_left) j⟩

theorem image_le (h : Ample B) (k : Agree (assign f₁) (assign f₂))
    (a : Disjoint x (f₁ x)) (b : Disjoint x (f₂ x)) : f₁ x ≤ f₂ x := by
  by_contra n
  let z := x ⊓ f₁.symm (f₂ x)ᶜ
  have w : f₁ z = f₁ x ⊓ (f₂ x)ᶜ := by unfold z; rw [f₁.map_inf,f₁.apply_symm_apply]
  have r : z ≠ ⊥ := fun g => n (without.mpr (w.symm.trans ((congrArg f₁ g).trans f₁.map_bot)))
  have c : z ≤ x := inf_le_left
  obtain ⟨y,d,p,q⟩ := common_piece h r
    (Disjoint.mono c (f₁.monotone c) a) (Disjoint.mono c (f₂.monotone c) b)
  have t := f₁.monotone d
  rw [w,overlaps.mp k y p q] at t
  exact q.image.1 (le_bot_iff.mp
    ((le_inf (f₂.monotone (d.trans c)) (t.trans inf_le_right)).trans inf_compl_eq_bot.le))

def SameWhereMoved (u v : Loss B) := ∀ x, Disjoint x (u.turn x) →
  Disjoint x (v.turn x) → u.turn x = v.turn x

theorem SameWhereMoved.symm (m : SameWhereMoved u v) : SameWhereMoved v u :=
  fun x k l => (m x l k).symm

theorem agreement (h : Ample B) (a : Acts t u) (b : Acts t' v) :
    Agree t t' ↔ SameWhereMoved u v := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  refine ⟨fun k x l m => ?_,fun e => overlaps.mpr fun x g r => e x g.disjoint r.disjoint⟩
  have j : Agree (assign q.orderIso) (assign p.orderIso) :=
    fun i r s => (k i s r).symm
  exact le_antisymm (image_le h k l m) (image_le h j m l)

#print axioms overlaps
#print axioms common_piece
#print axioms image_le
#print axioms SameWhereMoved.symm
#print axioms agreement

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
