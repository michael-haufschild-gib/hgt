import GaloisForLFunctions.HTGeometry.Distinctions.Diagonals

/-!
# Witnessing disagreement between two motions

If two order involutions disagree, some nonzero region has
disjoint images under them. Provided the diagonal readings
agree, it can be chosen marked by both, so the region and
its two images are pairwise disjoint.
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

theorem small_mark (h : Ample B) (n : x ≠ ⊥) (d : Disjoint x (l x)) :
    ∃ p ≤ x, Mark l p := by
  rcases eq_or_lt_of_le d.le_compl_left with e|t
  · have w : Wide x := ⟨n,fun i => (h.other i).2
      (e ▸ (l.isAtom_iff x).mpr i)⟩
    obtain ⟨p,q,b,c,f,j⟩ := Profiles.divisible.mp w
    have k : p < x := lt_of_le_of_ne (le_sup_left.trans j.le)
      (fun m => c (f.symm.eq_bot_of_le (le_sup_right.trans (j.le.trans m.ge))))
    exact ⟨_,k.le,b,lt_of_lt_of_le (l.lt_iff_lt.mpr k) (e.le.trans (compl_le_compl k.le))⟩
  exact ⟨_,le_rfl,n,t⟩

theorem moved_part (h : Ample B) (a : Function.Involutive l) (t : l x ≠ x) :
    ∃ p ≤ x, Mark l p := by
  have n : x ⊓ (l x)ᶜ ≠ ⊥ := by
    intro e
    have k := without.mpr e
    have j := l.monotone k
    rw [a x] at j
    exact t (le_antisymm j k)
  have d : Disjoint (x ⊓ (l x)ᶜ) (l (x ⊓ (l x)ᶜ)) :=
    Disjoint.mono inf_le_right (l.monotone inf_le_left) disjoint_compl_left
  obtain ⟨p,i,j⟩ := small_mark h n d
  exact ⟨p,i.trans inf_le_left,j⟩

theorem different_images (e : f₁ ≠ f₂) :
    ∃ p, p ≠ ⊥ ∧ Disjoint (f₁ p) (f₂ p) := by
  have k {g l : B ≃o B} {x : B} (t : ¬ g x ≤ l x) :
      ∃ p, p ≠ ⊥ ∧ Disjoint (g p) (l p) := by
    let p := x ⊓ g.symm (l x)ᶜ
    have a : g p = g x ⊓ (l x)ᶜ := by unfold p; rw [g.map_inf,g.apply_symm_apply]
    have n : p ≠ ⊥ := fun s => t (without.mpr (a.symm.trans ((congrArg g s).trans g.map_bot)))
    refine ⟨p,n,?_⟩
    rw [a]
    exact Disjoint.mono inf_le_right (l.monotone inf_le_left) disjoint_compl_left
  by_contra n
  exact e (OrderIso.ext (funext fun x => le_antisymm
    (by_contra fun i => n (k i)) (by_contra fun j => by
      obtain ⟨p,h,d⟩ := k j
      exact n ⟨p,h,d.symm⟩)))

def Fork (f₁ f₂ : B ≃o B) (x : B) :=
  Mark f₁ x ∧ Mark f₂ x ∧ Disjoint (f₁ x) (f₂ x)

theorem Fork.symm (k : Fork f₁ f₂ x) : Fork f₂ f₁ x :=
  ⟨k.2.1,k.1,k.2.2.symm⟩

theorem Fork.down (k : Fork f₁ f₂ x) (n : y ≠ ⊥) (l : y ≤ x) : Fork f₁ f₂ y :=
  ⟨k.1.down n l,k.2.1.down n l,Disjoint.mono (f₁.monotone l) (f₂.monotone l) k.2.2⟩

theorem witness (h : Ample B) (a : Function.Involutive f₁) (b : Function.Involutive f₂)
    (m : ∀ z, Mark f₁ z ↔ Mark f₂ z) (e : f₁ ≠ f₂) : ∃ p, Fork f₁ f₂ p := by
  obtain ⟨p,n,d⟩ := different_images e
  have t : ∃ q ≤ p, Mark f₁ q := by
    by_cases i : f₁ p = p
    · have j : f₂ p ≠ p := fun l => n ((show Disjoint p p by rwa [i,l] at d).eq_bot_of_le le_rfl)
      obtain ⟨q,k,v⟩ := moved_part h b j
      exact ⟨q,k,(m _).mpr v⟩
    exact moved_part h a i
  obtain ⟨q,l,r⟩ := t
  exact ⟨_,r,(m _).mp r,Disjoint.mono (f₁.monotone l) (f₂.monotone l) d⟩

#print axioms small_mark
#print axioms moved_part
#print axioms different_images
#print axioms Fork.down
#print axioms witness

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
