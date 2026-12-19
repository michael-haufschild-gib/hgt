import GaloisForLFunctions.HTGeometry.Distinctions.UniqueMatching

/-!
# Symmetric assignments and implication-preserving reversals

Every order involution produces a symmetric assignment,
and the assignment determines the involution. This gives
all symmetric assignments from the binary losses.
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

def relabel (f : B ≃o C) (i : Item B) : Item C :=
  ⟨_,(map_wide f).mpr i.property.1,
    fun a => i.property.2 (f.injective (a.trans f.map_top.symm))⟩

def rename (f : B ≃o C) : Item B ≃ Item C where
  toFun := relabel f
  invFun := relabel f.symm
  left_inv i := Subtype.ext (f.symm_apply_apply i.val)
  right_inv i := Subtype.ext (f.apply_symm_apply i.val)

theorem extends_rename (f : B ≃o C) : Extends (rename f) f := fun _ => rfl

def assign (l : B ≃o B) := (rename l).trans (matching B).toEquiv

theorem perm_assign (l : B ≃o B) : perm (assign l) = rename l :=
  Equiv.ext fun i => (matching B).symm_apply_apply (rename l i)

theorem extension (l : B ≃o B) : Extends (perm (assign l)) l := by
  rw [perm_assign]
  exact extends_rename _

theorem assigned (m : Extends (perm t) l) : t = assign l := by
  apply perm_injective
  rw [perm_assign]
  exact Equiv.ext fun i => Subtype.ext (m i).symm

theorem assign_injective (h : Ample B) : Function.Injective (assign (B := B)) := by
  intro a b k
  have t := extension a
  rw [k] at t
  exact unique h t (extension b)

theorem assigns (h : Function.Involutive l) : Symmetric (assign l) := by
  apply (symmetry (extension l)).mpr
  rw [perm_assign]
  exact fun i => Subtype.ext (h i.val)

def Acts (t : Item B ≃ family B) (u : Loss B) :=
  ∃ h : u.Binary, t = assign h.orderIso

theorem Acts.symmetric (h : Acts t u) : Symmetric t := by
  obtain ⟨k,rfl⟩ := h
  exact assigns (show Function.Involutive k.orderIso from u.reversal)

theorem Acts.unique (a : Ample B) (k : Acts t u) (m : Acts t v) : u = v := by
  obtain ⟨b,rfl⟩ := k
  obtain ⟨c,l⟩ := m
  have e := assign_injective a l
  exact turn_injective (funext fun x => congrArg (fun f : B ≃o B => f x) e)

theorem observation (h : Ample B) :
    Symmetric t ↔ ∃! u, Acts t u := by
  constructor
  · intro a
    obtain ⟨l,⟨m,k⟩,_⟩ := (classification h).mp a
    obtain ⟨u,d,_⟩ := (order_involution l).mp k
    have b := binary.mp (show Monotone u.turn from d.symm ▸ l.monotone)
    have e : b.orderIso = l := OrderIso.ext d
    have g : Acts t u := ⟨b,by rw [e]; exact assigned m⟩
    exact ⟨_,g,fun _ q => q.unique h g⟩
  rintro ⟨u,a,_⟩
  exact a.symmetric

#print axioms extends_rename
#print axioms perm_assign
#print axioms assigned
#print axioms assign_injective
#print axioms assigns
#print axioms Acts.symmetric
#print axioms Acts.unique
#print axioms observation

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
