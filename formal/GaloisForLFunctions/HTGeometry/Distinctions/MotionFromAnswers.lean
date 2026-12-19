import GaloisForLFunctions.HTGeometry.Distinctions.WhenLogicIsVisible
import GaloisForLFunctions.HTGeometry.Distinctions.ForcedReversal

/-!
# Recovering motion solely from answer equalities

Inside an answer class take the greatest label in the recovered
order. Labels greatest in their own classes are retained. They
also determine the lower answer, and the two bounds determine
a unique motion. None of these predicates uses operations on
the labels.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

def Upper {X : Type*} (A : Set (Setoid X)) (R : Setoid X) (x m : X) :=
  R x m ∧ ∀ z, R x z → Entails A z m

def Lower {X : Type*} (A : Set (Setoid X)) (R : Setoid X) (x m : X) :=
  Upper A R m m ∧ Entails A m x ∧
    ∀ z, Upper A R z z → Entails A z x → Entails A z m

def Reverse {X : Type*} (A : Set (Setoid X)) (R : Setoid X) (x y : X) :=
  ∃ l m, Lower A R x l ∧ Upper A R x m ∧
    (∀ t, Entails A t l ↔ Entails A t y ∧ Entails A t x) ∧
    (∀ t, Entails A m t ↔ Entails A y t ∧ Entails A x t)

theorem upper_iff (h : Ample B) (k : regional S) :
    Upper (answers '' S) (answers u) x y ↔ u.may x = y := by
  constructor
  · rintro ⟨t,b⟩
    exact le_antisymm ((implication h k).mp (b _ (same_upper _ _)))
      ((u.above y).trans (collision.mp t).ge)
  rintro rfl
  exact ⟨same_upper _ _,fun z t => (implication h k).mpr
    ((u.above _).trans (collision.mp t).ge)⟩

theorem lower_iff (h : Ample B) (k : regional S) :
    Lower (answers '' S) (answers u) x y ↔ u.must x = y := by
  simp only [Lower,upper_iff h k,implication h k]
  constructor
  · rintro ⟨a,l,t⟩
    exact le_antisymm (t _ (u.keeps_must x) (u.below x)) (Keeps.ge a |>.mpr l)
  rintro rfl
  exact ⟨u.keeps_must x,u.below x,fun _ p => (Keeps.ge p).mpr⟩

theorem reverse_iff (h : Ample B) (k : regional S) :
    Reverse (answers '' S) (answers u) x y ↔ u.turn x = y := by
  simp only [Reverse,lower_iff h k,upper_iff h k,implication h k,← le_inf_iff,← sup_le_iff]
  rw [unique_turn]
  constructor
  · rintro ⟨_,_,rfl,rfl,a,b⟩
    exact ⟨le_antisymm ((a _).mpr le_rfl) ((a _).mp le_rfl),
      le_antisymm ((b _).mp le_rfl) ((b _).mpr le_rfl)⟩
  rintro ⟨e,f⟩
  exact ⟨_,_,rfl,rfl,fun _ => by rw [e],fun _ => by rw [f]⟩

theorem single_motion (h : Ample B) (k : regional S) (t : R ∈ answers '' S) (x : B) :
    ∃! y, Reverse (answers '' S) R x y := by
  obtain ⟨u,_,rfl⟩ := t
  exact ⟨_,(reverse_iff h k).mpr rfl,fun _ c => ((reverse_iff h k).mp c).symm⟩

theorem reversible (h : Ample B) (k : regional S) (t : R ∈ answers '' S) :
    Reverse (answers '' S) R x y ↔ Reverse (answers '' S) R y x := by
  obtain ⟨u,_,rfl⟩ := t
  rw [reverse_iff h k,reverse_iff h k]
  exact ⟨by rintro rfl; exact u.reversal x,by rintro rfl; exact u.reversal y⟩

#print axioms upper_iff
#print axioms lower_iff
#print axioms reverse_iff
#print axioms single_motion
#print axioms reversible

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
