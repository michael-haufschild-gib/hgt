import GaloisForLFunctions.HTGeometry.Distinctions.RawProfiles

/-!
# Copying and exchanging have the same support

A copy reads one existing question in place of another. An
exchange acts in both directions. Their identical movement
sets explain why distinguishing these two actions is essential.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

def Symmetric (a : Q → Set X) := ∀ i j, Valid a (swap i j)

def NoCopy (a : Q → Set X) := ∀ i j, i ≠ j → ¬ Valid a (send i j)

def Elementary (a : Q → Set X) (f : X → X) :=
  ∃ i j, i ≠ j ∧ Code a f (swap i j)

def Pure (a : Q → Set X) := Symmetric a ∧ ∀ f, FirstMove (Set.range a) f ↔ Elementary a f

theorem swap_ne (d : i ≠ j) : (swap i j : Q → Q) ≠ id :=
  fun e => d ((congrFun e i).symm.trans (swap_apply_left _ _))

theorem swap_fixed :
    swap i j l = l ↔ i = j ∨ (l ≠ i ∧ l ≠ j) := by
  rw [swap_apply_def]
  split_ifs <;> grind

theorem Code.swap_motion (h : Reduced a) (k : Code a f (swap i j)) :
    moved f = split a i j := by
  have u := k.inside i
  rw [swap_apply_left] at u
  refine Set.Subset.antisymm (fun x n => by_contra fun z => n (h.2 ?_)) u
  have e : i ∈ row a x ↔ j ∈ row a x := not_not.mp z
  apply Set.ext
  intro q
  rw [k.rows x q,swap_apply_def]
  split_ifs with b c
  · rw [b]; exact e.symm
  · rw [c]; exact e
  rfl

theorem Code.copy_motion (h : Reduced a) (k : Code a f (send i j)) :
    moved f = split a i j := by
  have u := k.inside i
  rw [sends] at u
  refine Set.Subset.antisymm (fun x n => by_contra fun z => n (h.2 ?_)) u
  have e : i ∈ row a x ↔ j ∈ row a x := not_not.mp z
  apply Set.ext
  intro q
  rw [k.rows x q,send]
  split
  · rename_i b
    rw [b]
    exact e.symm
  rfl

theorem Code.twice (h : Reduced a) (k : Code a f (swap i j)) :
    Function.Involutive f := by
  have e : f ∘ f = id := (k.comp k).unique h (by
    have l : (swap i j : Q → Q) ∘ swap i j = id := funext (swap_apply_self _ _)
    rw [l]
    exact unit _)
  exact fun x => congrFun e x

theorem identical (r : FirstMove H f) (m : Admissible H g) (e : moved f = moved g) :
    FirstMove H g := by
  refine ⟨m,fun t => r.2.1 (funext fun x => by_contra fun n => e.le n (congrFun t x)),?_⟩
  rw [← e]
  exact r.2.2

theorem Pure.no_copy (d : Reduced a) (h : Pure a) : NoCopy a := by
  intro i j n p
  obtain ⟨f,k⟩ := valid.mp (h.1 i j)
  obtain ⟨g,l⟩ := valid.mp p
  have t := identical ((h.2 _).mpr ⟨_,_,n,k⟩) l.admissible
    ((k.swap_motion d).trans (l.copy_motion d).symm)
  obtain ⟨r,s,_,m⟩ := (h.2 g).mp t
  have b := l.faithful d m
  have c : send i j i = send i j j := (sends _ _).trans (unchanged n.symm j).symm
  rw [b] at c
  exact n ((swap _ _).injective c)

#print axioms swap_fixed
#print axioms Code.swap_motion
#print axioms Code.copy_motion
#print axioms Code.twice
#print axioms identical
#print axioms Pure.no_copy

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
