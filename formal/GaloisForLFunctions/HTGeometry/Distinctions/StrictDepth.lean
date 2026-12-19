import GaloisForLFunctions.HTGeometry.Distinctions.CertifyingOneSet
import GaloisForLFunctions.HTGeometry.Distinctions.RegionalReadings
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Embedding

/-!
# Comparing strict levels of recovery

A family succeeds through one depth and fails at the
next. Repeating observations and changing answer labels
are immaterial. A single sufficient member excludes all
strict levels.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

def Breaks (n : ℕ) (F : ∀ i, X → V i) (g : X → Z) :=
  Depth n F g ∧ ¬ Depth (n+1) F g

def Occurs (n : ℕ) (g : X → Z) (I : Type*) :=
  ∃ W : I → X → Set X, Breaks n W g

theorem Breaks.no_global (h : Breaks n F g) : ¬ Global F g :=
  fun t => h.2 (t.every _)

theorem Breaks.below_three (h : Breaks n F g) : n < 3 :=
  lt_of_not_ge fun l => h.no_global (third.mp (earlier h.1 l))

theorem Breaks.collision (h : Breaks n F g) (i : I) :
    ∃ x y, g x ≠ g y ∧ F i x = F i y :=
  by_contra fun t => h.no_global ⟨i,fun x y p => by_contra fun r => t ⟨x,y,r,p⟩⟩

theorem Breaks.two [Nonempty I] (h : Breaks n F g) : Nontrivial I := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨x,y,t,a⟩ := h.collision i
  have z := base.mp (earlier h.1 (Nat.zero_le _))
  exact ⟨i,by_contra fun r => t (z x y fun j => by
    have e : i = j := by_contra fun b => r ⟨j,b⟩
    subst j
    exact a)⟩

theorem depth_of_same {W : I → Type*} {G : ∀ i, X → W i}
    (t : ∀ i, SameInformation (F i) (G i)) : Depth n F g ↔ Depth n G g := by
  induction n generalizing X V W Z with
  | zero =>
    exact ⟨fun h x y m => h x y fun i => (t i x y).mpr (m i),
      fun h x y m => h x y fun i => (t i x y).mp (m i)⟩
  | succ n ih =>
    rw [step,step]
    apply ih
    intro i A B
    change reportSet (F i) A = reportSet (F i) B ↔
      reportSet (G i) A = reportSet (G i) B
    rw [report_eq,report_eq,information.mpr (t i)]

theorem Breaks.occurs (h : Breaks n F g) : Occurs n g I := by
  let G (i) := observation (read (F i))
  have t (i) : SameInformation (G i) (F i) := information.mp (read_all _)
  exact ⟨G,(depth_of_same t).mpr h.1,mt (depth_of_same t).mp h.2⟩

theorem repeat_depth {r : J → I} (l : Function.Surjective r) :
    Depth n (fun j => F (r j)) g ↔ Depth n F g := by
  induction n generalizing X V Z with
  | zero =>
    refine ⟨fun h x y b => h x y (fun j => b (r j)),fun h x y b => h x y ?_⟩
    intro i
    obtain ⟨j,rfl⟩ := l i
    exact b j
  | succ n ih => exact ih (F := images F) (g := reportSet g)

theorem Occurs.more [Nonempty I] (h : Occurs n g I) (e : I ↪ J) : Occurs n g J := by
  obtain ⟨r,t⟩ := e.injective.hasLeftInverse
  obtain ⟨W,a,b⟩ := h
  exact ⟨fun j => W (r j),(repeat_depth t.surjective).mpr a,mt (repeat_depth t.surjective).mp b⟩

#print axioms Breaks.no_global
#print axioms Breaks.below_three
#print axioms Breaks.collision
#print axioms Breaks.two
#print axioms depth_of_same
#print axioms Breaks.occurs
#print axioms repeat_depth
#print axioms Occurs.more

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
