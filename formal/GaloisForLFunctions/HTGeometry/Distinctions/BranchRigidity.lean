import GaloisForLFunctions.HTGeometry.Distinctions.Indispensable
import GaloisForLFunctions.HTGeometry.Distinctions.FiniteDifferences

/-!
# Rigidity at minimum branching size

A minimum population admits no hidden refinements of a reading.
Every place has exactly two raw answers. Agreement at that place
is equivalent to belonging to the same side of its coordinate cut.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

open Observations
variable {I X : Type*} {F : I → Setoid X} {A : Set I} {o x y : X}
  {P : Set X} {D : Set A}
variable {U V : Set X}

namespace Branches
variable (b : Branches F A U)
include b

theorem step_of_unique (inj : Function.Injective (fun y : U => pattern F A o y.val))
    (a : x ∈ U) (i : A) :
    ∃ y ∈ U, y ∈ block F (A \ {i.val}) x ∧
      pattern F A o y = toggle {i} (pattern F A o x) := by
  obtain ⟨y,d,t,v⟩ := b x a i
  refine ⟨y,d,t,((two_lifts i _ _).mp (same_remaining i t o)).resolve_left ?_⟩
  intro e
  have eq := congrArg Subtype.val (@inj ⟨y,d⟩ ⟨x,a⟩ e)
  exact v (by change y = x at eq; rw [eq])

theorem along (inj : Function.Injective (fun y : U => pattern F A o y.val))
    (a : x ∈ U) {i : A} (d : D.Finite) (m : i ∉ D) :
    ∃ z ∈ U, F i.val x z ∧ pattern F A o z = toggle D (pattern F A o x) := by
  induction D,d using Set.Finite.induction_on with
  | empty => exact ⟨x,a,(F _).refl _,(zero_toggle _).symm⟩
  | @insert j D n _ ih =>
    obtain ⟨y,k,r,w⟩ := ih (fun t => m (.inr t))
    obtain ⟨z,p,q,t⟩ := b.step_of_unique inj k j
    refine ⟨z,p,(F _).trans r (q _ ⟨i.property,fun e => m (.inl (Subtype.ext e))⟩),?_⟩
    rw [t,w,insert_toggle n,toggle_assoc]

theorem rigid (p : o ∈ U) (u : U.Finite) (size : U.ncard = 2 ^ Nat.card A)
    (a : x ∈ U) (c : y ∈ U) (i : A) :
    F i.val x y ↔ (i ∈ pattern F A o x ↔ i ∈ pattern F A o y) := by
  haveI : Finite A := b.finite p u
  have inj := ((b.sharp p u).mp size).1
  refine ⟨fun h => not_congr ⟨fun t => (F _).trans t h,
    fun t => (F _).trans t ((F _).symm h)⟩,fun h => ?_⟩
  let V := toggle (pattern F A o y) (pattern F A o x)
  obtain ⟨z,g,w,r⟩ := b.along inj a (Set.toFinite V) (show i ∉ V from fun k => k h.symm)
  unfold V at r
  rw [return_diff] at r
  have j : z = y := congrArg Subtype.val (@inj ⟨z,g⟩ ⟨y,c⟩ r)
  exact j ▸ w

/-- Equality holds exactly when joint answers separate the histories
and none of the readings has more than two values on the population. -/
theorem equality (p : o ∈ U) (u : U.Finite) :
    U.ncard = 2 ^ Nat.card A ↔
      (∀ x ∈ U, ∀ y ∈ U, y ∈ block F A x → x = y) ∧
      (∀ i : A, Narrow (Setoid.comap (Subtype.val : U → X) (F i.val))) := by
  haveI : Finite A := b.finite p u
  constructor
  · intro size
    have inj := ((b.sharp p u).mp size).1
    constructor
    · intro x a y c k
      exact congrArg Subtype.val (@inj ⟨x,a⟩ ⟨y,c⟩
        (Set.ext fun i => (b.rigid p u size a c i).mp (k _ i.property)))
    intro i x y z
    change F i.val x.val y.val ∨ F i.val y.val z.val ∨ F i.val x.val z.val
    rw [b.rigid p u size x.property y.property,b.rigid p u size y.property z.property,
      b.rigid p u size x.property z.property]
    tauto
  rintro ⟨s,h⟩
  refine (b.sharp p u).mpr ⟨fun x y e =>
    Subtype.ext (s _ x.property _ y.property ?_),b.onto p⟩
  intro i v
  have k := Maps.narrow_triangle (h ⟨i,v⟩) ⟨o,p⟩ x y
  exact k.mpr (not_iff_not.mp (Set.ext_iff.mp e ⟨i,v⟩))

end Branches

#print axioms Branches.step_of_unique
#print axioms Branches.along
#print axioms Branches.rigid
#print axioms Branches.equality

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
