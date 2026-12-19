import GaloisForLFunctions.HTGeometry.Distinctions.ThreeStates

/-!
# A sharp obstruction on four states

Three binary readings separate a path of four points by its
successive cuts. The end readings admit resets individually.
One forces the image into the left half, the other into the
right half. No two choices commute.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

namespace FourStates

inductive Point | a | b | c | d
open Point

def u : Point → Point
  | a => a
  | _ => b

def v : Point → Point
  | d => d
  | _ => c

def side : Point → Bool
  | a | b => false
  | c | d => true

abbrev A := Setoid.ker u
abbrev B := Setoid.ker v
abbrev C := Setoid.ker side

def H : Set (Setoid Point) := {A,B,C}

theorem lift_u : Lift H A u := by
  refine ⟨⟨?_,included H (Or.inl rfl),?_⟩,rfl⟩
  · rintro K (rfl|rfl|rfl) x y h
    · exact Setoid.ker_def.mpr (congrArg u (Setoid.ker_def.mp h))
    · cases x <;> cases y <;> rfl
    cases x <;> cases y <;> rfl
  intro x; cases x <;> rfl

theorem lift_v : Lift H B v := by
  refine ⟨⟨?_,included H (Or.inr (Or.inl rfl)),?_⟩,rfl⟩
  · rintro K (rfl|rfl|rfl) x y h
    · cases x <;> cases y <;> rfl
    · exact Setoid.ker_def.mpr (congrArg v (Setoid.ker_def.mp h))
    cases x <;> cases y <;> rfl
  intro x; cases x <;> rfl

theorem left {f : Point → Point} (p : Lift H A f) (x) : side (f x) = false := by
  have t : u (f a) = a := p.agrees a
  have e : f a = a := by cases w : f a <;> rw [w] at t <;> first | rfl | contradiction
  have r : side (f b) = side (f a) := p.1.1 C (Or.inr (Or.inr rfl)) (x := b) (y := a) rfl
  rw [e] at r
  have k (y) (m : A y b) : f y = f b := Setoid.ker_def.mp (by rwa [p.2])
  cases x with
  | a => rw [e]; rfl
  | b => exact r
  | c => rw [k c rfl]; exact r
  | d => rw [k d rfl]; exact r

theorem right {g : Point → Point} (p : Lift H B g) (x) : side (g x) = true := by
  have t : v (g d) = d := p.agrees d
  have e : g d = d := by cases w : g d <;> rw [w] at t <;> first | rfl | contradiction
  have r : side (g c) = side (g d) := p.1.1 C (Or.inr (Or.inr rfl)) (x := c) (y := d) rfl
  rw [e] at r
  have k (y) (m : B y c) : g y = g c := Setoid.ker_def.mp (by rwa [p.2])
  cases x with
  | a => rw [k a rfl]; exact r
  | b => rw [k b rfl]; exact r
  | c => exact r
  | d => rw [e]; rfl

theorem conflict {f g : Point → Point} (p : Lift H A f) (q : Lift H B g) :
    ¬Commute f g := by
  intro v
  have h := left p (g a)
  rw [v a,right q] at h
  contradiction

theorem failure : Splits H A ∧ Splits H B ∧ ¬∃ F, Family H {A,B} F :=
  ⟨⟨u,lift_u⟩,⟨v,lift_v⟩,fun ⟨_,p⟩ => conflict (p.1 A (Or.inl rfl))
    (p.1 B (Or.inr rfl)) (p.2 _ (Or.inl rfl) _ (Or.inr rfl))⟩

theorem missing_refinement : ¬Splits H (A ⊓ B) := by
  rintro ⟨w,p,m⟩
  have r : Lift H (A ⊓ B) w := ⟨p,m⟩
  have a := r.comp lift_u
  have b := r.comp lift_v
  rw [sup_eq_right.mpr inf_le_left] at a
  rw [sup_eq_right.mpr inf_le_right] at b
  exact conflict a b (a.overlap b r (fun _ => p.2.2 _) (fun _ => p.2.2 _))

end FourStates

#print axioms FourStates.lift_u
#print axioms FourStates.lift_v
#print axioms FourStates.conflict
#print axioms FourStates.failure
#print axioms FourStates.missing_refinement

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
