import GaloisForLFunctions.HTGeometry.Distinctions.LocalDescent

/-!
# The lower endpoint is always locally expressible

A retained region either lies inside every allowed radius,
where the least observation is exact, or meets the prescribed
part of some original centre.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

theorem touching_original (t : distance (lift u) b ≤ R) (k : b.Keeps P) (n : ¬ P ≤ R) :
    ∃ d, LocalPart b d ∧ principal d ≤ P := by
  let T := (lift u).must R
  have h : distance (lift u) b ≤ T := tighten.mpr t
  have l : (lift u).Keeps T := (lift u).keeps_must _
  have y : b.Keeps (P ⊓ Tᶜ) := k.meet (common_kept h l).neg
  have e : P ⊓ Tᶜ ≠ ⊥ := fun v => n
    ((disjoint_compl_right_iff.mp (disjoint_iff.mpr v)).trans ((lift u).below _))
  have z (x : B) (w : principal x ≤ P ⊓ Tᶜ) : Realized (b.may (principal x)) := by
    rw [← on_region h l (w.trans inf_le_right)]
    exact returns_lift u x
  obtain ⟨d,m,r⟩ := local_part y e z
  exact ⟨d,m,r.trans inf_le_left⟩

theorem least_local (t : ∀ j, distance (lift (f j)) a ≤ g j) :
    Local (least a (⨅ j, g j)) := by
  let R := ⨅ j, g j
  have y := least_inside a R
  intro P k n
  by_cases w : P ≤ R
  · have e := k.ge.mpr w
    rw [← inner y] at e
    apply local_part k n
    intro x m
    exact ⟨x,(least_exact a R _ (m.trans e)).eq⟩
  have l : ∃ j, ¬ P ≤ g j := by_contra fun h => w (le_iInf fun j => by_contra fun u => h ⟨j,u⟩)
  obtain ⟨j,p⟩ := l
  exact touching_original ((intersection_ball t).mpr y j) k p

theorem least_original (c : Crossing B) (t : ∀ j, distance (lift (f j)) a ≤ g j) :
    Returns (least a (⨅ j, g j)) :=
  local_returns (least_local t) c

#print axioms touching_original
#print axioms least_local
#print axioms least_original

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
