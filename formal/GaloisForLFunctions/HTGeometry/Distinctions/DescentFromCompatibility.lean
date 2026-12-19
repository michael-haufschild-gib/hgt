import GaloisForLFunctions.HTGeometry.Distinctions.ExactDescent

/-!
# How much of the original logic survives in compatibility?

An incomplete logic has enough disjoint parts for
reconstruction of the completed regions. Under universal
gluing the only further check is equality of thresholds.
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

open Readings.Incidence.Unions

open Cardinal

variable {κ μ : Cardinal.{v}}

variable {C : Type v} [BooleanAlgebra C] {e : B ≃o C}
  {i : DedekindCut B ≃o DedekindCut C}

theorem FirstGap.rich (g : FirstGap B κ) : Profiles.Rich B := by
  have n : ¬SmallSide κ (⊤ : B) :=
    fun l => (first_gap.mpr ⟨κ,g⟩) (l.complete g.1)
  obtain ⟨q,l⟩ := room (I := ULift.{v} (Fin 5)) n
    ((lt_aleph0_iff_finite.mpr inferInstance).le.trans g.infinite)
  let r (j : Fin 5) := q (ULift.up j)
  have a (j) : r j ≠ ⊥ := (l.1 _).1
  have t {j k} (h : j ≠ k) : Disjoint (r j) (r k) :=
    l.2 (fun e => h (congrArg ULift.down e))
  have w {j k} (h : j ≠ k) : Wide (r j ⊔ r k) :=
    Profiles.divisible.mpr ⟨_,_,a _,a _,t h,rfl⟩
  exact Profiles.five_parts.mpr ⟨r 0 ⊔ r 1,r 2 ⊔ r 3,r 4,w (by decide),w (by decide),a _,
    ((t (by decide)).sup_right (t (by decide))).sup_left
      ((t (by decide)).sup_right (t (by decide))),
    (t (by decide)).sup_left (t (by decide)),(t (by decide)).sup_left (t (by decide))⟩

theorem recover_by_size (h : Helly B) (g : FirstGap B κ)
    (k : Helly C) (t : FirstGap C μ) {f : Loss B ≃ Loss C} (b : Symmetry f) :
    (∃! e : B ≃o C, Acts f (extendIso e)) ↔ κ = μ := by
  refine ⟨fun ⟨e,_,_⟩ => g.invariant t e,fun u => ?_⟩
  obtain ⟨i,m,w⟩ := b.completion g.rich
  obtain ⟨e,r,y⟩ := (exact_descent h g k t i).mpr u
  have z := (extension_unique e).unique (extends_original e) r
  refine ⟨e,(show Acts f (extendIso e) from z.symm ▸ m),fun j a => y j ?_⟩
  rw [← w _ a]
  exact extends_original j

#print axioms FirstGap.rich
#print axioms recover_by_size

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
