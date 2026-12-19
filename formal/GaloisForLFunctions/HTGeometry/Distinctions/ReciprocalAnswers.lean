import GaloisForLFunctions.HTGeometry.Distinctions.AnonymousAnswers
import GaloisForLFunctions.HTGeometry.Distinctions.RepresentableSupports

/-!
# Reciprocity of an unlabelled partition of statements

A class avoids a statement when every one of its members
is disjoint from that statement. This avoidance relation
is symmetric for every table of upper answers. An arbitrary
class has a supremum in the order completion.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

def block (R : Setoid B) (x : B) := {z | R x z}

def Avoids (R : Setoid B) (x y : B) := ∀ z, R x z → Disjoint z y

def Reciprocal (R : Setoid B) := ∀ x y, Avoids R x y ↔ Avoids R y x

def Exhaustive (R : Setoid B) :=
  ∀ x y, (∀ z, Avoids R x z ↔ Avoids R y z) → R x y

def Supported (R : Setoid B) := ∀ x, ∃ y, IsLUB (block R x) y

def Peaks (R : Setoid B) := ∀ x, ∃ y, IsGreatest (block R x) y

theorem avoid_answers : Avoids (answers u) x y ↔ Disjoint (u.may x) y :=
  ⟨fun h => h _ (same_upper u x),fun h _ m =>
    Disjoint.mono ((u.above _).trans (collision.mp m).ge) le_rfl h⟩

theorem reciprocal_answers (u : Loss B) : Reciprocal (answers u) := by
  intro x y
  rw [avoid_answers,avoid_answers,slide,disjoint_comm]

theorem answer_peaks (u : Loss B) : Peaks (answers u) := fun x =>
  ⟨_,same_upper u x,fun z m => (u.above z).trans (collision.mp m).ge⟩

theorem Peaks.supported (p : Peaks R) : Supported R := fun x =>
  ⟨_,(p x).choose_spec.isLUB⟩

def span (R : Setoid B) (x : B) : DedekindCut B :=
  ⨆ z : B, ⨆ _ : R x z, principal z

theorem span_le : span R x ≤ P ↔ ∀ y, R x y → principal y ≤ P :=
  iSup₂_le_iff

theorem in_span (h : R x y) : principal y ≤ span R x := span_le.mp le_rfl _ h

theorem own (R : Setoid B) (x : B) : principal x ≤ span R x :=
  in_span (R.refl x)

theorem same_span (k : R x y) : span R x = span R y :=
  le_antisymm (span_le.mpr fun _ t => in_span (R.trans (R.symm k) t))
    (span_le.mpr fun _ t => in_span (R.trans k t))

theorem span_principal : span R x ≤ principal y ↔ y ∈ upperBounds (block R x) :=
  span_le.trans ⟨fun k _ m => principal_le_principal.mp (k _ m),
    fun k _ m => principal_le_principal.mpr (k m)⟩

theorem span_eq : span R x = principal y ↔ IsLUB (block R x) y := by
  refine ⟨fun p => ⟨span_principal.mp p.le,fun _ m => principal_le_principal.mp
    (p.ge.trans (span_principal.mpr m))⟩,fun h =>
    le_antisymm (span_principal.mpr h.1) (from_above.mpr fun _ l =>
      principal_le_principal.mpr (h.2 (span_principal.mp l)))⟩

theorem span_avoids : Avoids R x y ↔ Disjoint (span R x) (principal y) := by
  rw [← le_compl_iff_disjoint_right,← principal_not,span_principal]
  exact ⟨fun k _ m => (k _ m).le_compl_right,fun k _ m =>
    le_compl_iff_disjoint_right.mp (k m)⟩

theorem span_eq_iff :
    span R x = span T y ↔ ∀ z, Avoids R x z ↔ Avoids T y z := by
  refine ⟨fun r z => by rw [span_avoids,r,← span_avoids],fun k => ?_⟩
  have l (z) : span R x ≤ principal z ↔ span T y ≤ principal z := by
    have t := k zᶜ
    rwa [span_avoids,span_avoids,← le_compl_iff_disjoint_right,
      ← le_compl_iff_disjoint_right,← principal_not,compl_compl] at t
  exact le_antisymm (from_above.mpr fun z => (l z).mpr) (from_above.mpr fun z => (l z).mp)

#print axioms avoid_answers
#print axioms reciprocal_answers
#print axioms answer_peaks
#print axioms Peaks.supported
#print axioms span_le
#print axioms same_span
#print axioms span_eq
#print axioms span_avoids
#print axioms span_eq_iff

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
