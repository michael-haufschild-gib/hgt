import GaloisForLFunctions.HTGeometry.Distinctions.ReciprocalCompletion

/-!
# The universal completion of reciprocal answers

Equate all answers whose classes have the same avoidance
profile. This gives the least loss on the order completion
respecting the original equalities. It preserves every
avoidance test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

abbrev trace (w : Loss (DedekindCut B)) :=
  Setoid.ker fun x : B => w.may (principal x)

theorem trace_iff :
    trace w x y ↔ w.may (principal x) = w.may (principal y) := Iff.rfl

theorem compare_on_principals {v : Loss (DedekindCut B)} :
    w ≤ v ↔ ∀ x : B, w.may (principal x) ≤ v.may (principal x) := by
  refine ⟨fun l _ => order.mp l _,fun k => order.mpr fun P => ?_⟩
  apply (w.adjoint _ _).mpr
  apply from_below.mpr
  intro x l
  exact (w.adjoint _ _).mp ((k x).trans (v.mono l))

theorem reciprocal_of_span (h : ∀ x, w.may (principal x) = span R x) : Reciprocal R := by
  intro x y
  rw [span_avoids,span_avoids,← h,← h,slide,disjoint_comm]

theorem reciprocal_criterion :
    Reciprocal R ↔ ∃! w : Loss (DedekindCut B), ∀ x, w.may (principal x) = span R x := by
  refine ⟨fun k => ⟨k.loss,k.at_input,fun v t => ?_⟩,fun ⟨_,h,_⟩ => reciprocal_of_span h⟩
  exact le_antisymm (compare_on_principals.mpr fun x => (t x).le.trans (k.at_input x).ge)
    (compare_on_principals.mpr fun x => (k.at_input x).le.trans (t x).ge)

theorem Reciprocal.input (k : Reciprocal R) (x : B) :
    k.loss.may (principal x) = span R x := k.at_input x

theorem Reciprocal.recognizes (k : Reciprocal R) :
    trace k.loss x y ↔ ∀ z, Avoids R x z ↔ Avoids R y z := by
  rw [trace_iff,k.input,k.input,span_eq_iff]

theorem Reciprocal.contains (k : Reciprocal R) : R ≤ trace k.loss :=
  Setoid.le_def.mpr fun {_ _} h => k.recognizes.mpr (span_eq_iff.mp (same_span h))

theorem Reciprocal.least (k : Reciprocal R) : k.loss ≤ w ↔ R ≤ trace w := by
  constructor
  · intro l
    exact k.contains.trans (Setoid.le_def.mpr fun {_ _} m => (fibers_order.mpr l) m)
  intro t
  apply compare_on_principals.mpr
  intro x
  rw [k.input,span_le]
  intro y a
  exact (w.above _).trans (trace_iff.mp (t a)).ge

theorem Reciprocal.completed (k : Reciprocal R) (x : B) :
    span (trace k.loss) x = span R x := by
  apply le_antisymm
  · apply span_le.mpr
    intro y p
    exact (own R y).trans ((span_eq_iff.mpr (k.recognizes.mp p)).ge)
  exact span_le.mpr fun _ h => in_span (k.contains h)

theorem Reciprocal.preserves (k : Reciprocal R) :
    Avoids (trace k.loss) x y ↔ Avoids R x y := by
  rw [span_avoids,k.completed,← span_avoids]

theorem Reciprocal.saturated (k : Reciprocal R) :
    Reciprocal (trace k.loss) ∧ Exhaustive (trace k.loss) := by
  refine ⟨fun x y => by rw [k.preserves,k.preserves,k x y],fun x y t => k.recognizes.mpr ?_⟩
  exact fun z => k.preserves.symm.trans ((t z).trans k.preserves)

theorem Reciprocal.exact (k : Reciprocal R) : trace k.loss = R ↔ Exhaustive R := by
  refine ⟨fun p => p ▸ k.saturated.2,fun t => le_antisymm ?_ k.contains⟩
  exact Setoid.le_def.mpr fun {_ _} r => t _ _ (k.recognizes.mp r)

#print axioms compare_on_principals
#print axioms reciprocal_criterion
#print axioms Reciprocal.recognizes
#print axioms Reciprocal.least
#print axioms Reciprocal.completed
#print axioms Reciprocal.preserves
#print axioms Reciprocal.saturated
#print axioms Reciprocal.exact

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
