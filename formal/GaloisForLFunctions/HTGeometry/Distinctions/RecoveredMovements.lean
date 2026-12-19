import GaloisForLFunctions.HTGeometry.Distinctions.FirstCorrespondences
import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfTwoExchanges

/-!
# Questions recovered from an anonymous recording

Pick either value of a binary scale. Each decoded
reading gives a question by taking the inputs returning
that value. Both choices yield the same transformations
and the same first supports.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}


open Statements.Readings.Incidence.Changes Statements.Experiments.Rows

def questions (r : Set (Sample X Z) → W) (a : Z) (i : decoded r) :=
  {x | family r i x = a}

theorem Binary.test (b : Binary Z) {s t : Z} (l : s = a ↔ t = a) : s = t := by
  by_cases e : s = a
  · exact e.trans (l.mp e).symm
  exact ((b s a e t).resolve_right (mt l.mpr e)).symm

theorem Binary.distinct_questions (b : Binary Z) (r : Set (Sample X Z) → W) (a : Z) :
    Function.Injective (questions r a) := by
  intro i j e
  apply Subtype.ext
  funext x
  exact b.test (a := a) (Set.ext_iff.mp e x)

theorem faithful_iff (b : Binary Z) (a : Z) :
    Faithful (family r) ↔ Function.Injective (row (questions r a)) := by
  refine ⟨fun k x y t => k _ _ (fun i => b.test (a := a) (Set.ext_iff.mp t i)),
    fun k x y t => k ?_⟩
  apply Set.ext
  intro i
  change family r i x = a ↔ family r i y = a
  rw [t]

theorem recovered_changes (h : Adequate r) (b : Binary Z) (a : Z) :
    Allows r (point p) ↔ Admissible (Set.range (questions r a)) p := by
  rw [h.allows_point]
  constructor
  · rintro s _ ⟨i,rfl⟩
    obtain ⟨j,e⟩ := s i
    refine ⟨j,Set.ext fun x => ?_⟩
    change family r j x = a ↔ family r i (p x) = a
    rw [e]
    rfl
  intro k i
  obtain ⟨j,m⟩ := k _ (Set.mem_range_self i)
  exact ⟨j,funext fun x => b.test (a := a) (Set.ext_iff.mp m x)⟩

theorem support_point (p : X → X) : support (point p) = moved p :=
  Set.ext fun _ => not_congr Set.singleton_eq_singleton_iff

theorem point_ne : point p ≠ point id ↔ p ≠ id :=
  not_congr point_injective.eq_iff

theorem first_point (h : Adequate r) (l : UniqueOutputs r) (b : Binary Z) (a : Z) :
    First r (point p) ↔ FirstMove (Set.range (questions r a)) p := by
  constructor
  · rintro ⟨k,m,t⟩
    refine ⟨(recovered_changes h b a).mp k,point_ne.mp m,fun q v n => ?_⟩
    have s := t _ ((recovered_changes h b a).mpr v) (point_ne.mpr n)
    rwa [support_point,support_point] at s
  rintro ⟨k,m,t⟩
  refine ⟨(recovered_changes h b a).mpr k,point_ne.mpr m,fun D e n => ?_⟩
  obtain ⟨q,rfl⟩ := l _ e
  rw [support_point,support_point]
  exact t _ ((recovered_changes h b a).mp e) (point_ne.mp n)

#print axioms Binary.test
#print axioms Binary.distinct_questions
#print axioms faithful_iff
#print axioms recovered_changes
#print axioms support_point
#print axioms point_ne
#print axioms first_point

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
