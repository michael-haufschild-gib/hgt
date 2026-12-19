import GaloisForLFunctions.HTGeometry.Distinctions.UniversalIntersection
import GaloisForLFunctions.HTGeometry.Distinctions.DisplacedRegions

/-!
# Which logics always have a greatest solution?

Even a family centred on the exact observation can test
an arbitrary missing meet. Thus demanding greatest solutions
is equivalent to completeness.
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

theorem represented_join :
    Realized (⨆ i : U, principal i.val) ↔ ∃ z, IsLUB U z := by
  rw [join_original]
  have e : Set.range (fun i : U => i.val) = U := by
    ext x
    exact ⟨fun ⟨i,t⟩ => t ▸ i.property,fun m => ⟨⟨x,m⟩,rfl⟩⟩
  rw [e]

theorem lower_envelope (P : DedekindCut B) :
    (⨆ i : {x : B // principal x ≤ P}, principal i.val) = P := by
  refine le_antisymm (iSup_le fun i => i.property) (from_below.mpr fun x t => ?_)
  exact le_iSup (fun i : {x : B // principal x ≤ P} => principal i.val) ⟨x,t⟩

theorem upper_envelope (P : DedekindCut B) :
    (⨅ i : {x : B // P ≤ principal x}, principal i.val) = P := by
  refine le_antisymm (from_above.mpr fun x t => ?_) (le_iInf fun i => i.property)
  exact iInf_le (fun i : {x : B // P ≤ principal x} => principal i.val) ⟨x,t⟩

theorem all_represented :
    (∀ P : DedekindCut B, Realized P) ↔ CompleteInside (⊤ : B) := by
  refine ⟨fun h S _ => represented_join.mp (h _),fun k P => ?_⟩
  rw [← lower_envelope P]
  exact represented_join.mpr (k _ (fun _ _ => le_top))

def GreatestSolutions (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (f : I → Loss B) (g : I → DedekindCut B),
    Consistent f g → ∃ u, IsGreatest (meeting f g) u

def ExactCentres (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (g : I → B),
    ∃ u, IsGreatest (meeting (fun _ => (⊥ : Loss B)) (principal ∘ g)) u

theorem GreatestSolutions.exact (h : GreatestSolutions B) : ExactCentres B := by
  intro I g
  exact h I _ _ (fun _ _ => center _ _)

theorem ExactCentres.complete (h : ExactCentres B) : CompleteInside (⊤ : B) := by
  apply all_represented.mp
  intro P
  let I := {x : B // P ≤ principal x}
  have t := (last_meeting.mp (h I Subtype.val)).2
  have e (i : I) : (lift (⊥ : Loss B)).must (principal i.val) = principal i.val :=
    ((restricts _).lower _).trans (congrArg principal (Keeps.lower (u := (⊥ : Loss B)) rfl))
  change Realized (⨅ i : I, (lift (⊥ : Loss B)).must (principal i.val)) at t
  rwa [funext e,upper_envelope P] at t

theorem greatest_solutions :
    GreatestSolutions B ↔ CompleteInside (⊤ : B) := by
  refine ⟨fun h => h.exact.complete,fun c I f g t => ?_⟩
  have h := all_represented.mpr c
  obtain ⟨u,p⟩ := first_meeting.mpr ⟨t,fun _ => h _⟩
  exact last_meeting.mpr ⟨⟨u,p.1⟩,h _⟩

#print axioms represented_join
#print axioms lower_envelope
#print axioms upper_envelope
#print axioms all_represented
#print axioms GreatestSolutions.exact
#print axioms ExactCentres.complete
#print axioms greatest_solutions

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
