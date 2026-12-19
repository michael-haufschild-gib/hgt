import GaloisForLFunctions.HTGeometry.Distinctions.FinitePrescriptions

/-!
# Pairwise intersection tests on the original algebra

With expressible radii the pairwise test is the same in
the original logic and in the completion. For arbitrary
radii only the implication to consistency is automatic.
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

def Paired (f : J → Loss B) (g : J → DedekindCut B) :=
  ∀ i j, ∃ u : Loss B, distance (lift (f i)) (lift u) ≤ g i ∧
    distance (lift (f j)) (lift u) ≤ g j

def PrincipalHelly (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (f : I → Loss B) (g : I → B),
    Paired f (principal ∘ g) → (meeting f (principal ∘ g)).Nonempty

def Helly (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (f : I → Loss B) (g : I → DedekindCut B),
    Paired f g → (meeting f g).Nonempty

def LeastSolutions (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (f : I → Loss B) (g : I → DedekindCut B),
    Consistent f g → ∃ u, IsLeast (meeting f g) u

theorem Paired.consistent (k : Paired f g) : Consistent f g := by
  intro i j
  obtain ⟨_,h,u⟩ := k i j
  exact common_bound h u

theorem Consistent.paired (k : Consistent f g) (h : ∀ j, Realized (g j)) : Paired f g := by
  intro i j
  let r : Bool → J := fun b => if b then i else j
  have e : Consistent (f ∘ r) (g ∘ r) := fun x y => k (r x) (r y)
  obtain ⟨u,t,-⟩ := (finite_endpoints (fun b => h (r b)) e).1
  exact ⟨u,t true,t false⟩

theorem LeastSolutions.helly (h : LeastSolutions B) : Helly B := by
  intro I f g k
  obtain ⟨u,t⟩ := h I f g k.consistent
  exact ⟨u,t.1⟩

theorem Helly.original (h : Helly B) : PrincipalHelly B :=
  fun I f g => h I f (principal ∘ g)

theorem Crossing.solutions (k : Crossing B) : LeastSolutions B :=
  fun _ _ _ => k.least

#print axioms Paired.consistent
#print axioms Consistent.paired
#print axioms LeastSolutions.helly
#print axioms Helly.original
#print axioms Crossing.solutions

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
