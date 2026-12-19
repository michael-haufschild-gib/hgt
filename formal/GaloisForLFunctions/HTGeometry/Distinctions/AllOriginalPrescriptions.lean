import GaloisForLFunctions.HTGeometry.Distinctions.CompulsoryReports

/-!
# Original solutions and their endpoints

The comparison of each two prescriptions determines
consistency after completion. A least solution exists on
the original algebra exactly when the compulsory reports
are expressible.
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

def meeting (f : J → Loss B) (g : J → DedekindCut B) :=
  {u : Loss B | ∀ i, distance (lift (f i)) (lift u) ≤ g i}

def Consistent (f : J → Loss B) (g : J → DedekindCut B) :=
  ∀ i j, distance (lift (f i)) (lift (f j)) ≤
    (lift (f i)).must (g i) ⊔ (lift (f j)).must (g j)

def free (f : J → Loss B) (g : J → DedekindCut B) :=
  ⨅ i, (lift (f i)).must (g i)

def demand (f : J → Loss B) (g : J → DedekindCut B) (x : B) :=
  principal x ⊔ (⨆ i, compulsory (lift (f i)) (g i) (principal x))

theorem consistent :
    Consistent f g ↔ ∃ w, ∀ i, distance (lift (f i)) w ≤ g i := intersection.symm

theorem meeting_consistent (k : (meeting f g).Nonempty) : Consistent f g :=
  consistent.mpr ⟨lift k.choose,k.choose_spec⟩

theorem single_ball (t : ∀ j, distance (lift (f j)) a ≤ g j) :
    meeting f g = solutions a (⨅ i, g i) :=
  Set.ext fun _ => intersection_ball t

theorem first_meeting :
    (∃ u, IsLeast (meeting f g) u) ↔ Consistent f g ∧ ∀ x, Realized (demand f g x) := by
  by_cases l : Consistent f g
  · obtain ⟨w,t⟩ := consistent.mp l
    rw [and_iff_right l,single_ball t,first_solution]
    unfold Returns demand
    exact forall_congr' fun x => by rw [common_report t]
  exact iff_of_false (fun ⟨_,k⟩ => l (meeting_consistent ⟨_,k.1⟩)) (fun t => l t.1)

theorem last_meeting :
    (∃ u, IsGreatest (meeting f g) u) ↔ (meeting f g).Nonempty ∧ Realized (free f g) := by
  by_cases l : (meeting f g).Nonempty
  · obtain ⟨w,t⟩ := consistent.mp (meeting_consistent l)
    rw [single_ball t,last_solution,common_interior t]
    rfl
  exact iff_of_false (fun ⟨_,k⟩ => l ⟨_,k.1⟩) (fun t => l t.1)

theorem Crossing.least (k : Crossing B) (l : Consistent f g) :
    ∃ u, IsLeast (meeting f g) u := by
  obtain ⟨w,t⟩ := consistent.mp l
  rw [single_ball t,first_solution]
  exact least_original k t

#print axioms consistent
#print axioms meeting_consistent
#print axioms single_ball
#print axioms first_meeting
#print axioms last_meeting
#print axioms Crossing.least

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
