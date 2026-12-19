import GaloisForLFunctions.HTGeometry.Distinctions.JoiningRawAnswers

/-!
# When a generated answer class already suffices

Jointly impose every given equality of observations. If
every generated class has a supremum, these suprema compute
the least joint loss. On any complete logic this always works.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

variable {S : Set (Loss B)}

theorem joint_reports :
    Restricts (reciprocal_joint S).loss u ↔
      ∀ x, IsLUB (block (jointAnswers S) x) (u.may x) := by
  unfold Restricts
  exact forall_congr' fun _ => by rw [(reciprocal_joint S).input,span_eq]

theorem by_generation :
    Supported (jointAnswers S) ↔
      ∃! u : Loss B, ∀ x, IsLUB (block (jointAnswers S) x) (u.may x) := by
  rw [← (reciprocal_joint S).returns,descends]
  simp only [joint_reports]

theorem generated_least (k : Restricts (reciprocal_joint S).loss u) : IsLUB S u := by
  have d (v : Loss B) : u ≤ v ↔ v ∈ upperBounds S := by
    rw [← lift_order,← restricts_iff.mp k,(reciprocal_joint S).least,(restricts v).answers,joint_bound]
  exact ⟨(d u).mp le_rfl,fun _ m => (d _).mpr m⟩

theorem preserves_join :
    Supported (jointAnswers S) ↔ ∃ u : Loss B, IsLUB S u ∧ IsLUB (lift '' S) (lift u) := by
  constructor
  · intro t
    obtain ⟨u,k,_⟩ := (reciprocal_joint S).local_loss t
    exact ⟨u,generated_least k,restricts_iff.mp k ▸ raised_join S⟩
  rintro ⟨u,_,h⟩
  have p : Restricts (reciprocal_joint S).loss u :=
    restricts_iff.mpr ((raised_join S).unique h)
  exact (reciprocal_joint S).returns.mp (descends.mpr
    ⟨_,p,fun v a => faithful (a.answers.symm.trans p.answers)⟩)

theorem complete_join {C : Type*} [CompleteBooleanAlgebra C] (T : Set (Loss C)) :
    ∃! u : Loss C, IsLUB T u ∧
      ∀ x, u.may x = sSup (block (jointAnswers T) x) := by
  obtain ⟨u,h,_⟩ := (reciprocal_joint T).local_loss (complete_supported _)
  exact ⟨_,⟨generated_least h,fun _ => (joint_reports.mp h _).unique (isLUB_sSup _)⟩,
    fun _ t => t.1.unique (generated_least h)⟩

#print axioms joint_reports
#print axioms by_generation
#print axioms generated_least
#print axioms preserves_join
#print axioms complete_join

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
