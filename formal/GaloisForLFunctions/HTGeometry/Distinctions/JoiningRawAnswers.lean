import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingAnswerPartitions

/-!
# Joining arbitrary systems of reciprocal partitions

Generate the equivalence relation containing all the proposed
identifications. Avoidance by a generated class is invariant
under every constituent relation. It is therefore invariant
under the generated one. Completion turns this join of
partitions into a join of losses.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

variable {A : Set (Setoid B)} {S : Set (Loss B)}

theorem Reciprocal.propagate (k : Reciprocal R) (m : R ≤ T) (h : R y z)
    (t : Avoids T x y) : Avoids T x z := by
  intro r a
  have b : Avoids R r y := fun _ l => t _ (T.trans a (m l))
  exact ((k r y).mp b _ h).symm

theorem generated_invariant (k : ∀ R ∈ A, Reciprocal R) (x : B) :
    sSup A ≤ Setoid.ker (Avoids (sSup A) x) := by
  apply sSup_le
  intro R m
  apply Setoid.le_def.mpr
  intro y z d
  exact propext ⟨(k _ m).propagate (le_sSup m) d,(k _ m).propagate (le_sSup m) (R.symm d)⟩

theorem generated (k : ∀ R ∈ A, Reciprocal R) : Reciprocal (sSup A) := by
  have d (x y : B) (t : Avoids (sSup A) x y) : Avoids (sSup A) y x := by
    intro z m
    have r : Avoids (sSup A) x y = Avoids (sSup A) x z := generated_invariant k x m
    exact ((r ▸ t : Avoids (sSup A) x z) x ((sSup A).refl x)).symm
  exact fun x y => ⟨d x y,d y x⟩

theorem joined (k : ∀ R ∈ A, Reciprocal R) :
    (generated k).loss ≤ w ↔ ∀ R ∈ A, R ≤ trace w := by
  rw [(generated k).least]
  exact sSup_le_iff

theorem completed_join (k : ∀ R ∈ A, Reciprocal R) :
    IsLUB {v : Loss (DedekindCut B) | ∃ R, ∃ h : Reciprocal R, R ∈ A ∧ v = h.loss}
      (generated k).loss := by
  constructor
  · rintro _ ⟨R,h,m,rfl⟩
    exact h.mono_table (generated k) (le_sSup m)
  intro v t
  exact (joined k).mpr fun R m => (k _ m).least.mp (t ⟨_,k R m,m,rfl⟩)

abbrev jointAnswers (S : Set (Loss B)) := sSup (answers '' S)

theorem reciprocal_joint (S : Set (Loss B)) : Reciprocal (jointAnswers S) := by
  apply generated
  rintro _ ⟨u,_,rfl⟩
  exact reciprocal_answers u

theorem joint_bound : jointAnswers S ≤ answers v ↔ v ∈ upperBounds S := by
  constructor
  · intro k u m
    exact fibers_order.mp ((le_sSup (Set.mem_image_of_mem answers m)).trans k)
  intro k
  apply sSup_le
  rintro _ ⟨u,m,rfl⟩
  exact fibers_order.mpr (k m)

theorem raised_join (S : Set (Loss B)) :
    IsLUB (lift '' S) (reciprocal_joint S).loss := by
  constructor
  · rintro _ ⟨u,m,rfl⟩
    exact lift_le.mpr ((le_sSup (Set.mem_image_of_mem answers m)).trans
      (reciprocal_joint S).contains)
  intro w t
  apply (reciprocal_joint S).least.mpr
  apply sSup_le
  rintro _ ⟨u,m,rfl⟩
  exact lift_le.mp (t (Set.mem_image_of_mem _ m))

#print axioms Reciprocal.propagate
#print axioms generated_invariant
#print axioms generated
#print axioms joined
#print axioms completed_join
#print axioms reciprocal_joint
#print axioms joint_bound
#print axioms raised_join

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
