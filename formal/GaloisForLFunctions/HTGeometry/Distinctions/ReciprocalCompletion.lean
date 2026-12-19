import GaloisForLFunctions.HTGeometry.Distinctions.ReciprocalAnswers

/-!
# Reciprocal answers on the completion

Pass from a statement to all answers of its refinements.
Symmetry of avoidance gives the adjunction. Transitivity of
equal answers then forces idempotence.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

theorem disjoint_below :
    Disjoint P Q ↔ ∀ x, principal x ≤ Q → Disjoint P (principal x) := by
  rw [← le_compl_iff_disjoint_left,from_below]
  exact forall_congr' fun _ => imp_congr_right fun _ => le_compl_iff_disjoint_left

theorem Reciprocal.mono (k : Reciprocal R) : Monotone (span R) := by
  intro x y l
  apply from_above.mpr
  intro z t
  have e : Avoids R y zᶜ := by
    rw [span_avoids,← le_compl_iff_disjoint_right,← principal_not,compl_compl]
    exact t
  have d : Avoids R zᶜ x := fun _ a => Disjoint.mono le_rfl l ((k _ _).mp e _ a)
  have f := (k _ _).mp d
  rwa [span_avoids,← le_compl_iff_disjoint_right,← principal_not,compl_compl] at f

def extend (R : Setoid B) (P : DedekindCut B) :=
  ⨆ x : B, ⨆ _ : principal x ≤ P, span R x

theorem extend_le : extend R P ≤ Q ↔ ∀ x, principal x ≤ P → span R x ≤ Q :=
  iSup₂_le_iff

theorem larger (R : Setoid B) (P : DedekindCut B) : P ≤ extend R P :=
  from_below.mpr fun x m => (own _ _).trans (extend_le.mp le_rfl x m)

theorem increasing (R : Setoid B) : Monotone (extend R) :=
  fun _ _ k => extend_le.mpr fun x t => extend_le.mp le_rfl x (t.trans k)

theorem Reciprocal.at_input (k : Reciprocal R) (x : B) :
    extend R (principal x) = span R x :=
  le_antisymm (extend_le.mpr fun _ t => k.mono (principal_le_principal.mp t))
    (extend_le.mp le_rfl _ le_rfl)

theorem avoid_all :
    Disjoint (extend R P) Q ↔
      ∀ x, principal x ≤ P → ∀ y, principal y ≤ Q → Avoids R x y := by
  rw [← le_compl_iff_disjoint_right,extend_le]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    le_compl_iff_disjoint_right.trans (disjoint_below.trans
      (forall_congr' fun _ => imp_congr_right fun _ => span_avoids.symm))

theorem Reciprocal.slide (k : Reciprocal R) :
    Disjoint (extend R P) Q ↔ Disjoint P (extend R Q) := by
  rw [disjoint_comm (a := P),avoid_all,avoid_all]
  exact ⟨fun t _ n _ m => (k _ _).mp (t _ m _ n),fun t _ n _ m => (k _ _).mp (t _ m _ n)⟩

theorem Reciprocal.saturate (k : Reciprocal R) (t : Disjoint (extend R P) Q) :
    Disjoint (extend R P) (extend R Q) := by
  rw [← le_compl_iff_disjoint_right,extend_le]
  intro x m
  apply span_le.mpr
  intro y b
  rw [le_compl_iff_disjoint_right,← k.slide,k.at_input,← same_span b]
  exact Disjoint.mono (extend_le.mp le_rfl _ m) le_rfl t

theorem Reciprocal.language (k : Reciprocal R) : Language (extend R) := by
  refine ⟨larger R,increasing R,?_,?_⟩
  · intro P
    apply le_antisymm _ (larger R _)
    apply without.mpr
    exact (k.slide.mpr (k.saturate disjoint_compl_right)).eq_bot
  intro P p
  apply le_antisymm _ (larger R _)
  rw [le_compl_iff_disjoint_right,k.slide,p]
  exact disjoint_compl_left

def Reciprocal.loss (k : Reciprocal R) : Loss (DedekindCut B) := ⟨_,k.language⟩

#print axioms disjoint_below
#print axioms Reciprocal.mono
#print axioms Reciprocal.at_input
#print axioms avoid_all
#print axioms Reciprocal.slide
#print axioms Reciprocal.saturate
#print axioms Reciprocal.language

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
