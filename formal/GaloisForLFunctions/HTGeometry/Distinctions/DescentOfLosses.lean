import GaloisForLFunctions.HTGeometry.Distinctions.UniversalReciprocalLoss

/-!
# Descent from the completion of the statement logic

Every loss extends uniquely to the order completion. The
range consists of the losses preserving principal cuts.
The extension preserves both reported bounds and reversal.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

def Restricts (w : Loss (DedekindCut B)) (u : Loss B) :=
  ∀ x : B, w.may (principal x) = principal (u.may x)

def Returns (w : Loss (DedekindCut B)) := ∀ x : B, Realized (w.may (principal x))

def lift (u : Loss B) := (reciprocal_answers u).loss

theorem span_answers (u : Loss B) (x : B) :
    span (answers u) x = principal (u.may x) :=
  span_eq.mpr (IsGreatest.isLUB ⟨same_upper u x,
    fun y m => (u.above y).trans (collision.mp m).ge⟩)

theorem restricts (u : Loss B) : Restricts (lift u) u := fun x =>
  ((reciprocal_answers u).input x).trans (span_answers u x)

theorem principal_equal : principal x = principal y ↔ x = y :=
  ⟨fun e => le_antisymm (principal_le_principal.mp e.le) (principal_le_principal.mp e.ge),
    fun e => by rw [e]⟩

theorem lift_le : lift u ≤ w ↔ answers u ≤ trace w := (reciprocal_answers u).least

theorem lift_order : lift u ≤ lift v ↔ u ≤ v := by
  rw [compare_on_principals,order]
  exact forall_congr' fun x => by rw [restricts u x,restricts v x,principal_le_principal]

theorem restricts_iff : Restricts w u ↔ w = lift u := by
  refine ⟨fun h => ?_,by rintro rfl; exact restricts u⟩
  have e (x : B) := (h x).trans (restricts u x).symm
  exact le_antisymm (compare_on_principals.mpr fun x => (e x).le)
    (compare_on_principals.mpr fun x => (e x).ge)

theorem Restricts.lower (k : Restricts w u) (x : B) :
    w.must (principal x) = principal (u.must x) := by
  rw [must,← principal_not,k,must,principal_not]

theorem Restricts.reverses (k : Restricts w u) (x : B) :
    w.turn (principal x) = principal (u.turn x) := by
  rw [turn,k.lower,k,turn,prime_sup,prime_inf,principal_not]

theorem Restricts.answers (k : Restricts w u) : trace w = Answers.answers u := by
  apply Setoid.ext
  intro x y
  rw [trace_iff,k,k,principal_equal,collision]

theorem descends : Returns w ↔ ∃! u, Restricts w u := by
  refine ⟨fun k => ?_,fun ⟨u,t,_⟩ x => ⟨_,t x⟩⟩
  choose f h using k
  have d : Language f := by
    refine ⟨fun x => principal_le_principal.mp ((w.above _).trans (h x).le),?_,?_,?_⟩
    · intro x y l
      rw [← principal_le_principal,← h,← h]
      exact w.mono (principal_le_principal.mpr l)
    · intro x
      rw [← principal_equal,← h,← h,w.twice]
    intro x l
    have m : w.Keeps (principal x) := (h x).trans (congrArg principal l)
    rw [← principal_equal,← h,principal_not,m.neg.eq]
  have t : Restricts w (⟨f,d⟩ : Loss B) := h
  exact ⟨_,t,fun v s => faithful (s.answers.symm.trans t.answers)⟩

theorem Reciprocal.returns (k : Reciprocal R) : Returns k.loss ↔ Supported R := by
  unfold Returns Supported Realized
  exact forall_congr' fun _ => exists_congr fun _ => by rw [k.input,span_eq]

#print axioms span_answers
#print axioms restricts
#print axioms lift_le
#print axioms lift_order
#print axioms restricts_iff
#print axioms Restricts.lower
#print axioms Restricts.reverses
#print axioms Restricts.answers
#print axioms descends
#print axioms Reciprocal.returns

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
