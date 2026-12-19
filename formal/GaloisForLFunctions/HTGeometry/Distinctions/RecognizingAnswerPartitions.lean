import GaloisForLFunctions.HTGeometry.Distinctions.DescentOfLosses

/-!
# Recognition of a raw answer partition

Two intrinsic tests suffice. Avoidance must be reciprocal
and each class must contain a greatest statement. Equivalently,
one may ask for suprema and separation by avoidance profiles.
Reciprocity alone still yields a canonical enlargement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

theorem Peaks.exhaustive (h : Peaks R) : Exhaustive R := by
  intro x y g
  obtain ⟨a,p⟩ := h x
  obtain ⟨b,q⟩ := h y
  have e : a = b := principal_equal.mp
    ((span_eq.mpr p.isLUB).symm.trans ((span_eq_iff.mpr g).trans (span_eq.mpr q.isLUB)))
  exact R.trans (show R x a from p.1) (R.symm (e.symm ▸ (show R y b from q.1)))

theorem Reciprocal.local_loss (h : Reciprocal R) (t : Supported R) :
    ∃! u, Restricts h.loss u := descends.mp (h.returns.mpr t)

theorem Reciprocal.smallest (h : Reciprocal R) (t : Supported R) :
    ∃! u : Loss B, ∀ v : Loss B, u ≤ v ↔ R ≤ answers v := by
  obtain ⟨u,k,_⟩ := h.local_loss t
  have p (v : Loss B) : u ≤ v ↔ R ≤ answers v := by
    rw [← lift_order,← restricts_iff.mp k,h.least,(restricts v).answers]
  exact ⟨u,p,fun w r => le_antisymm ((r u).mpr ((p u).mp le_rfl))
    ((p w).mpr ((r w).mp le_rfl))⟩

theorem recognized :
    (∃! u, answers u = R) ↔ Reciprocal R ∧ Supported R ∧ Exhaustive R := by
  constructor
  · rintro ⟨u,rfl,_⟩
    exact ⟨reciprocal_answers u,(answer_peaks u).supported,(answer_peaks u).exhaustive⟩
  rintro ⟨h,t,e⟩
  obtain ⟨u,k,_⟩ := h.local_loss t
  have r := k.answers.symm.trans (h.exact.mpr e)
  exact ⟨_,r,fun _ d => faithful (d.trans r.symm)⟩

theorem by_maxima : (∃! u, answers u = R) ↔ Reciprocal R ∧ Peaks R := by
  refine ⟨?_,fun ⟨a,b⟩ => recognized.mpr ⟨a,b.supported,b.exhaustive⟩⟩
  rintro ⟨u,rfl,_⟩
  exact ⟨reciprocal_answers u,answer_peaks u⟩

theorem recognizes_actual (k : Reciprocal R) :
    Peaks R ↔ Supported R ∧ Exhaustive R := by
  have p := (by_maxima (R := R)).symm.trans recognized
  exact (and_iff_right k).symm.trans (p.trans (and_iff_right k))

theorem Reciprocal.compare (h : Reciprocal R) (t : Reciprocal T) :
    h.loss ≤ t.loss ↔ ∀ x y, Avoids T x y → Avoids R x y := by
  rw [compare_on_principals]
  constructor
  · intro k x y
    rw [span_avoids,span_avoids,← t.input,← h.input]
    exact Disjoint.mono (k x) le_rfl
  intro k x
  rw [h.input,t.input]
  apply from_above.mpr
  intro z m
  have p := k x zᶜ
  rw [span_avoids,span_avoids,← le_compl_iff_disjoint_right,
    ← le_compl_iff_disjoint_right,← principal_not,compl_compl] at p
  exact p m

theorem Reciprocal.mono_table (h : Reciprocal R) (t : Reciprocal T) (l : R ≤ T) :
    h.loss ≤ t.loss := h.least.mpr (l.trans t.contains)

theorem complete_supported {C : Type*} [CompleteBooleanAlgebra C] (R : Setoid C) :
    Supported R := fun _ => ⟨_,isLUB_sSup _⟩

#print axioms Peaks.exhaustive
#print axioms Reciprocal.smallest
#print axioms recognized
#print axioms by_maxima
#print axioms recognizes_actual
#print axioms Reciprocal.compare
#print axioms Reciprocal.mono_table
#print axioms complete_supported

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
