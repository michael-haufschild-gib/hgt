import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeByAnswers

/-!
# The count theorem for a single anonymous recording

Decode the questions from the recording. Their row
counts and the absence of repeated rows determine
whether every first change of possible outputs is an
exchange, with every exchange realized.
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

variable [Nonempty (decoded r)]

theorem ExchangeLaw.pure_rows (k : ExchangeLaw r) (h : Adequate r) (b : Binary Z) (a : Z) :
    Pure (questions r a) := by
  have l := k.deterministic h
  have d : Reduced (questions r a) :=
    ⟨b.distinct_questions r a,(faithful_iff b a).mp (k.faithful h)⟩
  letI : DecidableEq (decoded r) := fun _ _ => Classical.propDecidable _
  have t : Symmetric (questions r a) := by
    intro i j
    by_cases n : i = j
    · subst j
      rw [Equiv.swap_self]
      exact valid.mpr ⟨id,unit _⟩
    obtain ⟨D,m,p⟩ := k.1 i j n
    obtain ⟨f,rfl⟩ := l _ m.1
    exact ((exchange_point b a).mp p).valid
  refine ⟨t,fun f => ?_⟩
  rw [← first_point h l b a]
  refine ⟨fun m => ?_,?_⟩
  · obtain ⟨i,j,n,p⟩ := k.2 _ m
    exact ⟨i,j,n,(exchange_point b a).mp p⟩
  rintro ⟨i,j,n,p⟩
  exact (first_point h l b a).mpr (t.first d n p)

theorem pure_record (h : Adequate r) (b : Binary Z) (a : Z) :
    ExchangeLaw r ↔ Pure (questions r a) := by
  refine ⟨fun k => k.pure_rows h b a,fun m => ?_⟩
  have d := b.distinct_questions r a
  have v := m.distinct d
  have l : UniqueOutputs r :=
    h.unique_outputs.mpr (.inr ⟨inferInstance,(faithful_iff b a).mpr v⟩)
  constructor
  · intro i j n
    obtain ⟨f,⟨p,c⟩,_⟩ := m.all_pairs ⟨d,v⟩ n
    exact ⟨point f,(first_point h l b a).mpr p,(exchange_point b a).mpr c⟩
  intro D t
  obtain ⟨p,rfl⟩ := l _ t.1
  obtain ⟨i,j,n,e⟩ := (m.2 _).mp ((first_point h l b a).mp t)
  exact ⟨i,j,n,(exchange_point b a).mpr e⟩

omit [Nonempty (decoded r)] in
theorem from_counts [Finite (decoded r)] [Nontrivial (decoded r)] (h : Adequate r)
    (b : Binary Z) (a : Z) : ExchangeLaw r ↔ Counts (questions r a) :=
  (pure_record h b a).trans (Statements.Experiments.Rows.pure_iff (b.distinct_questions _ _))

omit [Nonempty (decoded r)] in
theorem counts_do_not_depend_on_names [Finite (decoded r)] [Nontrivial (decoded r)]
    (h : Adequate r) (k : Binary Z) (a b : Z) :
    Counts (questions r a) ↔ Counts (questions r b) :=
  (from_counts h k a).symm.trans (from_counts h k b)

#print axioms ExchangeLaw.pure_rows
#print axioms pure_record
#print axioms from_counts
#print axioms counts_do_not_depend_on_names

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
