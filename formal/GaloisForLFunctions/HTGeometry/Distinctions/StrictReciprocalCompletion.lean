import GaloisForLFunctions.HTGeometry.Distinctions.ComputingArbitraryJoins

/-!
# Reciprocity need not identify the classes

Separate falsehood, truth and the intermediate statements.
Each intermediate statement belongs to the same class as its
complement. Its class and the class of truth have identical
avoidance profiles. Completion identifies precisely these two.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

open DedekindCut Profiles.Cuts

variable {P Q D : DedekindCut B} {w : Loss (DedekindCut B)}

abbrev three (B : Type*) [BooleanAlgebra B] :=
  Setoid.ker (fun x : B => (x = ⊥, x = ⊤))

theorem middle : three B x y ↔ (x = ⊥ ↔ y = ⊥) ∧ (x = ⊤ ↔ y = ⊤) := by
  refine ⟨fun k => ⟨?_,?_⟩,fun t => Prod.ext (propext t.1) (propext t.2)⟩
  · exact Iff.of_eq (congrArg Prod.fst k)
  exact Iff.of_eq (congrArg Prod.snd k)

theorem three_span (n : x ≠ ⊥) : span (three B) x = ⊤ := by
  by_cases k : x = ⊤
  · exact top_unique (by rw [← prime_top,← k]; exact own _ _)
  have h : three B x xᶜ := middle.mpr
    ⟨iff_of_false n (mt compl_eq_bot.mp k),iff_of_false k (mt compl_eq_top.mp n)⟩
  apply top_unique
  rw [← prime_top,← sup_compl_eq_top (x := x),prime_sup]
  exact sup_le (own _ _) (in_span h)

theorem three_completion (B : Type*) [BooleanAlgebra B] (x : B) :
    (lift (forget (⊤ : B))).may (principal x) = span (three B) x := by
  rw [restricts _ x]
  by_cases n : x = ⊥
  · subst x
    rw [(forget (⊤ : B)).keeps_bot.eq]
    apply le_antisymm (own _ _)
    exact span_le.mpr fun y m => principal_le_principal.mpr
      (((middle.mp m).1.mp rfl).le)
  rw [three_span n,full_fiber n le_top,prime_top]

theorem three_reciprocal (B : Type*) [BooleanAlgebra B] : Reciprocal (three B) :=
  reciprocal_of_span (three_completion B)

theorem three_supported (B : Type*) [BooleanAlgebra B] : Supported (three B) :=
  fun x => ⟨_,span_eq.mp ((three_completion B x).symm.trans (restricts _ x))⟩

theorem strict (n : x ≠ ⊥) (t : x ≠ ⊤) :
    three B < answers (forget (⊤ : B)) ∧ ¬ ∃ u, answers u = three B := by
  have d := three_reciprocal B
  have m : ¬ Exhaustive (three B) := by
    intro h
    have p : (⊤ : B) ≠ ⊥ := fun e => n (le_bot_iff.mp (le_top.trans e.le))
    have q := h x ⊤ (span_eq_iff.mp ((three_span n).trans (three_span p).symm))
    exact t ((middle.mp q).2.mpr rfl)
  have k : d.loss = lift (forget (⊤ : B)) :=
    ((reciprocal_criterion.mp d).unique d.input (three_completion B))
  have e := (congrArg trace k).trans (restricts _).answers
  refine ⟨lt_of_le_of_ne (d.contains.trans e.le) (fun h => m (d.exact.mp
    (e.trans h.symm))),?_⟩
  rintro ⟨u,g⟩
  exact m (g ▸ (answer_peaks u).exhaustive)

#print axioms middle
#print axioms three_span
#print axioms three_completion
#print axioms three_reciprocal
#print axioms three_supported
#print axioms strict

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
