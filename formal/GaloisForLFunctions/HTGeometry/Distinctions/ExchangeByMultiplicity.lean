import GaloisForLFunctions.HTGeometry.Distinctions.ShortAnswerPatterns
import GaloisForLFunctions.HTGeometry.Distinctions.CountingEachAnswer
import GaloisForLFunctions.HTGeometry.Distinctions.ForgettingMultiplicities

/-!
# Exchange from multiplicities and short patterns

No pair of readings or change is supplied. Inspect the
multiplicities of each answer and the patterns on three
or four positions in a single row.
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

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

open Statements.Experiments


theorem DistinctCuts.witness (h : DistinctCuts r) (a : i₁ ≠ i₂) (b : i₃ ≠ i₄)
    (u : i₄ ≠ i₁) (v : i₄ ≠ i₂) :
    ∃ x, family r i₁ x = family r i₂ x ∧ family r i₃ x ≠ family r i₄ x := by
  by_contra t
  have q : disagree r i₃ i₄ ⊆ disagree r i₁ i₂ := fun x m e => t ⟨x,e,m⟩
  have e := congrFun (h i₃ i₄ _ _ b a q) i₄
  rw [switch_comm i₃ i₄,switch_left,switch_out u v] at e
  exact b e

theorem DistinctCuts.patterns (h : DistinctCuts r) : ShortPatterns r := by
  constructor
  · rintro ⟨u,d⟩
    obtain ⟨x,p⟩ := h.witness (i₁ := u 0) (i₂ := u 1) (i₃ := u 0) (i₄ := u 2)
      (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
    exact ⟨x,u,d,p⟩
  rintro ⟨u,d⟩
  obtain ⟨x,p⟩ := h.witness (i₁ := u 0) (i₂ := u 1) (i₃ := u 2) (i₄ := u 3)
    (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
  exact ⟨x,u,d,p⟩

theorem ShortPatterns.outside (t : ShortPatterns r) (h : AllSwaps r)
    (a : i₁ ≠ i₂) (b : i₃ ≠ i₄) (u : i₄ ≠ i₁) (v : i₄ ≠ i₂) :
    ∃ x, family r i₁ x = family r i₂ x ∧ family r i₃ x ≠ family r i₄ x := by
  by_cases p : i₁ = i₃
  · subst i₃
    have e := inject_three a u.symm v.symm
    exact h.triple (t.1 ⟨_,e⟩) e
  by_cases q : i₂ = i₃
  · subst i₃
    have e := inject_three a.symm v.symm u.symm
    obtain ⟨x,w,y⟩ := h.triple (t.1 ⟨_,e⟩) e
    exact ⟨x,w.symm,y⟩
  have e := inject_four a p u.symm q v.symm b
  exact h.four (t.2 ⟨_,e⟩) e

theorem ShortPatterns.cuts (t : ShortPatterns r) (h : AllSwaps r) : DistinctCuts r := by
  intro i j k l n m c
  apply switch_contains n
  · by_contra z
    obtain ⟨x,a,b⟩ := t.outside h m n.symm
      (fun e => z (.inl e)) (fun e => z (.inr e))
    exact c (show x ∈ disagree r i j from Ne.symm b) a
  by_contra z
  obtain ⟨x,a,b⟩ := t.outside h m n (fun e => z (.inl e)) (fun e => z (.inr e))
  exact c (show x ∈ disagree r i j from b) a

theorem multiplicity_test [Nontrivial (decoded r)] (h : Adequate r) :
    ExchangeLaw r ↔ Faithful (family r) ∧ Counted r ∧ ¬ Downward r ∧ ShortPatterns r := by
  constructor
  · intro l
    have s := l.swaps h
    exact ⟨l.faithful h,s.counted,s.no_copy.mp (l.no_copies h),(l.cuts h).patterns⟩
  rintro ⟨m,k,d,t⟩
  exact (from_rows h).mpr ⟨.inr ⟨inferInstance,m⟩,k.swaps,k.swaps.no_copy.mpr d,t.cuts k.swaps⟩

#print axioms DistinctCuts.witness
#print axioms DistinctCuts.patterns
#print axioms ShortPatterns.outside
#print axioms ShortPatterns.cuts
#print axioms multiplicity_test

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
