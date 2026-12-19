import GaloisForLFunctions.HTGeometry.Distinctions.CutOfAChange

/-!
# The obstructions to pure exchange on any answer scale

A one-way copy is as small as an exchange. If one
disagreement set is included in another, combining the
two exchanges cannot move more items than the second.
Both constructions would give an extra first change.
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


variable [Nonempty (decoded r)]

theorem ExchangeLaw.presents (l : ExchangeLaw r) (h : Adequate r)
    (n : i₁ ≠ i₂) : ∃ p, First r (point p) ∧ Interprets r p (switch i₁ i₂) := by
  obtain ⟨D,t,e⟩ := l.1 _ _ n
  obtain ⟨p,rfl⟩ := l.deterministic h _ t.1
  exact ⟨_,t,interpret_switch.mpr e⟩

theorem ExchangeLaw.swaps (l : ExchangeLaw r) (h : Adequate r) : AllSwaps r := by
  intro i j
  by_cases n : i = j
  · subst j
    rw [switch_same]
    exact possible.mpr ⟨_,interpret_id _⟩
  obtain ⟨p,_,e⟩ := l.presents h n
  exact possible.mpr ⟨p,e⟩

theorem ExchangeLaw.no_copies (l : ExchangeLaw r) (h : Adequate r) : NoCopies r := by
  intro i j n s
  obtain ⟨p,t,a⟩ := l.presents h n
  obtain ⟨q,b⟩ := possible.mp s
  have k := l.faithful h
  have e := (copy_support k b).trans (switch_support k a).symm
  have m := t.smaller (h.read_change.mpr ⟨_,b⟩)
    (point_ne.mpr (mt (b.id_iff k).mp (copy_ne n))) e.le
  obtain ⟨u,v,_,g⟩ := l.2 _ m
  exact copy_not_switch n u v (b.faithful (interpret_switch.mpr g))

theorem ExchangeLaw.cuts (l : ExchangeLaw r) (h : Adequate r) : DistinctCuts r := by
  intro i j k m n a b
  by_contra z
  obtain ⟨p,_,e⟩ := l.presents h n
  obtain ⟨q,t,f⟩ := l.presents h a
  have w := l.faithful h
  have u : support (point (p ∘ q)) ⊆ support (point q) := by
    apply (union_support _ _).trans
    rw [switch_support w e,switch_support w f]
    exact Set.union_subset b fun _ m => m
  have v := t.smaller (h.read_change.mpr ⟨_,e.comp f⟩)
    (point_ne.mpr (mt ((e.comp f).id_iff w).mp (composite_ne n a z))) u
  obtain ⟨o,d,c,g⟩ := l.2 _ v
  exact composite_not_switch n a z c ((e.comp f).faithful (interpret_switch.mpr g))

#print axioms ExchangeLaw.presents
#print axioms ExchangeLaw.swaps
#print axioms ExchangeLaw.no_copies
#print axioms ExchangeLaw.cuts

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
