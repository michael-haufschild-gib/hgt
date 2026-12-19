import GaloisForLFunctions.HTGeometry.Distinctions.FourSubstitutions

/-!
# An exact test for pure exchange on arbitrary answer sets

First changes are forced by the realized rows. Check
separation, closure under exchanges, failure of one-way
copies and incomparability of different disagreement
sets. No finiteness or bound on the answer scale is used.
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


/-- With no readings, deleting one output is already a first change. -/
theorem ExchangeLaw.outputs (l : ExchangeLaw r) (h : Adequate r) : UniqueOutputs r := by
  rcases isEmpty_or_nonempty (decoded r) with e|e
  · apply h.unique_outputs.mpr
    left
    refine ⟨fun x => ?_⟩
    let D : X → Set X := fun y => if y = x then ∅ else {y}
    have t : Allows r D := h.allows.mpr (possible_iff.mpr fun i => e.elim i)
    have f : D x ≠ {x} := by
      rw [show D x = ∅ from if_pos rfl]
      exact fun z => (show x ∈ (∅ : Set X) from z.symm ▸ Set.mem_singleton x).elim
    obtain ⟨i,_⟩ := l.2 _ (first_one t f fun y n => if_neg n)
    exact e.elim i
  exact l.deterministic h

theorem DistinctCuts.only (l : DistinctCuts r) (h : Adequate r) (o : UniqueOutputs r)
    (m : NoCopies r) (d : Interprets r p (switch i₁ i₂)) (n : i₁ ≠ i₂)
    (a : Allows r D) (b : D ≠ point id) (c : support D ⊆ support (point p)) :
    D = point p := by
  obtain ⟨q,rfl⟩ := o _ a
  obtain ⟨s,g⟩ := h.read_change.mp a
  have k := o.faithful h
  rw [switch_support k d] at c
  have e := l.force k m g b n c
  exact congrArg point (g.unique (e.symm ▸ d) k)

theorem DistinctCuts.first (l : DistinctCuts r) (h : Adequate r) (o : UniqueOutputs r)
    (m : NoCopies r) (d : Interprets r p (switch i₁ i₂)) (n : i₁ ≠ i₂) :
    First r (point p) :=
  ⟨h.read_change.mpr ⟨_,d⟩,point_ne.mpr (mt (d.id_iff (o.faithful h)).mp (switch_ne n)),
    fun D a b c => by rw [l.only h o m d n a b c]⟩

theorem from_rows (h : Adequate r) :
    ExchangeLaw r ↔ (IsEmpty X ∨ Nonempty (decoded r) ∧ Faithful (family r)) ∧
      AllSwaps r ∧ NoCopies r ∧ DistinctCuts r := by
  rw [← h.unique_outputs]
  constructor
  · intro l
    refine ⟨l.outputs h,?_⟩
    rcases isEmpty_or_nonempty (decoded r) with e|e
    · exact ⟨fun i => e.elim i,fun i => e.elim i,fun i => e.elim i⟩
    exact ⟨l.swaps h,l.no_copies h,l.cuts h⟩
  rintro ⟨o,t,m,l⟩
  constructor
  · intro i j n
    obtain ⟨p,d⟩ := possible.mp (t i j)
    exact ⟨_,l.first h o m d n,interpret_switch.mp d⟩
  intro D a
  obtain ⟨p,rfl⟩ := o _ a.1
  obtain ⟨s,d⟩ := h.read_change.mp a.1
  have k := o.faithful h
  obtain ⟨i,n⟩ := changes_one_label d k a.2.1
  obtain ⟨q,g⟩ := possible.mp (t i (s i))
  have u := l.first h o m g n
  have e := a.2.2 _ u.1 u.2.1 ((switch_support k g).le.trans (d.below i))
  exact ⟨i,s i,n,(l.only h o m g n a.1 a.2.1 e).symm ▸ interpret_switch.mp g⟩

#print axioms ExchangeLaw.outputs
#print axioms DistinctCuts.only
#print axioms DistinctCuts.first
#print axioms from_rows

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
