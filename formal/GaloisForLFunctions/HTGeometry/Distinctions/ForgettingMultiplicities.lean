import GaloisForLFunctions.HTGeometry.Distinctions.CopiesOfAnswers

/-!
# When multiplicities cease to matter

Within any finite region, place one representative per
requested answer. Then copy those representatives as
needed. This detects one-way copying from a missing row,
even if the whole table is infinite.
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


variable {R : Set (decoded r)} {z : R → Z}

/-- Preserve everything outside the region and install one correct representative
of every required value inside. -/
theorem AllSwaps.representatives (h : AllSwaps r) (m : R.Finite)
    (a : Set.range z ⊆ Set.range (chart r x R)) :
    ∃ y, (∀ i, i ∉ R → family r i y = family r i x) ∧
      ∀ i : R, ∃ j : R, family r j y = z j ∧ z j = z i := by
  have b (w : Set.range z) : ∃ j, z j = w.val := w.property
  have c (w : Set.range z) : ∃ j, chart r x R j = w.val := a w.property
  choose u f using b
  choose v g using c
  have d : Function.Injective (fun w => (u w).val) := fun i j e =>
    Subtype.ext ((f i).symm.trans ((congrArg z (Subtype.ext e)).trans (f j)))
  have t : Function.Injective (fun w => (v w).val) := fun i j e =>
    Subtype.ext ((g i).symm.trans ((congrArg _ (Subtype.ext e)).trans (g j)))
  letI := m.fintype
  letI := (Set.finite_range z).fintype
  obtain ⟨s,k,_,p,l⟩ := h.place d t (A := R) (fun i => (u i).property)
    (fun i => (v i).property) Set.finite_univ
  obtain ⟨y,q⟩ := k x
  refine ⟨y,fun i n => by rw [q,p _ n],fun i => ?_⟩
  let w : Set.range z := ⟨z i,i,rfl⟩
  exact ⟨u w,(q _).trans ((congrArg (fun k => family r k x) (l w (Set.mem_univ _))).trans
    ((g w).trans (f w).symm)),f w⟩

theorem fill_positions (c : ∀ i j : decoded r, i ≠ j → Possible r (send i j))
    (a : ∀ i : R, ∃ j : R, family r j x = z j ∧ z j = z i)
    {P : Set R} (t : P.Finite) :
    ∃ y, (∀ i, i ∉ R → family r i y = family r i x) ∧
      (∀ i : R, family r i x = z i → family r i y = z i) ∧
      ∀ i ∈ P, family r i y = z i := by
  induction P,t using Set.Finite.induction_on with
  | empty => exact ⟨x,fun _ _ => rfl,fun _ p => p,fun _ p => p.elim⟩
  | @insert i P _ _ ih =>
    obtain ⟨y,b,d,f⟩ := ih
    by_cases e : family r i y = z i
    · refine ⟨y,b,d,?_⟩
      rintro k (rfl|m)
      · exact e
      exact f k m
    obtain ⟨j,g,u⟩ := a i
    have l := (d j g).trans u
    have m : i.val ≠ j.val := fun q => e ((congrArg (fun k => family r k y) q).trans l)
    obtain ⟨w,q⟩ := c _ _ m y
    refine ⟨w,fun k n => ?_,fun k t => ?_,?_⟩
    · rw [q,unchanged (show k ≠ i.val from fun r => n (r.symm ▸ i.property)),b _ n]
    · have s : k.val ≠ i.val := fun v => e ((Subtype.ext v : k = i) ▸ d k t)
      rw [q,unchanged s,d k t]
    rintro k (rfl|p)
    · rw [q,sends]
      exact l
    have v : k.val ≠ i.val := fun t => e ((Subtype.ext t : k = i) ▸ f k p)
    rw [q,unchanged v,f k p]

theorem AllSwaps.downward (h : AllSwaps r) (n : i₁ ≠ i₂)
    (k : Possible r (send i₁ i₂)) : Downward r := by
  intro x R t z l
  obtain ⟨y,b,d⟩ := h.representatives t l
  letI := t.fintype
  obtain ⟨w,f,_,g⟩ := fill_positions (h.every_copy n k) d Set.finite_univ
  exact ⟨w,fun i n => (f i n).trans (b i n),fun i => g _ (Set.mem_univ i)⟩

theorem AllSwaps.no_copy [Nontrivial (decoded r)] (h : AllSwaps r) :
    NoCopies r ↔ ¬ Downward r := by
  obtain ⟨i,j,n⟩ := exists_pair_ne (decoded r)
  exact ⟨fun k t => k _ _ n (t.copy i j),fun k _ _ m t => k (h.downward m t)⟩

#print axioms AllSwaps.representatives
#print axioms fill_positions
#print axioms AllSwaps.downward
#print axioms AllSwaps.no_copy

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
