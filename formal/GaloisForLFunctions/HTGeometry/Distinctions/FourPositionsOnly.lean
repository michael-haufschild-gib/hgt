import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeByMultiplicity

/-!
# The sole four-column exception on any scale

A repeated answer and another value suffice when
five or more readings are present. Four columns alone
may have repeats only in two equal pairs.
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


theorem ThreeSlots.extend (h : AllSwaps r) (t : ThreeSlots r)
    (k : Fits (decoded r) 5) : FourSlots r := by
  obtain ⟨u,d⟩ := k
  have a := inject_three (i := u 0) (j := u 1) (o := u 2)
    (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
  obtain ⟨y,e,g⟩ := h.triple t a
  change family r (u 0) y = family r (u 1) y at e
  change family r (u 0) y ≠ family r (u 2) y at g
  by_cases b : family r (u 2) y = family r (u 3) y
  · by_cases c : family r (u 2) y = family r (u 4) y
    · exact ⟨y,![u 2,u 3,u 0,u 4],inject_four (d.ne (by decide)) (d.ne (by decide))
        (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)),
        b,show family r (u 0) y ≠ family r (u 4) y from c ▸ g⟩
    exact ⟨y,![u 0,u 1,u 2,u 4],inject_four (d.ne (by decide)) (d.ne (by decide))
      (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)),e,c⟩
  exact ⟨y,![u 0,u 1,u 2,u 3],inject_four (d.ne (by decide)) (d.ne (by decide))
    (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)),e,b⟩

theorem FourSlots.contract (t : FourSlots r) : ThreeSlots r := by
  obtain ⟨x,u,d,a,b⟩ := t
  by_cases k : family r (u 0) x = family r (u 2) x
  · exact ⟨x,![u 0,u 1,u 3],inject_three (d.ne (by decide)) (d.ne (by decide))
      (d.ne (by decide)),a,show family r (u 0) x ≠ family r (u 3) x from k.symm ▸ b⟩
  exact ⟨x,![u 0,u 1,u 2],inject_three (d.ne (by decide)) (d.ne (by decide))
    (d.ne (by decide)),a,k⟩

def Shape (r : Set (Sample X Z) → W) :=
  (Fits (decoded r) 3 → ThreeSlots r) ∧
  (Fits (decoded r) 4 → ¬ Fits (decoded r) 5 → FourSlots r)

theorem AllSwaps.shape (h : AllSwaps r) :
    ShortPatterns r ↔ Shape r := by
  refine ⟨fun t => ⟨t.1,fun a _ => t.2 a⟩,fun t => ⟨t.1,fun a => ?_⟩⟩
  by_cases b : Fits (decoded r) 5
  · obtain ⟨u,d⟩ := a
    exact (t.1 ⟨![u 0,u 1,u 2],inject_three (d.ne (by decide)) (d.ne (by decide))
      (d.ne (by decide))⟩).extend h b
  exact t.2 a b

#print axioms ThreeSlots.extend
#print axioms FourSlots.contract
#print axioms AllSwaps.shape

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
