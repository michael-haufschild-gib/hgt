import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringEveryReading

/-!
# Choosing a reading by an invariant of the reported answers

If two readings always agree on a property of the
sample report, use it to decide which one supplies the
whole report. This can give a response that is not itself
the report of any reading of individual items.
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


variable {P : Set Z → Prop}

def duo (f g : X → Z) : Bool → X → Z
  | false => f
  | true => g

def Rigid (F : I → X → Z) := ∀ T, Available F T → ∃ i, T = report (F i)

def Common (f g : X → Z) (P : Set Z → Prop) :=
  ∀ A, P (report f A) ↔ P (report g A)

def select (f g : X → Z) (P : Set Z → Prop) (A : Sample X Z) :=
  if P (report f A) then report f A else report g A

theorem Common.selectable (h : Common (F i) (F j) P) :
    Available F (select (F i) (F j) P) := by
  apply available_iff.mpr
  intro A
  by_cases t : P (report (F i) A)
  · refine ⟨i,fun B e => ?_⟩
    rw [select,e,if_pos t]
  refine ⟨j,fun B e => ?_⟩
  have k : ¬ P (report (F i) B) :=
    fun q => t ((h A).mpr (e ▸ (h B).mp q))
  rw [select,if_neg k,e]

theorem Common.dual (h : Common f g P) : Available (duo f g) (select f g P) :=
  Common.selectable (F := duo f g) (i := false) (j := true) h

theorem Common.fibre (l : ∀ x, f x = c ↔ g x = c) :
    Common f g (fun U => c ∈ U) := by
  intro A
  change c ∈ report f A ↔ c ∈ report g A
  rw [report_parts,report_parts,Set.mem_union,Set.mem_union]
  exact or_congr ⟨fun ⟨x,p,e⟩ => ⟨x,p,(l x).mp e⟩,
    fun ⟨x,p,e⟩ => ⟨x,p,(l x).mpr e⟩⟩ Iff.rfl

theorem change_at_reference (n : f x ≠ g x) (v : f x ≠ c) (m : g x ≠ c) :
    ¬Retains (select f g (fun U => c ∈ U)) := by
  intro h
  have t := h x {c}
  simp only [traceAt,select,at_item] at t
  rw [if_neg (show c ∉ insert (f x) (∅ : Set Z) from fun l =>
    l.elim (Ne.symm v) (Set.notMem_empty _)),if_pos (show c ∈ insert (f x) ({c} : Set Z)
      from .inr rfl)] at t
  exact (t (.inl rfl)).elim n.symm m

#print axioms Common.selectable
#print axioms Common.dual
#print axioms Common.fibre
#print axioms change_at_reference

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
