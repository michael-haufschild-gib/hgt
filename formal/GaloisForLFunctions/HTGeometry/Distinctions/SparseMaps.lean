import GaloisForLFunctions.HTGeometry.Distinctions.FirstChangesBelow
import GaloisForLFunctions.HTGeometry.Distinctions.LeastQuestionSet
import GaloisForLFunctions.HTGeometry.Distinctions.ThresholdNormalForm

/-!
# Maps preserving only the least collection of questions

Each test asks whether one atom is present. The transpose
of a map preserving these tests acts on the atoms in the
opposite direction. It is necessarily surjective.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Bases

open Loss Elementary Incidence Incidence.Changes
open Incidence.Unions
open Incidence.Unions.Atoms (inclusion points)

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
  {x y : B} {i j : Item B} {p q r : Point B} {σ τ : Item B → Item B}
  {α : Item B → Item C} {f : Point C → Point B} {g : Point B → Point B}

def question (p : Point B) := {i : Item B | p.val ≤ i.val}

def basic (B : Type*) [BooleanAlgebra B] := Set.range (question (B := B))

theorem question_eq (p : Point B) :
    question p = yes (forget p.valᶜ) := Set.ext fun _ => (test_of_atom p.property).symm

theorem basic_eq (h : Ample B) : basic B = table (singles B) := by
  ext A
  constructor
  · rintro ⟨p,rfl⟩
    rw [question_eq,visible h]
    exact ⟨⟨_,p.property,rfl⟩,wide.mpr (h.other p.property),
      not_total (missing h p.property)⟩
  rintro ⟨⟨_,⟨a,p,rfl⟩,rfl⟩,_⟩
  exact ⟨⟨a,p⟩,question_eq _⟩

theorem at_missing (h : Ample B) :
    missing h p.property ∈ question q ↔ q ≠ p := by
  change q.val ≤ p.valᶜ ↔ _
  rw [← not_iff_not,← atom_membership p.property,q.property.le_iff_eq p.property.1,
    not_not,eq_comm,Subtype.ext_iff]

theorem separate (h : Ample B) : Function.Injective (question (B := B)) := by
  intro p q t
  by_contra n
  have k := (at_missing (p := p) (q := q) h).mpr (Ne.symm n)
  rw [← t,at_missing h] at k
  exact k rfl

def Transposes (α : Item B → Item C) (f : Point C → Point B) :=
  ∀ i p, p.val ≤ (α i).val ↔ (f p).val ≤ i.val

theorem Transposes.preimage (k : Transposes α f) (p : Point C) :
    α ⁻¹' question p = question (f p) := Set.ext fun i => k i p

theorem sparse_maps (h : Ample B) :
    Preserves (basic B) (basic C) α ↔ ∃! f, Transposes α f := by
  constructor
  · intro a
    have r (p : Point C) : ∃ q, question q = α ⁻¹' question p :=
      a _ (Set.mem_range_self p)
    let f := fun p => (r p).choose
    have t (p : Point C) : question (f p) = α ⁻¹' question p := (r p).choose_spec
    refine ⟨f,?_,fun g k => funext fun p => separate h ((k.preimage p).symm.trans (t p).symm)⟩
    intro i p
    change i ∈ α ⁻¹' question p ↔ i ∈ question (f p)
    rw [t]
  rintro ⟨f,a,_⟩ _ ⟨p,rfl⟩
  exact ⟨_,(a.preimage p).symm⟩

theorem Transposes.onto [IsAtomic C] (h : Ample B) (k : Transposes α f) :
    Function.Surjective f := by
  intro p
  by_contra n
  let j := α (missing h p.property)
  apply j.property.2
  apply top_unique
  apply inclusion.mp
  intro r _
  exact (k _ _).mpr ((at_missing h).mpr (show f r ≠ p from fun e => n ⟨_,e⟩))

theorem Transposes.reflects [IsAtomic B] [IsAtomic C] (k : Transposes α f) (i j : Item B) :
    α i ≤ α j ↔ i ≤ j := by
  have h : Ample B := ⟨_,i.property⟩
  constructor
  · intro m
    apply inclusion.mp
    intro p
    obtain ⟨q,rfl⟩ := k.onto h p
    exact fun t => (k j q).mp (((k i q).mpr t).trans m)
  intro m
  apply inclusion.mp
  exact fun p t => (k j p).mpr (((k i p).mp t).trans m)

#print axioms question_eq
#print axioms basic_eq
#print axioms at_missing
#print axioms separate
#print axioms sparse_maps
#print axioms Transposes.onto
#print axioms Transposes.reflects

end Statements.Readings.Bases

end GaloisForLFunctions.HTGeometry.Distinctions
