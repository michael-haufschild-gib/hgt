import GaloisForLFunctions.HTGeometry.Distinctions.InclusionOfReadings

/-!
# A predicate for each unlabelled item

The nonconstant regional table carries an intrinsic matching
of the items with the predicates. Under this matching strict
comparison with the complementary region is symmetric, and
an item never belongs to its own predicate.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

def family (B : Type*) [BooleanAlgebra B] := table (Set.range (forget (B := B)))

def row (i : Item B) := yes (forget i.val)

theorem member : i ∈ row j ↔ j.valᶜ < i.val := erasure

theorem transpose (i j : Item B) : i ∈ row j ↔ j ∈ row i := by
  rw [member,member,← compl_lt_compl_iff_lt (x := j.valᶜ),compl_compl]

theorem no_diagonal (i : Item B) : i ∉ row i := by
  intro t
  have l := (member.mp t).le
  exact i.property.2 (top_unique (sup_compl_eq_top.ge.trans (sup_le le_rfl l)))

theorem row_subset (i j : Item B) : row i ⊆ row j ↔ i ≤ j :=
  regional_order ⟨_,i.property⟩ i j

theorem ordered (i j : Item B) :
    (∀ k, i ∈ row k → j ∈ row k) ↔ i ≤ j := by
  simp only [transpose i,transpose j]
  exact row_subset i j

theorem unique_row : Function.Injective (row (B := B)) :=
  fun i j t => le_antisymm ((row_subset i j).mp t.le) ((row_subset j i).mp t.ge)

theorem row_mem (i : Item B) : row i ∈ family B :=
  (visible ⟨_,i.property⟩).mpr ⟨Set.mem_range_self i.val,wide.mpr i.property.1,not_total i⟩

theorem rows : Set.range (row (B := B)) = family B := by
  ext D
  constructor
  · rintro ⟨i,rfl⟩; exact row_mem i
  rintro ⟨⟨_,⟨r,rfl⟩,rfl⟩,a,b⟩
  have p : Wide r := wide.mp fun e => a (by rw [e,blank])
  have q : r ≠ ⊤ := fun e => b (by rw [e,total])
  exact ⟨⟨r,p,q⟩,rfl⟩

def matching (B : Type*) [BooleanAlgebra B] : Item B ≃o family B :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun i : Item B =>
    (⟨row i,row_mem i⟩ : family B)) row_subset)
    (by
      intro D
      obtain ⟨i,t⟩ := (show D.val ∈ Set.range row by rw [rows]; exact D.property)
      exact ⟨i,Subtype.ext t⟩)

theorem matched (i : Item B) : (matching B i).val = row i := rfl

theorem row_relabel (t : Extends e f) (i : Item B) :
    e '' row i = row (e i) := by
  rw [row,row,t.read,lifted f,t]

#print axioms transpose
#print axioms no_diagonal
#print axioms ordered
#print axioms unique_row
#print axioms rows
#print axioms matching
#print axioms row_relabel

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
