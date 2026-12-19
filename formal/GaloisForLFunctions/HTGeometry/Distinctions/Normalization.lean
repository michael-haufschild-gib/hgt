import GaloisForLFunctions.HTGeometry.Distinctions.RecognitionOfBlocks

/-!
# Normalizing arbitrary constraints by all free regions

Replace a set of feasible statements by all statements which
meet every nonzero freely replaceable region. Whenever least
free regions exist this leaves exactly the same regions free.
It is an idempotent and a complete invariant of that freedom.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

def normalize (D : Set B) := {x | Hits D x}

theorem image (h : u.Keeps = Free D) : normalize D = full u := by
  ext x
  rw [normalize,Set.mem_setOf_eq,← touches,← h,full_iff]
  exact ⟨Least.image,fun a => a ▸ least_kept _ _⟩

theorem canonical (h : Bounds (Free D)) :
    ∃! u : Loss B, u.Keeps = Free D ∧ full u = normalize D := by
  obtain ⟨u,a,t⟩ := (presentation D).mpr h
  exact ⟨u,⟨a,(image a).symm⟩,fun _ g => t _ g.1⟩

theorem same_free (h : Bounds (Free D)) : Free (normalize D) = Free D := by
  obtain ⟨u,a,_⟩ := (presentation D).mpr h
  rw [image a,← a]
  exact funext fun _ => propext free

theorem twice (h : Bounds (Free D)) : normalize (normalize D) = normalize D := by
  ext x
  rw [normalize,Set.mem_setOf_eq,← touches,same_free h,touches]
  rfl

theorem complete (h : Bounds (Free D)) (k : Bounds (Free E)) :
    normalize D = normalize E ↔ Free D = Free E := by
  constructor
  · intro a
    rw [← same_free h,a,same_free k]
  intro a
  ext x
  change Hits D x ↔ Hits E x
  rw [← touches,← touches,a]

theorem normalized : (∃ u : Loss B, D = full u) ↔
    Bounds (Free D) ∧ D = normalize D := by
  rw [← show (∃! u : Loss B, D = full u) ↔ Bounds (Free D) ∧ D = normalize D from truth_class]
  exact ⟨by rintro ⟨u,h⟩; exact ⟨u,h,fun v q => faithful (q.symm.trans h)⟩,ExistsUnique.exists⟩

theorem finite_normalization [Finite B] (D E : Set B) :
    normalize (normalize D) = normalize D ∧
    Free (normalize D) = Free D ∧
    (normalize D = normalize E ↔ Free D = Free E) :=
  ⟨twice (free_bounds D),same_free (free_bounds D),complete (free_bounds D) (free_bounds E)⟩

#print axioms canonical
#print axioms same_free
#print axioms twice
#print axioms complete
#print axioms normalized
#print axioms finite_normalization

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
