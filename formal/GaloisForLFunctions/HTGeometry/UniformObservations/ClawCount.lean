import GaloisForLFunctions.HTGeometry.UniformObservations.Crossing
import GaloisForLFunctions.HTGeometry.UniformObservations.ReversiblePairs
import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnDefect

/-!
# Counting the obstructions at one point

An ordered claw has one distinguished leaf and an ordered pair of the
other two. The opposite pair of those two consists of the centre and
a far vertex. The distinguished leaf and that far vertex form a
crossing. Each crossing is counted twice, one for each order.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {o x y z : E}

def claws (N : Set (Set E)) (o : E) :=
  univ.filter fun p : E × E × E => Claw N o p.1 p.2.1 p.2.2

def countCrossing (N : Set (Set E)) (o x y : E) : ℝ := if Crossing N o x y then 1 else 0

theorem no_claws_iff (N : Set (Set E)) (o : E) :
    (claws N o).card = 0 ↔ ∀ x a b, ¬ Claw N o x a b := by
  rw [claws,card_eq_zero,filter_eq_empty_iff]
  exact ⟨fun h x a b => h (mem_univ (x,a,b)),fun h t _ => h t.1 t.2.1 t.2.2⟩

namespace Activation.Pairs

variable (p : Pairs N)

theorem crosses (o x : E) (t : E × E) :
    Claw N o x (p.perm t).1 (p.perm t).2 ↔
      t.1 = o ∧ Crossing N o x t.2 ∨ t.2 = o ∧ Crossing N o x t.1 := by
  have r : Related N t (p.perm t) := p.turns t
  rcases r with ⟨u,e⟩|⟨n,g,_⟩
  · rw [← e]
    constructor
    · exact fun h => (h.2.2.2.1 u).elim
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact (h.2.1 (k ▸ u)).elim
      exact (h.2.1 (k ▸ u.flip)).elim
  · have q := p.reciprocal n g
    constructor
    · intro h
      rcases (g.2 o).mp ⟨h.2.1.flip,h.2.2.1⟩ with e|e
      · subst o
        exact .inl ⟨rfl,(crossing_iff_claw q g.1).mpr h⟩
      · subst o
        exact .inr ⟨rfl,(crossing_iff_claw q.flip g.1).mpr h⟩
    · rintro (⟨e,h⟩|⟨e,h⟩)
      · subst o
        exact (crossing_iff_claw q g.1).mp h
      · subst o
        exact (crossing_iff_claw q.flip g.1).mp h

theorem split_claw (o x : E) (t : E × E) :
    (if Claw N o x (p.perm t).1 (p.perm t).2 then (1 : ℝ) else 0) =
      (if t.1 = o then countCrossing N o x t.2 else 0) +
      (if t.2 = o then countCrossing N o x t.1 else 0) := by
  have same : ¬ Crossing N o x o := fun h => h.2.1 (.inl rfl)
  rw [p.crosses]
  by_cases e : t.1 = o <;> by_cases f : t.2 = o <;>
    simp only [countCrossing,e,f,same,if_true,if_false,true_and,false_and,
      or_false,false_or,zero_add,add_zero]

include p in
theorem claw_count (o : E) :
    ((claws N o).card : ℝ) = 2 * ∑ t : E × E, countCrossing N o t.1 t.2 := by
  rw [claws,← sum_boole,Fintype.sum_prod_type,Fintype.sum_prod_type',Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  let val := fun t : E × E => if Claw N o x t.1 t.2 then (1 : ℝ) else 0
  change (∑ t : E × E, val t) = _
  rw [← Equiv.sum_comp p.perm val]
  simp only [val,p.split_claw,sum_add_distrib,Fintype.sum_prod_type]
  rw [sum_comm (f := fun a b => if a = o then countCrossing N o x b else 0)]
  simp only [sum_ite_eq',mem_univ,if_true,two_mul]

end Activation.Pairs

#print axioms no_claws_iff
#print axioms Activation.Pairs.crosses
#print axioms Activation.Pairs.claw_count

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
