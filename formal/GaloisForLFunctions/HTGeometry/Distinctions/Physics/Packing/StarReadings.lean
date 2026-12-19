import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.PairEnergies
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.SmallRows

/-!
# Star subsets as configurations of a qubit register

Put one side of a bipartite graph on the first N wires and the other
on the next N. Occupying just one left vertex reads any subset sum
of the edge coefficients in its row. Remaining wires are spectators.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset

variable {N n : ℕ}

def left (b : 2*N ≤ n) (i : Fin N) : Fin n := ⟨i.val,by omega⟩

def right (b : 2*N ≤ n) (j : Fin N) : Fin n := ⟨N+j.val,by omega⟩

private theorem distinct (b : 2*N ≤ n) (i j : Fin N) : left b i ≠ right b j := by
  intro h
  have e : i.val = N+j.val := congrArg Fin.val h
  omega

def edgeAt (b : 2*N ≤ n) (e : Edge N) := ({left b e.1,right b e.2} : Finset (Fin n))

theorem edgeAt_two (b : 2*N ≤ n) (e : Edge N) : (edgeAt b e).card = 2 :=
  card_pair (distinct b _ _)

private def starRow (b : 2*N ≤ n) (i : Fin N) (S : Finset (Fin N)) (x : Fin n) :=
  decide (x = left b i ∨ ∃ j ∈ S, x = right b j)

private theorem star_active (b : 2*N ≤ n) (i : Fin N) (S : Finset (Fin N))
    (r j : Fin N) : edgeAt b (r,j) ⊆ active (starRow b i S) ↔ r = i ∧ j ∈ S := by
  have l : left b r = left b i ↔ r = i :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin n => x.val) h),by rintro rfl; rfl⟩
  have a (k : Fin N) : right b j = right b k ↔ j = k := by
    refine ⟨fun h => ?_,by rintro rfl; rfl⟩
    have e : N+j.val = N+k.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  simp [edgeAt,insert_subset_iff,starRow,l,a,distinct,(distinct b i j).symm]

theorem star_value (b : 2*N ≤ n) (c : Edge N → ℝ) (i : Fin N) (S : Finset (Fin N)) :
    ∃ x, pairEnergy (edgeAt b) c x = ∑ j ∈ S, c (i,j) := by
  refine ⟨starRow b i S,?_⟩
  rw [pairEnergy,Fintype.sum_prod_type,sum_eq_single i]
  · simp only [star_active,true_and]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  · intro r _ ne
    exact sum_eq_zero fun j _ => if_neg fun h => ne ((star_active b i S r j).mp h).1
  exact fun h => (h (mem_univ _)).elim

#print axioms edgeAt_two
#print axioms star_value

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
