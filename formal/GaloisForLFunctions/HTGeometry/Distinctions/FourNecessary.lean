import GaloisForLFunctions.HTGeometry.Distinctions.InteractionExamples

/-!
# Four inputs are necessary

In priority order 0,1,2,3 use the path 0,2,1,3. Every
three-input restriction factors through binary operations.
The original operation does not.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

namespace BinaryFactors

def fourOrder : Orders (Fin 4) :=
  ⟨[0,1,2,3],by
    constructor
    · decide
    intro i
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega⟩

theorem priority_four (i j : Fin 4) : i ∈ earlier fourOrder.val j ↔ i < j := by
  have h : earlier [] j = ∅ := by rw [earlier,prior,letters_nil]
  simp only [fourOrder,precedes_cons,h,Set.notMem_empty,or_false]
  omega

def path (i j : Fin 4) :=
  (i.val < 2 ∧ 2 ≤ j.val ∧ j.val ≤ i.val + 2) ∨
  (j.val < 2 ∧ 2 ≤ i.val ∧ i.val ≤ j.val + 2)

theorem sharp : ∃ T : Good (Fin 4), (∀ B : Set (Fin 4), B.ncard ≤ 3 → BinaryMade T B) ∧
    ¬ Cascade T Set.univ := by
  obtain ⟨T,t,h⟩ := realize fourOrder path (fun _ _ e => Or.symm e) (by
    intro i
    unfold path
    omega)
  refine ⟨T,?_,?_⟩
  · have s : ∀ r, ¬ HasThree T r Set.univ := by
      rintro r ⟨i,_,j,_,k,_,a,b,u,v,w⟩
      unfold precedes at a b
      rw [t,priority_four] at a b
      unfold Color at u v w
      rw [h] at u v w
      unfold path at u v w
      by_cases l : r
      · have f := u.not.mpr (not_not.mpr l)
        have g := v.not.mpr (not_not.mpr l)
        have q := w.mpr l
        omega
      have f := u.mpr l
      have g := v.mpr l
      omega
    exact fun B => three_test.mpr s B (Set.subset_univ _)
  intro c
  apply (c.binary.clear True).2
  refine ⟨0,trivial,2,trivial,1,trivial,3,trivial,?_⟩
  simp only [Four,Color,h,path]
  decide

#print axioms priority_four
#print axioms sharp

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
