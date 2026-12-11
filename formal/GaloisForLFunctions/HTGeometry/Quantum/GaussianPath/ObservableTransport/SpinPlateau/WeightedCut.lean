import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # A cut carrying half the off-diagonal mass at every vertex -/
open Finset
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
noncomputable section

/-- Maximizing the total crossing weight makes every single-vertex flip
unprofitable. This forces the local half-mass bound on both sides. -/
theorem exists_local_half_cut {I : Type*} [Fintype I] (w : I→I→ℝ) (hw : ∀ i j, w i j=w j i) :
    ∃ b : I→Bool, ∀ i, (∑ j, w i j)-w i i ≤ 2*∑ j, if b i=b j then 0 else w i j := by
  classical
  let E (b : I→Bool) (i j : I) := if b i=b j then 0 else w i j
  let score (b : I→Bool) := ∑ i, ∑ j, E b i j
  obtain ⟨b,_,hb⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨b,fun i => ?_⟩
  let T := univ.erase i
  let c := Function.update b i (!(b i))
  have split (g : I→ℝ) : ∑ j, g j=(∑ j∈T, g j)+g i := (sum_erase_add _ _ (mem_univ i)).symm
  have cs (j : I) (hj : j∈T) : c j=b j := Function.update_of_ne (ne_of_mem_erase hj) _ _
  have symm (g : I→Bool) (j : I) : E g j i=E g i j := by
    by_cases he : g i=g j
    · simp only [E,if_pos he,if_pos he.symm]
    · simp only [E,if_neg he,if_neg (Ne.symm he),hw j i]
  have decomp (g : I→Bool) : score g=2*(∑ j∈T, E g i j)+(∑ a∈T, ∑ j∈T, E g a j) := by
    have row (a : I) : (∑ j, E g a j)=(∑ j∈T, E g a j)+E g i a := by rw [split (E g a),symm g a]
    change (∑ a, ∑ j, E g a j)=_
    rw [split (fun a => ∑ j, E g a j)]
    simp_rw [row]
    rw [sum_add_distrib, show E g i i=0 from if_pos rfl,add_zero]
    linarith
  have same : (∑ a∈T, ∑ j∈T, E c a j)=∑ a∈T, ∑ j∈T, E b a j := by
    exact sum_congr rfl fun a ha => sum_congr rfl fun j hj => by simp only [E,cs a ha,cs j hj]
  have flipped : (∑ j∈T, E c i j)+(∑ j∈T, E b i j)=∑ j∈T, w i j := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    dsimp only [E]
    rw [cs j hj,show c i= !(b i) from Function.update_self _ _ _]
    cases b i <;> cases b j <;> simp
  have hmax := hb c (mem_univ _)
  rw [decomp c,decomp b,same] at hmax
  change (∑ j, w i j)-w i i≤2*∑ j, E b i j
  rw [split (w i),split (E b i),show E b i i=0 from if_pos rfl,add_zero]
  linarith only [hmax,flipped]

#print axioms exists_local_half_cut
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
