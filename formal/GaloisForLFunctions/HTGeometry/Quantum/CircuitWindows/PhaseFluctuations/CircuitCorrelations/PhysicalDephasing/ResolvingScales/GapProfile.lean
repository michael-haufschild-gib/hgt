import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.SeparatedLevels

/-! # Resolving a spectrum after moving the fewest possible levels -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem discard_exists (E : I → ℝ) (g : ℝ) :
    ∃ r : ℕ, ∃ S : Finset I, S.card=r ∧ ∀ i∉S, ∀ j∉S, i≠j → g≤|E i-E j| :=
  ⟨_,univ,rfl,fun i hi => (hi (mem_univ i)).elim⟩

/-- Minimum number of energies to remove to leave a spacing of at least g. -/
def unresolvedCount (E : I → ℝ) (g : ℝ) := Nat.find (discard_exists E g)

/-- Keep an optimal separated subset and place every other energy on
a distinct rung above the original spectrum. -/
theorem retuned_levels (E : I → ℝ) {g : ℝ} (hg : 0<g) :
    ∃ (S : Finset I) (F : I → ℝ), S.card=unresolvedCount E g ∧
      (∀ i∉S, F i=E i) ∧ ∀ i j, i≠j → g≤|F i-F j| := by
  obtain ⟨S,hcard,hsep⟩ := Nat.find_spec (discard_exists E g)
  let M := univ.sup' univ_nonempty E
  let n (i : I) := ((Fintype.equivFin I) i).val
  let f (i : I) := M+g*((n i:ℝ)+1)
  let F (i : I) := if i∈S then f i else E i
  have hfar (i j : I) : g≤f i-E j := by
    have hM : E j≤M := le_sup' E (mem_univ j)
    dsimp only [f]
    linarith only [hM,mul_nonneg hg.le (Nat.cast_nonneg (α:=ℝ) (n i))]
  have hstep (i j : I) (h : n i < n j) : g≤f j-f i := by
    have h' : (n i:ℝ)+1≤n j := by exact_mod_cast (show n i+1≤n j from h)
    dsimp only [f]
    linarith only [mul_le_mul_of_nonneg_left h' hg.le]
  refine ⟨S,F,hcard,fun i hi => if_neg hi,?_⟩
  intro i j hij
  by_cases hi : i∈S <;> by_cases hj : j∈S
  · have hn : n i≠n j := fun h => hij ((Fintype.equivFin I).injective (Fin.ext h))
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hstep i j h).trans ((le_abs_self _).trans_eq (by simp [F,hi,hj,abs_sub_comm]))
    · exact (hstep j i h).trans ((le_abs_self _).trans_eq (by simp [F,hi,hj]))
  · simpa only [F,if_pos hi,if_neg hj] using (hfar i j).trans (le_abs_self _)
  · rw [abs_sub_comm]
    simpa only [F,if_neg hi,if_pos hj] using (hfar j i).trans (le_abs_self _)
  · simpa only [F,if_neg hi,if_neg hj] using hsep i hi j hj hij

#print axioms retuned_levels
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
