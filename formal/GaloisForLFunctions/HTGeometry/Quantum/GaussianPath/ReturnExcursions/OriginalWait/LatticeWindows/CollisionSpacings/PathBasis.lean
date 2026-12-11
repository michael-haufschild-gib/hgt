import GaloisForLFunctions.HTGeometry.TemporalDimensionInteractionMultiplicationLaw

/-! # The energy-gap module in collision and adjacent-spacing coordinates -/

open Set
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
noncomputable section

/-- The oriented energy difference along one edge of the ordered path remaining
when the first colliding level is omitted. -/
def edgeGap {I : Type*} {m : ℕ} {a : I} (w : I → ℝ)
    (e : Fin (m+1) ≃ {i : I // i ≠ a}) (j : Fin m) : ℝ :=
  w (e j.succ).val - w (e j.castSucc).val

/-- The transverse frequency in units of the colliding pair's gap. -/
def direction {I : Type*} {m : ℕ} {a : I} (w : I → ℝ) (b : I)
    (e : Fin (m+1) ≃ {i : I // i ≠ a}) (j : Fin m) : ℝ := edgeGap w e j / (w a-w b)

/-- The colliding edge and the remaining path edges generate every pair gap,
including integrally. The assertion holds in every scalar module on ℝ. -/
theorem path_span (R : Type*) [Ring R] [Module R ℝ] {I : Type*} {m : ℕ} {a b : I}
    (w : I → ℝ) (hba : b ≠ a) (e : Fin (m+1) ≃ {i : I // i ≠ a}) :
    Submodule.span R (range (Fin.cons (w a-w b) (edgeGap w e))) =
      Submodule.span R (range (fun p : I×I => w p.1-w p.2)) := by
  let L := Submodule.span R (range (Fin.cons (w a-w b) (edgeGap w e)))
  have edge (j : Fin m) : edgeGap w e j ∈ L :=
    Submodule.subset_span ⟨j.succ, Fin.cons_succ ..⟩
  have path (j : Fin (m+1)) : w (e j).val-w (e 0).val ∈ L := by
    induction j using Fin.induction with
    | zero => simpa only [sub_self] using L.zero_mem
    | succ i ih =>
      have h := L.add_mem (edge i) ih
      simpa only [edgeGap,sub_add_sub_cancel] using h
  have other (i : I) (hi : i ≠ a) : w i-w (e 0).val ∈ L := by
    simpa only [Equiv.apply_symm_apply] using path (e.symm ⟨i,hi⟩)
  have allGap (i : I) : w i-w (e 0).val ∈ L := by
    by_cases hi : i=a
    · subst i
      have h : w a-w b ∈ L := Submodule.subset_span ⟨0,Fin.cons_zero ..⟩
      simpa only [sub_add_sub_cancel] using L.add_mem h (other b hba)
    · exact other i hi
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    induction i using Fin.cases with
    | zero => exact ⟨(a,b),rfl⟩
    | succ j => exact ⟨((e j.succ).val,(e j.castSucc).val),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change w i-w j ∈ L
    simpa only [sub_sub_sub_cancel_right] using L.sub_mem (allGap i) (allGap j)

#print axioms path_span
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
