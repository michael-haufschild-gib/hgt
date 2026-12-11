import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Closed parity cells of the relative spectral windings -/

open Set
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels

/-- The sign of the cosine at half the relative angle records the parity
of the closest winding integer. Both signs qualify at a half-integer tie. -/
def cell {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) : Set ℝ :=
  {t | ∀ j, 0 ≤ (if x j then -1 else 1 : ℝ) * Real.cos (t*w j/2)}

theorem closed_cell {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) : IsClosed (cell w x) := by
  rw [show cell w x = ⋂ j, {t : ℝ | 0 ≤ (if x j then -1 else 1 : ℝ)*Real.cos (t*w j/2)} by
    ext t; simp only [cell,Set.mem_setOf_eq,Set.mem_iInter]]
  apply isClosed_iInter
  intro j
  exact isClosed_le continuous_const (continuous_const.mul
    (Real.continuous_cos.comp ((continuous_id.mul continuous_const).div_const 2)))

/-- At least one winding label occurs at every date, including tie dates. -/
theorem exists_cell {d : ℕ} (w : Fin d → ℝ) (t : ℝ) :
    ∃ x : Fin d → Bool, t ∈ cell w x := by
  classical
  refine ⟨fun j => decide (Real.cos (t*w j/2)<0),?_⟩
  intro j
  by_cases h : Real.cos (t*w j/2)<0
  · simp [h,h.le]
  · simp [h,le_of_not_gt h]

end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
