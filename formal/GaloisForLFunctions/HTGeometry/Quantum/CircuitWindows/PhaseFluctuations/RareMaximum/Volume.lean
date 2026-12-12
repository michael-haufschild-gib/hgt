import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Real

/-! # A volume obstruction in the operator unit ball -/

open Matrix MeasureTheory Metric Set Module
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section

/-- Even external centers cannot cover the complex matrix ball
unless their total volume reaches that of the ball. -/
theorem uncovered {r : ℕ} {A : Type} [Fintype A]
    (X : A → Matrix (Fin r) (Fin r) ℂ)
    (h : (Fintype.card A:ℝ)*(3/4)^(r*r*2) < 1) :
    ∃ Y : Matrix (Fin r) (Fin r) ℂ, ‖Y‖ ≤ 1 ∧ ∀ i, 3/4 < ‖Y-X i‖ := by
  let E := Matrix (Fin r) (Fin r) ℂ
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ := (Measure.addHaar : Measure E)
  let B := ball (0:E) 1
  let U (i : A) := closedBall (X i) (3/4)
  have hpos : 0 < μ.real B := ENNReal.toReal_pos
    (Metric.measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hd : finrank ℝ E = r*r*2 := by
    unfold E
    rw [Module.finrank_matrix,Fintype.card_fin,Complex.finrank_real_complex]
  have hu (i : A) : μ.real (U i) = (3/4)^(r*r*2)*μ.real B :=
    (μ.addHaar_real_closedBall (X i) (by norm_num : 0 ≤ (3/4:ℝ))).trans (by rw [hd])
  by_contra! hn
  have hsub : B ⊆ ⋃ i, U i := by
    intro Y hY
    have hy : ‖Y‖ ≤ 1 := by
      rw [mem_ball,dist_zero_right] at hY
      exact hY.le
    obtain ⟨i,hi⟩ := hn Y hy
    exact mem_iUnion.mpr ⟨i,by unfold U; rw [mem_closedBall,dist_eq_norm]; exact hi⟩
  have hc : IsCompact (⋃ i, U i) := isCompact_iUnion fun i => isCompact_closedBall _ _
  have ht := (measureReal_mono (μ:=μ) hsub hc.measure_ne_top).trans
    ((measureReal_iUnion_fintype_le U).trans (Finset.sum_le_sum (fun i _ => (hu i).le)))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc] at ht
  exact (show (Fintype.card A:ℝ)*(3/4)^(r*r*2)*μ.real B < μ.real B from
    (mul_lt_mul_of_pos_right h hpos).trans_eq (one_mul _)).not_ge ht

#print axioms uncovered
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
