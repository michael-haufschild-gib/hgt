import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ExceptionalCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.HaarBound
import GaloisForLFunctions.HTGeometry.StaticLocalLaboratoryComplexityGrowthLaw

/-! # Haar measure of compressed phase tests -/

open Matrix MeasureTheory Set Finset
open scoped ENNReal Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section

def chordTest (w : ℂ) (x : ℝ) : Set UnitAddCircle :=
  {z | ‖(z.toCircle:ℂ)-w‖≤zeroGateArcTolerance x}

theorem closed_chordTest (w : ℂ) (x : ℝ) : IsClosed (chordTest w x) := by
  apply isClosed_le _ continuous_const
  fun_prop

/-- The one-coordinate arc bound is the one-dimensional case of the
sharp Haar operator-ball inequality. -/
theorem chordTest_mass (w : ℂ) (hw : ‖w‖=1) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    volume.real (chordTest w x)≤x := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let C : Matrix Unit Unit ℂ := diagonal (fun _ => w)
  have hC : C∈unitary _ := StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ (fun _ => hw)
  have he := (measurePreserving_eval (fun _ : Unit => (volume : Measure UnitAddCircle)) ()).measure_preimage
    (closed_chordTest w x).measurableSet.nullMeasurableSet
  have hpre : (fun z : UnitAddTorus Unit => z ()) ⁻¹' chordTest w x =
      {z : UnitAddTorus Unit | ‖C-UnitaryBalls.packet z‖≤zeroGateArcTolerance x} := by
    ext z
    have hmat : C-UnitaryBalls.packet z=(w-(z ()).toCircle:ℂ) • (1:Matrix Unit Unit ℂ) := by
      ext i j
      cases i
      cases j
      simp [C,UnitaryBalls.packet]
    change (‖((z ()).toCircle:ℂ)-w‖≤_) ↔ _
    simp only [mem_setOf_eq,hmat,norm_smul,norm_one,mul_one,norm_sub_rev w]
  change volume ((fun z : UnitAddTorus Unit => z ()) ⁻¹' chordTest w x)=_ at he
  rw [hpre] at he
  have hh := he.symm.le.trans (UnitaryBalls.volume_fixed_unitary_ball hC hx)
  simp only [Fintype.card_unit,pow_one] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hx.1)

/-- Allowing h erroneous phase readings incurs the soft penalty τ^(-h)
at every weight 0 < τ ≤ 1. -/
theorem exceptional_chord_mass {I : Type*} [Fintype I] (w : I → ℂ) (hw : ∀ i, ‖w i‖=1)
    {x τ : ℝ} (hx : x∈Ico (0:ℝ) 1) (hτ : 0<τ) (hτ₁ : τ≤1) (h : ℕ) :
    τ^h*volume.real (fewMisses (fun i => chordTest (w i) x) h)≤(x+τ)^Fintype.card I := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  exact few_misses_mass volume _ (fun i => (closed_chordTest _ _).measurableSet)
    (fun i => chordTest_mass (w i) (hw i) hx) hτ hτ₁ h

#print axioms exceptional_chord_mass
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
