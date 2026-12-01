import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.PhysicalDates
import GaloisForLFunctions.HTGeometry.JointHardEventMeasurability
import Mathlib.Analysis.Convex.Integral

/-! # Physical averaging in operator space -/

open Set Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Interval
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation
open private back from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitMean
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type) := Matrix I I ℂ

private def entry (V : unitary (Mat I)) (i j : I) : Mat I →L[ℝ] ℂ :=
  let L : Mat I →ₗ[ℝ] ℂ := {
    toFun := fun Y => inBasis V Y i j
    map_add' := fun X Y => by simp only [inBasis,mul_add,add_mul,Matrix.add_apply]
    map_smul' := fun t Y => by simp only [inBasis,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]; rfl }
  L.mkContinuous 1 fun Y => by
    change ‖inBasis V Y i j‖≤1*‖Y‖
    rw [one_mul]
    exact (norm_entry_le_l2_opNorm (inBasis V Y) i j).trans_eq (l2_opNorm_unitary_conj_eq V.2 Y)

/-- A physical conjugate on the symmetric interval; the two dates have
opposite signs and use the same frozen generator. -/
def transported (H : selfAdjoint (Mat I)) (T : ℝ) (Y : Mat I) (u : ℝ) :=
  unitaryEvolution H.val (-(T*(2*u-1)))*Y*unitaryEvolution H.val (T*(2*u-1))

private theorem continuous_transport (H : selfAdjoint (Mat I)) (T : ℝ) (Y : Mat I) :
    Continuous (transported H T Y) := by
  have hU : Continuous (unitaryEvolution H.val) := continuous_unitaryEvolution.comp (continuous_const.prodMk continuous_id)
  exact ((hU.comp (by fun_prop : Continuous (fun u : ℝ => -(T*(2*u-1))))).mul continuous_const).mul
    (hU.comp (by fun_prop : Continuous (fun u : ℝ => T*(2*u-1))))

/-- The integral formula in any specified diagonalization also permits
a change of selected energy values while keeping all eigenlines fixed. -/
theorem laboratory_integral_in_basis (H : selfAdjoint (Mat I)) (V : unitary (Mat I))
    (E : I → ℝ) (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ))) (T : ℝ) (Y : Mat I) :
    laboratoryWindow V E T Y=∫ u in (0:ℝ)..1, transported H T Y u := by
  have hi := (continuous_transport H T Y).intervalIntegrable (μ:=volume) 0 1
  have hb : Function.Injective (inBasis V⁻¹) := by
    apply Function.LeftInverse.injective (g:=inBasis V)
    intro B
    simpa only [inv_inv] using back V⁻¹ B
  apply hb
  ext i j
  have hentry := (entry V⁻¹ i j).intervalIntegral_comp_comm hi
  change (∫ u in (0:ℝ)..1, inBasis V⁻¹ (transported H T Y u) i j)=
    inBasis V⁻¹ (∫ u in (0:ℝ)..1, transported H T Y u) i j at hentry
  refine Eq.trans ?_ hentry
  change inBasis V⁻¹ (inBasis V _) i j=_
  rw [back,window_entry]
  have hs (t : ℝ) : inBasis V⁻¹ (unitaryEvolution H.val t)=
      diagonal (fun l => Complex.exp (-(Complex.I*((t:ℂ)*(E l:ℂ))))) := by
    rw [hH]
    change inBasis V⁻¹ (unitaryEvolution (V.val*diagonal (fun i => (E i:ℂ))*star V.val) t)=_
    rw [unitaryEvolution_conj_diagonal _ V.2]
    exact back V _
  apply intervalIntegral.integral_congr
  intro u _
  have hm (t : ℝ) : inBasis V⁻¹ (unitaryEvolution H.val (-t)*Y*unitaryEvolution H.val t)=
      (inBasis V⁻¹ (unitaryEvolution H.val (-t))*inBasis V⁻¹ Y)*inBasis V⁻¹ (unitaryEvolution H.val t) := by
    rw [inBasis_mul,inBasis_mul]
  simp only [transported,hm,hs,Matrix.mul_diagonal,Matrix.diagonal_mul]
  let z := inBasis V⁻¹ Y i j
  change Complex.exp _*z=Complex.exp _*z*Complex.exp _
  rw [mul_right_comm _ z,←Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The time average belongs to every closed convex set which contains
all of its physical samples. -/
theorem laboratory_mem_in_basis (H : selfAdjoint (Mat I)) (V : unitary (Mat I))
    (E : I → ℝ) (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ))) (T : ℝ) (Y : Mat I) {S : Set (Mat I)}
    (hS : Convex ℝ S) (hcl : IsClosed S) (h : ∀ u∈Icc (0:ℝ) 1, transported H T Y u∈S) :
    laboratoryWindow V E T Y∈S := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  rw [laboratory_integral_in_basis H V E hH,intervalIntegral.integral_of_le zero_le_one]
  apply hS.integral_mem (μ:=μ) hcl
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => h u ⟨hu.1.le,hu.2⟩
  · exact ((continuous_transport H T Y).intervalIntegrable (μ:=volume) 0 1).1

#print axioms laboratory_mem_in_basis
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
