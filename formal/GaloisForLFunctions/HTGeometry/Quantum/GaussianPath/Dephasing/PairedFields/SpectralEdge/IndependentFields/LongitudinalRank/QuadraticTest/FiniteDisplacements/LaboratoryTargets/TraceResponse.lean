import GaloisForLFunctions.HTGeometry.TwoTimeDuhamelObserverCoercivityLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.LocalTrace

/-! # Conserved weighted trace of a physical field response -/

open NormedSpace Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets
open SpectralGapMass.Bulk.SparseProbes
noncomputable section
local instance {N : ℕ} : CStarAlgebra (Matrix (Fin N→Bool) (Fin N→Bool) ℂ) where

/-- Pairing with any conserved matrix removes all conjugations in the
Duhamel derivative, even when the perturbing observable does not commute
with the generator. -/
theorem conserved_duhamel_trace {N : ℕ} (R X P : Matrix (Fin N→Bool) (Fin N→Bool) ℂ) (hc : Commute R X) (t : ℝ) :
    regTrace (R*duhamelConjugationPrimitive X P t)=(t:ℂ)*regTrace (R*P) := by
  let L : Matrix (Fin N→Bool) (Fin N→Bool) ℂ →L[ℂ] ℂ :=
    ((Matrix.traceLinearMap (Fin N→Bool) ℂ ℂ).comp (LinearMap.mulLeft ℂ R)).toContinuousLinearMap
  have point (s : ℝ) : L (exp (s • (-X))*P*exp (s • X))=L P := by
    let U := exp (s • X)
    let V := exp (s • (-X))
    have huv : U*V=1 := by
      letI : NormedAlgebra ℚ (Matrix (Fin N→Bool) (Fin N→Bool) ℂ) := .restrictScalars ℚ ℂ _
      dsimp only [U,V]
      rw [smul_neg,←NormedSpace.exp_add_of_commute (Commute.refl (s • X)).neg_right,add_neg_cancel,NormedSpace.exp_zero]
    have hcom : R*U=U*R := (hc.smul_right s).exp_right.eq
    change (R*(V*P*U)).trace=(R*P).trace
    rw [←mul_assoc R (V*P) U,Matrix.trace_mul_comm,←mul_assoc U R,hcom.symm,
      mul_assoc R U,←mul_assoc U V P,huv,one_mul]
  have h := L.intervalIntegral_comp_comm (μ := volume) ((continuous_duhamelConjugationIntegrand X P).intervalIntegrable 0 t)
  simp_rw [point] at h
  rw [intervalIntegral.integral_const,sub_zero] at h
  change t • (R*P).trace=(R*duhamelConjugationPrimitive X P t).trace at h
  rw [regTrace,regTrace,←h,Complex.real_smul]
  ring

/-- The normalized trace is contractive in physical operator norm. -/
theorem norm_regTrace_le {N : ℕ} (M : Matrix (Fin N→Bool) (Fin N→Bool) ℂ) : ‖regTrace M‖≤‖M‖ := by
  rw [regTrace,norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    using _root_.RHTower.norm_trace_le_card_mul_l2OpNorm M

#print axioms conserved_duhamel_trace
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets
