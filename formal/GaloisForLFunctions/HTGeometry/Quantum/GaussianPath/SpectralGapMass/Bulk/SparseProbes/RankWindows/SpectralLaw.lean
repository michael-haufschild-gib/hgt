import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.PhysicalTimes.Eigenphases
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.LocalTrace

/-! # Empirical eigenphase law of an arbitrary register unitary -/

open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open _root_.RHTower.PrimeCirclePeriodization
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ
abbrev Angle := AddCircle (2*Real.pi)

private def basis {N : ℕ} (U : unitary (Reg N)) :=
  (SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis U).choose

/-- Eigenvalues counted with algebraic multiplicity in a unitary eigenbasis. -/
def values {N : ℕ} (U : unitary (Reg N)) : (Fin N→Bool)→ℂ :=
  (SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis U).choose_spec.choose

theorem values_spec {N : ℕ} (U : unitary (Reg N)) :
    (∀ i, ‖values U i‖=1) ∧ star (basis U).val*U.val*(basis U).val=diagonal (values U) :=
  (SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis U).choose_spec.choose_spec

/-- Each spectral line has mass 1/2^N, including repeated eigenphases. -/
def spectralLaw {N : ℕ} (U : unitary (Reg N)) : ProbabilityMeasure Angle :=
  let μ : ProbabilityMeasure (Fin N→Bool) := ⟨(PMF.uniformOfFintype _).toMeasure,inferInstance⟩
  μ.map (f:=fun i => phase 1 (values U i).arg) (measurable_of_finite _).aemeasurable

private theorem unit_fourier {z : ℂ} (hz : ‖z‖=1) (p : ℕ) :
    fourier (p:ℤ) (phase 1 z.arg)=z^p := by
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at he
  calc
    _ = Complex.exp ((p:ℂ)*((z.arg:ℂ)*Complex.I)) := by
      rw [fourier_phase]
      congr 1
      push_cast
      ring
    _ = (Complex.exp ((z.arg:ℂ)*Complex.I))^p := Complex.exp_nat_mul _ _
    _ = _ := congrArg (fun w : ℂ => w^p) he

private theorem trace_power {N : ℕ} (U : unitary (Reg N)) (p : ℕ) :
    (U.val^p).trace=∑ i, (values U i)^p := by
  let V := basis U
  let d := values U
  have hd : star V.val*U.val*V.val=diagonal d := (values_spec U).2
  have hw : U.val*V.val=V.val*diagonal d := by
    rw [←hd]
    simp only [mul_assoc,←mul_assoc V.val (star V.val),V.2.2,one_mul]
  have hp := (show SemiconjBy V.val (diagonal d) U.val from hw.symm).pow_right p
  change V.val*(diagonal d)^p=U.val^p*V.val at hp
  calc
    _ = (star V.val*(U.val^p)*V.val).trace := by
      rw [Matrix.trace_mul_cycle,V.2.2,one_mul]
    _ = _ := by
      rw [mul_assoc,←hp,←mul_assoc,V.2.1,one_mul,Matrix.diagonal_pow,Matrix.trace_diagonal]
      rfl

/-- The normalized trace of each power is the corresponding circular moment. -/
theorem spectral_moment {N : ℕ} (U : unitary (Reg N)) (p : ℕ) :
    (∫ z, fourier (p:ℤ) z ∂(spectralLaw U : Measure Angle))=regTrace (U.val^p) := by
  rw [spectralLaw,ProbabilityMeasure.toMeasure_map,integral_map (measurable_of_finite _).aemeasurable
    (fourier (p:ℤ)).continuous.aestronglyMeasurable]
  change (∫ i, fourier (p:ℤ) (phase 1 (values U i).arg) ∂(PMF.uniformOfFintype _).toMeasure)=_
  rw [PMF.integral_eq_sum,regTrace,trace_power]
  simp only [PMF.uniformOfFintype_apply,ENNReal.toReal_inv,Complex.real_smul,Complex.ofReal_inv,
    unit_fourier ((values_spec U).1 _),←Finset.mul_sum,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_eq_inv_mul]
  congr 1
  simp

#print axioms spectral_moment
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
