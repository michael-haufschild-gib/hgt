import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.FormFactor.ClosePairs
import GaloisForLFunctions.HTGeometry.FiniteTorusPhaseEnsembleLaw
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension

/-! # Measuring unresolved eigenvalues by the physical two-date trace -/

open Matrix Finset MeasureTheory Complex
open scoped Interval ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private def pulse (x u : ℝ) := Complex.exp (((x*(2*u-1):ℝ):ℂ)*Complex.I)

omit [Nonempty I] in
private theorem time_trace (H : selfAdjoint (Mat I)) (t : ℝ) :
    (unitaryEvolution H.val t).trace=∑ i, Complex.exp (-(Complex.I*((t:ℂ)*(H.2.isHermitian.eigenvalues i:ℂ)))) := by
  rw [unitaryEvolution_spectral H.2.isHermitian,Matrix.trace_mul_cycle]
  let V := H.2.isHermitian.eigenvectorUnitary
  change ((star V.val*V.val)*diagonal _).trace=_
  rw [(Unitary.mem_iff.mp V.2).1,one_mul,Matrix.trace_diagonal]

omit [Nonempty I] in
private theorem squared_trace (H : selfAdjoint (Mat I)) (T u v : ℝ) :
    let E := H.2.isHermitian.eigenvalues
    ((‖(unitaryEvolution H.val (2*T*(v-u))).trace‖^2:ℝ):ℂ)=
      ∑ i, ∑ j, pulse (T*(E i-E j)) u*pulse (T*(E j-E i)) v := by
  intro E
  rw [Complex.sq_norm,←Complex.mul_conj,time_trace,map_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←Complex.exp_conj,←Complex.exp_add,pulse,pulse,←Complex.exp_add]
  congr 1
  simp only [map_neg,map_mul,map_sub,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_ofNat,Complex.ofReal_one,E]
  ring

private theorem row_integral {J : Type*} [Fintype J] (f : J → ℝ → ℂ)
    (hf : ∀ j, Continuous (f j)) :
    (∫ u in (0:ℝ)..1, ∑ j, f j u)=∑ j, ∫ u in (0:ℝ)..1, f j u :=
  intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable ..)

/-- The triangular average of the squared physical trace equals the
number of levels plus the nonnegative squared sinc mass of distinct pairs. -/
theorem physical_form_factor (H : selfAdjoint (Mat I)) (T : ℝ) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      ((‖(unitaryEvolution H.val (2*T*(v-u))).trace‖^2:ℝ):ℂ))=
      (Fintype.card I:ℂ)+(formExcess H.2.isHermitian.eigenvalues T:ℂ) := by
  let E := H.2.isHermitian.eigenvalues
  let k (i j : I) := T*(E i-E j)
  have hp (x : ℝ) : Continuous (pulse x) := by unfold pulse; fun_prop
  have hi (x : ℝ) : (∫ u in (0:ℝ)..1, pulse x u)=(Real.sinc x:ℂ) := interval_exp_centered_eq_sinc x
  have hinner (u : ℝ) : (∫ v in (0:ℝ)..1, ∑ i, ∑ j, pulse (k i j) u*pulse (k j i) v)=
      ∑ i, ∑ j, pulse (k i j) u*(Real.sinc (k j i):ℂ) := by
    rw [row_integral (fun i v => ∑ j, pulse (k i j) u*pulse (k j i) v)
      (fun i => continuous_finsetSum _ (fun j _ => continuous_const.mul (hp _)))]
    apply sum_congr rfl
    intro i _
    rw [row_integral (fun j v => pulse (k i j) u*pulse (k j i) v) (fun j => continuous_const.mul (hp _))]
    simp only [intervalIntegral.integral_const_mul,hi]
  simp_rw [squared_trace]
  change (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, ∑ i, ∑ j, pulse (k i j) u*pulse (k j i) v)=_
  simp_rw [hinner]
  rw [row_integral (fun i u => ∑ j, pulse (k i j) u*(Real.sinc (k j i):ℂ))
    (fun i => continuous_finsetSum _ (fun j _ => (hp _).mul continuous_const))]
  have hout (i : I) : (∫ u in (0:ℝ)..1, ∑ j, pulse (k i j) u*(Real.sinc (k j i):ℂ))=
      ∑ j, ((Real.sinc (k i j)^2:ℝ):ℂ) := by
    rw [row_integral (fun j u => pulse (k i j) u*(Real.sinc (k j i):ℂ)) (fun j => (hp _).mul continuous_const)]
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_mul_const,hi,show k j i= -(k i j) by dsimp only [k]; ring,Real.sinc_neg,
      Complex.ofReal_pow,sq]
  simp_rw [hout]
  have hrow (i : I) : (∑ j, (Real.sinc (k i j)^2:ℝ))=1+∑ j, if i=j then 0 else Real.sinc (k i j)^2 := by
    have hpoint (j : I) : Real.sinc (k i j)^2=(if i=j then 1 else 0)+(if i=j then 0 else Real.sinc (k i j)^2) := by
      by_cases he : i=j
      · subst j; simp [k]
      · simp [he]
    calc
      _ = ∑ j, ((if i=j then (1:ℝ) else 0)+(if i=j then 0 else Real.sinc (k i j)^2)) :=
        sum_congr rfl (fun j _ => hpoint j)
      _ = _ := by rw [sum_add_distrib]; simp
  simp only [←Complex.ofReal_sum,hrow,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Complex.ofReal_add,
    Complex.ofReal_one,formExcess,k,E]

/-- At every positive physical horizon the squared trace alone bounds
the minimum number of energy levels that must be moved to resolve the spectrum. -/
theorem unresolved_from_physical_trace (H : selfAdjoint (Mat I)) {T : ℝ} (hT : 0<T) :
    (unresolvedCount H.2.isHermitian.eigenvalues T⁻¹:ℝ)≤
      (18/25)*((∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        ((‖(unitaryEvolution H.val (2*T*(v-u))).trace‖^2:ℝ):ℂ)).re-Fintype.card I) := by
  rw [physical_form_factor]
  simp only [Complex.add_re,Complex.natCast_re,Complex.ofReal_re,add_sub_cancel_left]
  exact unresolved_le_form_excess _ hT

#print axioms unresolved_from_physical_trace
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
