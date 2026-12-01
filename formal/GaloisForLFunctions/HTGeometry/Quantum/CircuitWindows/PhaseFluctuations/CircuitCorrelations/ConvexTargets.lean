import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.HaarTranslations
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion
import Mathlib.Analysis.Convex.Combination

/-! # Real convex combinations of actual laboratory circuit products -/

open Matrix Finset MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
variable {K d : ℕ}

private theorem product_mem {A B : Reg K} {s : ℕ}
    (hA : A∈phaseCircuitMatrixImageAtMost K s) (hB : B∈phaseCircuitMatrixImageAtMost K s) :
    A*star B∈phaseCircuitMatrixImageAtMost K (s+s) := by
  obtain ⟨z,hz,C,hC,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hA
  obtain ⟨w,hw,E,hE,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hB
  apply mem_phaseCircuitMatrixImageAtMost_iff.mpr
  refine ⟨z*star w,by rw [norm_mul,norm_star,hz,hw,one_mul],C.mul E.adjoint,?_,?_⟩
  · rw [TwoQubitCircuit.mul_gateCount]
    exact Nat.add_le_add hE hC
  · rw [TwoQubitCircuit.mul_eval,TwoQubitCircuit.adjoint_eval,star_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul]
    rfl

private theorem mean_mem {X : Type*} [Fintype X] [Nonempty X] (A : X → Reg K) (B : Set (Reg K))
    (hA : ∀ x, A x∈B) : matrixMean A∈convexHull ℝ B := by
  rw [matrixMean,Finset.smul_sum]
  apply (convex_convexHull ℝ B).sum_mem
  · exact fun _ _ => by positivity
  · have h : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul,h]
  · exact fun x _ => subset_convexHull ℝ B (hA x)

/-- On every finite group of phases a common contraction T accounts for
the first-order bias. The remaining distance to convex combinations of
actual doubled-budget circuits is paid by the squared Haar error. -/
theorem grid_convex_target {X : Type*} [Fintype X] [AddGroup X] (g : X →+ Tor d)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitary (Reg K)) (s : ℕ) :
    let D := projectiveSpectralMatrix e V
    let B := phaseCircuitMatrixImageAtMost K s
    ∃ T : Reg K, ‖T‖≤1 ∧ ∀ z : X,
      Metric.infDist (D (g z)+(T*D (g z)-D (g z)*T)) (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))
        ≤2*(∫ y, (Metric.infDist (D y) B)^2) := by
  intro D B
  let Q := projectiveSpectralUnitary e V
  obtain ⟨a,A,hA,_,hF⟩ := haar_phase_correlations g e V s
  let R (x : X) := A x*(Q (a+g x))⁻¹
  let T := matrixMean (fun x => (R x).val)
  have hcard : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hT : ‖T‖≤1 := by
    change ‖(Fintype.card X:ℝ)⁻¹ • ∑ x, (R x).val‖≤1
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left (norm_sum_le univ fun x => (R x).val)
      (show 0≤(Fintype.card X:ℝ)⁻¹ by positivity)
    simpa only [CStarRing.norm_coe_unitary,sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hcard] using h
  refine ⟨T,hT,fun z => ?_⟩
  let P (x : X) := (A (z+x)).val*star (A x).val
  have hP := mean_mem P _ (fun x => product_mem (hA (z+x)).1 (hA x).1)
  apply (Metric.infDist_le_dist_of_mem (x:=D (g z)+(T*D (g z)-D (g z)*T)) hP).trans
  rw [dist_eq_norm,norm_sub_rev,←sub_sub]
  exact hF z

#print axioms grid_convex_target
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
