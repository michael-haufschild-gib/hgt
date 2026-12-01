import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.UnitaryFrame.Products
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhaseTorus
import GaloisForLFunctions.HTGeometry.ConstitutiveSelfDualFactorizationMatrixRay

/-! # One rotated energy basis for circuit correlations on the full torus -/

open Matrix Filter MeasureTheory Metric Topology Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
open private mean_mem product_mem from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets
open private embed grid_approx from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhaseTorus
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle

private theorem grid_frame {X : Type*} [Fintype X] [AddGroup X] {K d : ℕ}
    (g : X →+ Tor d) (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitary (Reg K)) (s : ℕ) :
    let D := projectiveSpectralMatrix e V
    let μ := ∫ y, (infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2
    ∃ S : unitary (Reg K), ‖S.val-1‖^2≤μ ∧ ∀ z : X,
      infDist (S.val*D (g z)*star S.val) (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))≤4*μ := by
  intro D μ
  let Q := projectiveSpectralUnitary e V
  obtain ⟨a,A,hA,hmean,_⟩ := haar_phase_correlations g e V s
  let R (x : X) := A x*(Q (a+g x))⁻¹
  have hr (x : X) : ‖(R x).val-1‖=infDist (D (a+g x)) (phaseCircuitMatrixImageAtMost K s) := by
    change ‖(A x).val*star (Q (a+g x)).val-1‖=_
    rw [←(Unitary.mem_iff.mp (Q (a+g x)).2).2,←sub_mul]
    change ‖((A x).val-(Q (a+g x)).val)*((Q (a+g x))⁻¹).val‖=_
    rw [CStarRing.norm_mul_mem_unitary _ ((Q (a+g x))⁻¹).2,norm_sub_rev]
    exact (hA x).2
  obtain ⟨S,hS,hprod⟩ := unitary_frame_products R
  simp_rw [hr] at hS hprod
  refine ⟨S,hS.trans hmean,fun z => ?_⟩
  let B (x : X) := (A (z+x)).val*star (A x).val
  have hb := mean_mem B _ (fun x => product_mem (hA (z+x)).1 (hA x).1)
  have hm (x : X) : Q (a+g (z+x))=Q (g z)*Q (a+g x) := by
    apply Subtype.ext
    change projectiveSpectralMatrix e V _=projectiveSpectralMatrix e V _*projectiveSpectralMatrix e V _
    rw [phase_mul,map_add]
    congr 1
    abel
  have hval (x : X) : R (z+x)*Q (g z)*(R x)⁻¹=A (z+x)*(A x)⁻¹ := by
    dsimp only [R]
    rw [hm]
    group
  have hh := hprod (Equiv.addLeft z) (Q (g z))
  change ‖matrixMean (fun x => (R (z+x)*Q (g z)*(R x)⁻¹).val)-S.val*D (g z)*star S.val‖≤_ at hh
  simp_rw [hval] at hh
  apply (infDist_le_dist_of_mem (x:=S.val*D (g z)*star S.val) hb).trans
  rw [dist_eq_norm,norm_sub_rev]
  exact hh.trans (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- All phase targets in one common unitary frame are approximated to
quadratic error by convex combinations of actual doubled-budget circuits. -/
theorem common_unitary_phase_frame {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitary (Reg K)) (s : ℕ) :
    let D := projectiveSpectralMatrix e V
    let μ := ∫ y, (infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2
    ∃ S : unitary (Reg K), ‖S.val-1‖^2≤μ ∧ ∀ z : Tor d,
      infDist (S.val*D z*star S.val) (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))≤4*μ := by
  intro D μ
  choose S hS hs using fun q : ℕ => grid_frame (embed d q) e V s
  obtain ⟨B,hB,φ,hφ,hlim⟩ := isCompact_matrixUnitaryGroup.tendsto_subseq (fun q => (S q).2)
  refine ⟨⟨B,hB⟩,le_of_tendsto (((hlim.sub tendsto_const_nhds).norm).pow 2)
    (.of_forall fun i => hS (φ i)),fun z => ?_⟩
  obtain ⟨x,hx⟩ := grid_approx z
  have hz := (continuous_projectiveSpectralMatrix e V).continuousAt.tendsto.comp (hx.comp hφ.tendsto_atTop)
  have hh := (continuous_infDist_pt (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))).continuousAt.tendsto.comp
    ((hlim.mul hz).mul hlim.star)
  exact le_of_tendsto hh (.of_forall fun i => hs (φ i) (x (φ i)))

#print axioms common_unitary_phase_frame
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
