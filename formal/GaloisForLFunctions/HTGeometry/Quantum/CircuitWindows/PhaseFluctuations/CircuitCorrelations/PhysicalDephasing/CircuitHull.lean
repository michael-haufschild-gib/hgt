import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.TimeIntegral
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.ShortWord
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralTorusContinuousCircuitHardnessLaw

/-! # Replacing the conjugating physical evolutions by bounded circuits -/

open Matrix Set Metric MeasureTheory
open scoped Matrix.Norms.L2Operator Pointwise
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation CircuitSynthesis.PauliAverages.Interpolation.Chords
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem thick_of_fit {K b : ℕ} {e : ℝ} {M : Reg K}
    (h : HasProjectiveCircuitApproximation K e b M) :
    M∈phaseCircuitMatrixImageAtMost K b+closedBall (0:Reg K) e := by
  obtain ⟨z,hz,C,hC,hfit⟩ := h
  let W := z • C.eval.val
  exact ⟨W,mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨z,hz,C,hC,rfl⟩,M-W,
    by simpa only [mem_closedBall,dist_zero_right] using hfit,by abel⟩

/-- Finite physical-window simulation replaces a transported convex circuit
mean by an ordinary convex circuit mean at twice the simulation error. -/
theorem circuit_hull_in_basis {K b s : ℕ} (H : selfAdjoint (Reg K)) (V : unitary (Reg K))
    (E : (Fin K → Bool) → ℝ) (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ))) {T e : ℝ} (hT : 0≤T)
    (hsim : ∀ t : ℝ, |t|≤T → HasProjectiveCircuitApproximation K e b (unitaryEvolution H.val t))
    {Y : Reg K} (hY : Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K s)) {δ : ℝ} (hδ : 0<δ) :
    ∃ Z∈convexHull ℝ (phaseCircuitMatrixImageAtMost K (b+s+b)),
      ‖laboratoryWindow V E T Y-Z‖<2*e+δ := by
  let S := phaseCircuitMatrixImageAtMost K (b+s+b)
  let ball := closedBall (0:Reg K) (2*e)
  let G := closedConvexHull ℝ (S+ball)
  have hwin : laboratoryWindow V E T Y∈G := by
    apply laboratory_mem_in_basis H V E hH T Y convex_closedConvexHull isClosed_closedConvexHull
    intro u hu
    let t := T*(2*u-1)
    have ht : |t|≤T := by
      rw [show |t| = |T| * |2*u-1| from abs_mul ..,abs_of_nonneg hT]
      apply mul_le_of_le_one_right hT
      exact abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    let U := unitaryEvolution H.val
    let L : Reg K →ₗ[ℝ] Reg K := {
      toFun := fun B => U (-t)*B*U t
      map_add' := fun _ _ => by rw [mul_add,add_mul]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
    change Y∈L ⁻¹' G
    apply convexHull_min _ ((convex_closedConvexHull (𝕜:=ℝ) (s:=S+ball)).linear_preimage L) hY
    intro X hX
    obtain ⟨z,hz,C,hC,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hX
    have hx : HasProjectiveCircuitApproximation K 0 s (z • C.eval.val) := ⟨z,hz,C,hC,by simp⟩
    have huX : z • C.eval.val∈unitary (Reg K) := (phased C z hz).2
    have hl := LocalPatches.approx_product huX (hsim (-t) (by simpa only [abs_neg] using ht)) hx
    have hr := LocalPatches.approx_product (unitaryEvolution_mem_unitary H.2 t) hl (hsim t ht)
    change U (-t)*(z • C.eval.val)*U t ∈ closedConvexHull ℝ (S+ball)
    apply subset_closedConvexHull
    change _ ∈ phaseCircuitMatrixImageAtMost K (b+s+b)+closedBall (0:Reg K) (2*e)
    exact thick_of_fit (by simpa only [add_zero,two_mul] using hr)
  change _∈closedConvexHull ℝ (S+ball) at hwin
  rw [closedConvexHull_eq_closure_convexHull] at hwin
  obtain ⟨B,hB,hd⟩ := Metric.mem_closure_iff.mp hwin δ hδ
  have hin : B∈convexHull ℝ S+ball := by
    apply convexHull_min _ ((convex_convexHull ℝ S).add (convex_closedBall _ _)) hB
    exact Set.add_subset_add (subset_convexHull ℝ S) (Subset.rfl)
  obtain ⟨Z,hZ,R,hR,rfl⟩ := hin
  have hnorm : ‖R‖≤2*e := by simpa only [ball,mem_closedBall,dist_zero_right] using hR
  rw [dist_eq_norm] at hd
  refine ⟨Z,hZ,?_⟩
  have hh := norm_sub_le_norm_sub_add_norm_sub (laboratoryWindow V E T Y) (Z+R) Z
  rw [add_sub_cancel_left] at hh
  linarith only [hh,hd,hnorm]

/-- Choosing the actual spectral resolution uses only evolutions of the given Hamiltonian. -/
theorem physical_circuit_hull {K b s : ℕ} (H : selfAdjoint (Reg K)) {T e : ℝ} (hT : 0≤T)
    (hsim : ∀ t : ℝ, |t|≤T → HasProjectiveCircuitApproximation K e b (unitaryEvolution H.val t))
    {Y : Reg K} (hY : Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K s)) {δ : ℝ} (hδ : 0<δ) :
    let V := hermitianEigenbasisUnitary H.2.isHermitian
    ∃ Z∈convexHull ℝ (phaseCircuitMatrixImageAtMost K (b+s+b)),
      ‖laboratoryWindow V H.2.isHermitian.eigenvalues T Y-Z‖<2*e+δ :=
  circuit_hull_in_basis H _ _ (isHermitian_eq_conj_diagonal H.2.isHermitian) hT hsim hY hδ

#print axioms physical_circuit_hull
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
