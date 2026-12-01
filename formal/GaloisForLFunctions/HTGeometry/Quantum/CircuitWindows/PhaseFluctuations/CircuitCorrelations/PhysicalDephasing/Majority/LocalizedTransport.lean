import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.LocalizedGrid
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitHull

/-! # Physical time averaging preserves the target-localized circuit support -/

open Matrix Set Metric
open scoped Matrix.Norms.L2Operator Pointwise
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

private theorem target_fixed {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (H : selfAdjoint (Reg K)) (E : Bits K → ℝ) (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ)))
    (z : Fin d → UnitAddCircle) (t : ℝ) :
    let U := unitaryEvolution H.val
    let D := projectiveSpectralMatrix e V z
    U (-t)*D*U t=D := by
  intro U D
  let p (i : Bits K) := fourier 1 (RHTower.zeroAnchoredPhase d z (e i))
  let q (i : Bits K) := Complex.exp (-(Complex.I*(((-t:ℝ):ℂ)*(E i:ℂ))))
  have hdiag : U (-t)=inBasis V (diagonal q) := by
    change unitaryEvolution H.val (-t)=_
    rw [hH]
    exact unitaryEvolution_conj_diagonal _ V.2 E (-t)
  have hcomm : U (-t)*D=D*U (-t) := by
    change U (-t)*inBasis V (diagonal p)=inBasis V (diagonal p)*U (-t)
    rw [hdiag,inBasis_mul,inBasis_mul,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 2
    funext i
    exact mul_comm ..
  have hinv := unitaryEvolution_sub_mul H 0 t
  have hzero : unitaryEvolution H.val 0=1 := by simp only [unitaryEvolution,zero_smul,NormedSpace.exp_zero]
  simp only [zero_sub,hzero] at hinv
  change U (-t)*U t=1 at hinv
  rw [hcomm,mul_assoc,hinv,mul_one]

/-- A localized circuit product stays near the commuting target after
physical conjugation. Replacing the two conjugating dates costs twice
the simulation error in both the support radius and the mean. -/
theorem localized_circuit_hull {K d b s : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (H : selfAdjoint (Reg K)) (E : Bits K → ℝ) (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ)))
    (z : Fin d → UnitAddCircle) {T h r : ℝ} (hT : 0≤T)
    (hsim : ∀ t : ℝ, |t|≤T → HasProjectiveCircuitApproximation K h b (unitaryEvolution H.val t))
    {Y : Reg K} (hY : Y∈convexHull ℝ (nearCircuits K s (projectiveSpectralMatrix e V z) r)) {δ : ℝ} (hδ : 0<δ) :
    let D := projectiveSpectralMatrix e V z
    ∃ Z∈convexHull ℝ (nearCircuits K (b+s+b) D (r+2*h)), ‖laboratoryWindow V E T Y-Z‖<2*h+δ := by
  intro D
  let U := unitaryEvolution H.val
  let S := nearCircuits K (b+s+b) D (r+2*h)
  let ball := closedBall (0:Reg K) (2*h)
  let G := closedConvexHull ℝ (S+ball)
  have hwin : laboratoryWindow V E T Y∈G := by
    apply laboratory_mem_in_basis H V E hH T Y convex_closedConvexHull isClosed_closedConvexHull
    intro u hu
    let t := T*(2*u-1)
    have ht : |t|≤T := by
      rw [show |t| = |T| * |2*u-1| from abs_mul ..,abs_of_nonneg hT]
      exact mul_le_of_le_one_right hT (abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)
    let L : Reg K →ₗ[ℝ] Reg K := {
      toFun := fun B => U (-t)*B*U t
      map_add' := fun _ _ => by rw [mul_add,add_mul]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
    change Y∈L ⁻¹' G
    apply convexHull_min _ ((convex_closedConvexHull (𝕜:=ℝ) (s:=S+ball)).linear_preimage L) hY
    intro X hX
    have hx : HasProjectiveCircuitApproximation K 0 s X := by
      obtain ⟨w,hw,C,hC,he⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hX.1
      exact ⟨w,hw,C,hC,by rw [he,sub_self,norm_zero]⟩
    have huX : X∈unitary (Reg K) := by
      obtain ⟨w,hw,C,_,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hX.1
      exact (phased C w hw).2
    have hdist : ‖L X-D‖≤r := by
      have he : L X-D=U (-t)*(X-D)*U t := by
        change U (-t)*X*U t-D=_
        rw [mul_sub,sub_mul,target_fixed e V H E hH z t]
      rw [he,CStarRing.norm_mul_mem_unitary _ (unitaryEvolution_mem_unitary H.2 t),
        CStarRing.norm_mem_unitary_mul _ (unitaryEvolution_mem_unitary H.2 (-t))]
      exact (dist_eq_norm X D) ▸ (mem_closedBall.mp hX.2)
    have hl := LocalPatches.approx_product huX (hsim (-t) (by simpa only [abs_neg] using ht)) hx
    have hr := LocalPatches.approx_product (unitaryEvolution_mem_unitary H.2 t) hl (hsim t ht)
    obtain ⟨w,hw,C,hc,he⟩ := hr
    let M := w • C.eval.val
    have he' : ‖L X-M‖≤2*h := by
      change ‖unitaryEvolution H.val (-t)*X*unitaryEvolution H.val t-w • C.eval.val‖≤2*h
      simpa only [add_zero,two_mul] using he
    have hm : M∈S := by
      refine ⟨mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨w,hw,C,hc,rfl⟩,mem_closedBall.mpr ?_⟩
      rw [dist_eq_norm]
      have hn := norm_sub_le_norm_sub_add_norm_sub M (L X) D
      rw [norm_sub_rev M (L X)] at hn
      linarith only [hn,he',hdist]
    change L X∈closedConvexHull ℝ (S+ball)
    apply subset_closedConvexHull
    exact ⟨M,hm,L X-M,by simpa only [ball,mem_closedBall,dist_zero_right] using he',by abel⟩
  change _∈closedConvexHull ℝ (S+ball) at hwin
  rw [closedConvexHull_eq_closure_convexHull] at hwin
  obtain ⟨B,hB,hd⟩ := Metric.mem_closure_iff.mp hwin δ hδ
  have hin : B∈convexHull ℝ S+ball := convexHull_min (Set.add_subset_add (subset_convexHull ℝ S) Subset.rfl)
    ((convex_convexHull ℝ S).add (convex_closedBall _ _)) hB
  obtain ⟨Z,hZ,R,hR,rfl⟩ := hin
  have hnorm : ‖R‖≤2*h := by simpa only [ball,mem_closedBall,dist_zero_right] using hR
  rw [dist_eq_norm] at hd
  refine ⟨Z,hZ,?_⟩
  have hh := norm_sub_le_norm_sub_add_norm_sub (laboratoryWindow V E T Y) (Z+R) Z
  rw [add_sub_cancel_left] at hh
  linarith only [hh,hd,hnorm]

#print axioms localized_circuit_hull
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
