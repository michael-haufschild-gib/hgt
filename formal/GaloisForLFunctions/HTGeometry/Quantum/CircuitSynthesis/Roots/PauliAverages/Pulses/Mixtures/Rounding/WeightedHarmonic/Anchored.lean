import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.Circuit

/-! # One circuit at fixed error from a target-localized convex hull -/

open Matrix Set Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
open private unitary_image from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.AnchoredHull
open private product_mem from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets
open private mean_right from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UnitaryChannel
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- Two weighted pulses on the residual register followed by the anchor. -/
def localizedBudget (K l : ℕ) :=
  let p := 4*(K+1)*50000^3*((l+l)+2*K+1)
  p+p+l

theorem round_localized_hull {K s : ℕ} (hK : 2≤K) (U A : unitary (Reg K))
    (hA : A.val∈phaseCircuitMatrixImageAtMost K s) (ha : ‖U.val-A.val‖≤1/5)
    {r : ℝ} (hr : r≤41/100) {Y : Reg K}
    (hY : Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K s ∩ closedBall U.val r))
    (he : ‖Y-U.val‖<51/1000) :
    HasProjectiveCircuitApproximation K (1/10) (localizedBudget K s) U.val := by
  let S := phaseCircuitMatrixImageAtMost K s ∩ closedBall U.val r
  have hs (x : Reg K) (hx : x∈S) : ‖x‖≤1 := (CStarRing.norm_of_mem_unitary (unitary_image hx.1)).le
  obtain ⟨X,hX,hn,f,hf,happrox⟩ := uniform_hull hs hY (sub_pos.mpr he)
  letI : Fintype X := hX
  letI : Nonempty X := hn
  let G (x : X) : unitary (Reg K) := ⟨f x,unitary_image (hf x).1⟩
  let B (x : X) := G x*A⁻¹
  let W := U*A⁻¹
  have hB (x) : (B x).val∈phaseCircuitMatrixImageAtMost K (s+s) := product_mem (hf x).1 hA
  have hanchor (D : unitary (Reg K)) : ‖(D*A⁻¹).val-1‖=‖D.val-A.val‖ := by
    have hh : (D*A⁻¹).val-1=(D.val-A.val)*star A.val := by
      rw [sub_mul,(Unitary.mem_iff.mp A.2).2]
      rfl
    rw [hh,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem A.2)]
  have hloc (x) : ‖(B x).val-1‖≤2/3 := by
    rw [hanchor]
    have hd := mem_closedBall.mp (hf x).2
    rw [dist_eq_norm] at hd
    change ‖f x-A.val‖≤_
    linarith only [norm_sub_le_norm_sub_add_norm_sub (f x) U.val A.val,hd,hr,ha]
  have hmean : matrixMean (fun x => (B x).val)-W.val=(matrixMean f-U.val)*star A.val := by
    change matrixMean (fun x => f x*star A.val)-U.val*star A.val=_
    rw [mean_right,sub_mul]
  have hb : ‖matrixMean (fun x => (B x).val)-W.val‖≤51/1000 := by
    rw [hmean,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem A.2)]
    change ‖matrixMean f-Y‖<51/1000-‖Y-U.val‖ at happrox
    linarith only [happrox,norm_sub_le_norm_sub_add_norm_sub (matrixMean f) Y U.val]
  have hW := round_localized_mean hK B hB hloc W ((hanchor U).trans_le ha) hb
  obtain ⟨u,hu,D,hD,hfit⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hA
  have hA0 : HasProjectiveCircuitApproximation K 0 s A.val := ⟨u,hu,D,hD,by rw [hfit,sub_self,norm_zero]⟩
  have hout := LocalPatches.approx_product A.2 hW hA0
  change HasProjectiveCircuitApproximation K (_+0) _ ((U.val*star A.val)*A.val) at hout
  simpa only [localizedBudget,add_zero,mul_assoc,(Unitary.mem_iff.mp A.2).1,mul_one] using hout

#print axioms round_localized_hull
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
