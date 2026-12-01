import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.Circuit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UniformHull
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets

/-! # One circuit from an affordable anchor and a convex approximation -/

open Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling Interpolation.Chords
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
open private product_mem from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets
open private mean_right from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UnitaryChannel
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
variable {K s : ℕ}

private theorem unitary_image {M : Reg K} (h : M∈phaseCircuitMatrixImageAtMost K s) :
    M∈unitary (Reg K) := by
  obtain ⟨z,hz,C,_,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp h
  exact (phased C z hz).2

/-- An anchor fixes the logarithm on a short arc. Once the target has a
convex approximation, the number of physical gates used to round it is
independent of the number of terms in that approximation. -/
theorem round_anchored_hull (hK : 2≤K) (U A : unitary (Reg K))
    (hA : A.val∈phaseCircuitMatrixImageAtMost K s) (ha : ‖U.val-A.val‖≤1/5)
    {Y : Reg K} (hY : Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K s))
    {e : ℝ} (he : ‖Y-U.val‖<e) (m : ℕ) (hm : 0 < m) :
    HasProjectiveCircuitApproximation K (3/200+4*e+30/(m:ℝ))
      (4*(K+1)*m^3*((s+s)+2*K+1)+s) U.val := by
  let S := phaseCircuitMatrixImageAtMost K s
  have hs (x : Reg K) (hx : x∈S) : ‖x‖≤1 := (CStarRing.norm_of_mem_unitary (unitary_image hx)).le
  obtain ⟨X,hX,hn,f,hf,happrox⟩ := uniform_hull hs hY (sub_pos.mpr he)
  letI : Fintype X := hX
  letI : Nonempty X := hn
  let G (x : X) : unitary (Reg K) := ⟨f x,unitary_image (hf x)⟩
  let B (x : X) := G x*A⁻¹
  let W := U*A⁻¹
  have hB (x) : (B x).val∈phaseCircuitMatrixImageAtMost K (s+s) := product_mem (hf x) hA
  have hWA : W.val-1=(U.val-A.val)*star A.val := by
    rw [sub_mul,(Unitary.mem_iff.mp A.2).2]
    rfl
  have hw : ‖W.val-1‖≤1/5 := by
    rw [hWA,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem A.2)]
    exact ha
  have hdiff : matrixMean (fun x => (B x).val)-W.val=(matrixMean f-U.val)*star A.val := by
    change matrixMean (fun x => f x*star A.val)-U.val*star A.val=_
    rw [mean_right,sub_mul]
  have hb : ‖matrixMean (fun x => (B x).val)-W.val‖≤e := by
    rw [hdiff,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem A.2)]
    change ‖matrixMean f-Y‖<e-‖Y-U.val‖ at happrox
    linarith only [happrox,norm_sub_le_norm_sub_add_norm_sub (matrixMean f) Y U.val]
  obtain ⟨z,hz,C,hc,hh⟩ := round_mean hK B hB W hw m hm
  have hW : HasProjectiveCircuitApproximation K (3/200+4*e+30/(m:ℝ)) _ W.val :=
    ⟨z,hz,C,hc,hh.trans (by linarith only [hb])⟩
  obtain ⟨u,hu,D,hD,hfit⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hA
  have hA0 : HasProjectiveCircuitApproximation K 0 s A.val := ⟨u,hu,D,hD,by rw [hfit,sub_self,norm_zero]⟩
  have hout := LocalPatches.approx_product A.2 hW hA0
  change HasProjectiveCircuitApproximation K (_+0) _ ((U.val*star A.val)*A.val) at hout
  simpa only [add_zero,mul_assoc,(Unitary.mem_iff.mp A.2).1,mul_one] using hout

#print axioms round_anchored_hull
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
