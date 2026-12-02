import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.UniformRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.PhysicalRebound
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.PhysicalRates

/-! # Macroscopic loss of fit on either side of the original first affordable visit -/

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private transport from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.PhysicalRebound
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- In a fixed horizon around the genuine first dip, all sufficiently
short circuits again fail on almost the entire register. The incoming
circuit is charged once, at its original tolerance. -/
theorem gaussian_original_rebound_rank (T : ℝ) {e α : ℝ} (he : 0≤e) (hupper : e+1/10<2)
    (hα : α<1-SharpOccupation.physicalArc (e+1/10)) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
      ∀ (s : ℕ) (C : TwoQubitCircuit (n+2)), ((C.gateCount+s:ℕ):ℝ)≤c*(n+2:ℕ) →
      ∀ t : ℝ, A≤(n+2:ℕ)*t^2 → |t|≤T → ∀ z : ℂ, ‖z‖=1 → ∀ R : Reg (n+2),
        let v := RepeatedGates.PhysicalBlocks.firstLowAfterCrossing ω n s
        ‖unitaryEvolution H.val (v+t)-z • C.eval.val-R‖≤e → α*(2:ℝ)^(n+2)<R.rank := by
  let x := SharpOccupation.physicalArc (e+1/10)
  have he' : 0<e+1/10 := by linarith only [he]
  obtain ⟨hx,herr⟩ := SharpOccupation.FiniteRecords.physicalArc_full ⟨he',hupper⟩
  let a := Real.pi*x
  have ha : a∈Ioo (0:ℝ) Real.pi := ⟨mul_pos Real.pi_pos hx.1,
    (mul_lt_mul_of_pos_left hx.2 Real.pi_pos).trans_eq (mul_one _)⟩
  have ha' : a/Real.pi=x := by dsimp only [a]; field_simp [Real.pi_ne_zero]
  have heq : 2*Real.sin (a/2)=e+1/10 := herr
  obtain ⟨A,c,hA,hc,h⟩ := gaussian_uniform_tail_rank T ha (sub_pos.mpr hα)
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro H s C hC t ht hT z hz R v hf
  have hv : HasProjectiveCircuitApproximation (n+2) (1/10) s (unitaryEvolution H.val v) :=
    (PrecisionReturns.firstVisit_isLeast H _ s (by norm_num : (0:ℝ)<1/10)).1.2
  obtain ⟨B,w,Q,hB,hw,hQ,hfit⟩ := transport H hv C hz R hf
  have hbc := ((Nat.cast_le (α:=ℝ)).mpr hB).trans hC
  let U : unitary (Reg (n+2)) := ⟨unitaryEvolution H.val t,unitaryEvolution_mem_unitary H.2 t⟩
  let V : unitary (Reg (n+2)) := ⟨w • B.eval.val,phase_unitary B.eval.2 hw⟩
  have hcost := (physical_rank_iff U V he'.le Q.rank).mp ⟨Q,le_rfl,hfit⟩
  have hl := (abs_lt.mp (hn t ht hT B hbc w hw)).1
  rw [ha',heq] at hl
  change -(1-x-α) < (tailRank (V⁻¹*U) (e+1/10):ℝ)/(2:ℝ)^(n+2)-(1-x) at hl
  exact ((lt_div_iff₀ (by positivity : 0<(2:ℝ)^(n+2))).mp (by linarith only [hl])).trans_le
    ((Nat.cast_le (α:=ℝ)).mpr (hcost.trans hQ))

#print axioms gaussian_original_rebound_rank
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
