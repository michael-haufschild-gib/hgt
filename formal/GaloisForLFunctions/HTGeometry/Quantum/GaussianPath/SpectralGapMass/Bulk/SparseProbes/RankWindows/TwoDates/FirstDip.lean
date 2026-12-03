import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.PhysicalBands
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.FirstExcess

/-! # Exceptional directions on the physical rebound from a one-tenth return -/

open Matrix Real Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
open private fits evolution from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.PhysicalTranslation
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- Replacing the first circuit by the second costs their two gate counts. -/
private theorem update_difference {N : ℕ} (C L : TwoQubitCircuit N) {z w : ℂ}
    (hz : ‖z‖=1) (hw : ‖w‖=1) (hp : ‖z*star w‖=1) :
    update (C.mul L.adjoint) (z*star w) hp=update C z hz*(update L w hw)⁻¹ := by
  apply Subtype.ext
  change (z*star w) • (C.mul L.adjoint).eval.val=(z • C.eval.val)*star (w • L.eval.val)
  rw [TwoQubitCircuit.mul_eval,TwoQubitCircuit.adjoint_eval,star_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  rfl

/-- One endpoint at the actual first one-tenth return uses no exceptional
directions. At bounded lags beyond the inverse-root scale the entire
two-date rank lower bound is therefore charged to the second endpoint. -/
theorem gaussian_first_dip_angular_rank (T : ℝ) {α : ℝ} (hα : α<1-4*arcsin (1/20)/π) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
      ∀ (j : ℕ) (C : TwoQubitCircuit (n+2)), ((C.gateCount+j:ℕ):ℝ)≤c*(n+2:ℕ) →
      ∀ t : ℝ, A≤(n+2:ℕ)*t^2 → |t|≤T → ∀ z : ℂ, ‖z‖=1 → ∀ Q : Reg (n+2),
        let v := RepeatedGates.PhysicalBlocks.firstLowAfterCrossing ω n j
        ‖unitaryEvolution H.val (v+t)-z • C.eval.val-Q‖≤1/10 → α*(2:ℝ)^(n+2)<Q.rank := by
  let a : ℝ := arcsin (1/20)
  have ha₀ : 0<a := arcsin_pos.mpr (by norm_num)
  have hhalf : sin a=1/20 := sin_arcsin (by norm_num) (by norm_num)
  have ha₁ : a<π/4 := by
    have h : a<π/6 := (strictMonoOn_sin.lt_iff_lt
      ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
      ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩).mp
      (by rw [hhalf,sin_pi_div_six]; norm_num)
    linarith only [h,pi_pos]
  have he : 2*sin a=1/10 := by rw [hhalf]; norm_num
  obtain ⟨A,c,hA,hc,h⟩ := gaussian_two_date_bands T ⟨ha₀,ha₁⟩ (sub_pos.mpr hα)
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro H j C hj t ht hT z hz Q v hf
  have hv : HasProjectiveCircuitApproximation (n+2) (1/10) j (unitaryEvolution H.val v) :=
    (PrecisionReturns.firstVisit_isLeast H _ j (by norm_num : (0:ℝ)<1/10)).1.2
  obtain ⟨w,hw,L,hL,hfit⟩ := hv
  let W := C.mul L.adjoint
  have hp : ‖z*star w‖=1 := by rw [norm_mul,norm_star,hz,hw,one_mul]
  have hcost : (W.gateCount:ℝ)≤c*(n+2:ℕ) := by
    apply le_trans _ hj
    dsimp only [W]
    rw [TwoQubitCircuit.mul_gateCount]
    exact Nat.cast_le.mpr (by change L.gateCount+C.gateCount≤C.gateCount+j; omega)
  have share : twoDateFit H v t (update W (z*star w) hp) 0 Q.rank (2*sin a) := by
    rw [he]
    refine ⟨update L w hw,⟨0,by simp,?_⟩,?_⟩
    · change ‖unitaryEvolution H.val v-w • L.eval.val-0‖≤1/10
      rwa [sub_zero]
    · rw [show update W (z*star w) hp=update C z hz*(update L w hw)⁻¹ from update_difference ..,
        inv_mul_cancel_right]
      exact ⟨Q,le_rfl,hf⟩
  have hlow := (hn v t ht hT W hcost (z*star w) hp 0 Q.rank).1 share
  simpa only [a,sub_sub_cancel,zero_add] using hlow

#print axioms gaussian_first_dip_angular_rank
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
