import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Windings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.InitialDeadline
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # Conditional winding entropy on the first excursion

The order is proportional to K divided by log K. A single list can
test every visit beyond the cutoff, or the list can depend on the
integer part of the measured date. Both choices are simultaneous. -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator BigOperators
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
open ReturnExcursions.SpectralShape ReturnExcursions.AngularWindings.PhysicalTubes
open SharpOccupation Dephasing.PairedFields FiniteDates PrecisionReturns
variable {n K d B : ℕ}

private theorem date (h : PathShell n) (σ : ℝ) (s : ℕ) :
    let H : selfAdjoint (SharpOccupation.Register (n+2)) := ⟨pathHamiltonian h,isSelfAdjoint_pathHamiltonian h⟩
    let t := firstVisit H σ s (1/10)
    σ ≤ t ∧ ∃ C : TwoQubitCircuit (n+2), C.gateCount ≤ s ∧
      ∃ m, windingFit h C.eval m t (1/10) := by
  intro H t
  obtain ⟨ht,z,hz,C,hC,hfit⟩ := (firstVisit_isLeast H σ s (by norm_num : (0:ℝ) < 1/10)).1
  have he : 1/10 ∈ Ioo (0:ℝ) (Real.sqrt 2) := by
    refine ⟨by norm_num,lt_of_lt_of_le (by norm_num : (1:ℝ)/10 < 1) ?_⟩
    exact Real.le_sqrt_of_sq_le (by norm_num)
  exact ⟨ht,C,hC,(laboratory_iff_winding h C.eval t he).mp ⟨z,hz,hfit⟩⟩

/-- Every budget has an attained first fitting winding. At that same
date every fitting winding avoids all predicted shapes, simultaneously
for every admissible resolution up to the date itself. -/
def Beyond (h : PathShell n) (σ : ℝ) (p : Plan (n+2) d) (x : Data (n+2)) : Prop :=
  let K := n+2
  let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian h,isSelfAdjoint_pathHamiltonian h⟩
  let P := nearHilbertContinuousCircuitBudget K
  (horizon K:ℝ) < σ ∧ orbitCircuitDistance H P σ = 9/80 ∧
  (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
  ∀ s : ℕ, let t := firstVisit H σ s (1/10)
    σ ≤ t ∧ (∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧
      ∃ m, windingFit h C.eval m t (1/10)) ∧
    ∀ C : TwoQubitCircuit K, ∀ m, windingFit h C.eval m t (1/10) →
      ∀ B : ℕ, horizon K ≤ B → (B:ℝ) ≤ t → ∀ i : Fin (slots B d),
        ¬close (1/(B:ℝ)) (winding d m) (p B i x)

private theorem chosen {k : ℕ} (hk : 4096 ≤ k+3) : order (k+3) < k+4 := by
  have := (Exponential.depth_bounds (by omega : 4≤k+3)).1
  unfold order
  omega

theorem gaussian_first (j : ∀ k, Mask (k+1)) (p : ∀ k, Menu (k+1))
    (hp : ∀ k d, Admissible (j k d) (p k d)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∃ d : Orders (k+1), d.val = order (k+3) ∧ 16 ≤ d.val ∧
        ∃ σ : ℝ, Beyond (pathPauliDisorderShell ω (k+1)) σ (p k d) (numbered (k+1) ω) := by
  obtain ⟨_,hg⟩ := ReturnExcursions.gaussian_initial_crossing_short_return_tradeoff
  filter_upwards [gaussian_windings j p hp,hg] with ω hw h
  filter_upwards [hw,h,eventually_ge_atTop 4096,
    (tendsto_add_atTop_nat 3).eventually (order_large.eventually (eventually_ge_atTop 16))]
    with k hmiss hk hk' hd
  let K := k+3
  have hK : 4096 ≤ K := by unfold K; omega
  let d : Orders (k+1) := ⟨order K,chosen hK⟩
  obtain ⟨σ,hσ,he,hpre,_⟩ := hk
  obtain ⟨_,hb,hu⟩ := horizon_bounds hK (show d.val ≤ order K from le_rfl)
  have hl : (horizon K:ℝ) ≤ (2:ℝ)^(K-10*K.sqrt) := by exact_mod_cast hu
  refine ⟨d,rfl,hd,σ,hl.trans_lt hσ,he,hpre,?_⟩
  intro s t
  obtain ⟨ht,hfit⟩ := date (pathPauliDisorderShell ω (k+1)) σ s
  refine ⟨ht,hfit,fun C m hm B hB hBt i => ?_⟩
  have he' : 1/10 ∈ Ioo (0:ℝ) (Real.sqrt 2) :=
    ⟨by norm_num,lt_of_lt_of_le (by norm_num : (1:ℝ)/10 < 1) (Real.le_sqrt_of_sq_le (by norm_num))⟩
  exact hmiss d hd B (hb.trans hB) i t hBt _ he' C.eval m hm

#print axioms gaussian_first

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
