import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LocalAction.ExponentialScale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ScalarMidpoint
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.SignWeights.Observable

/-! # Local generator action of the sign at the original first scalar return -/
open Matrix Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
open EmptyVisitFlux EmptyVisitFlux.Subdivisions PrecisionReturns SharpOccupation
noncomputable section

/-- The integrated coefficient vector between two half-dates generates
the exact relative evolution. -/
theorem half_date_step {n : ℕ} (u : PathShell n) (σ v : ℝ) :
    unitaryEvolution (pathHamiltonian u) (σ/2)*
      unitaryEvolution (pathHamiltonian (((v-σ)/2) • u)) 1=
        unitaryEvolution (pathHamiltonian u) (v/2) := by
  let H : selfAdjoint (Reg (n+2)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
  change unitaryEvolution H.val (σ/2)*unitaryEvolution (pathHamiltonianLM n (((v-σ)/2) • u)) 1=_
  rw [map_smul,unitaryEvolution_smul_one]
  have hh := unitaryEvolution_sub_mul H (v/2) ((v-σ)/2)
  rwa [show v/2-(v-σ)/2=σ/2 by ring] at hh

/-- If the actual first wait costs at most 2^P in integrated half-time
couplings, its sign belongs to a set of at most 2^(D/2) labels. These
labels have their exact uniform frequency on the ordinary scalar entries. -/
theorem gaussian_original_local_action :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let V := H.2.isHermitian.eigenvectorUnitary
      let E := fun i => -H.2.isHermitian.eigenvalues i
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > 0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
        ∀ (d : ℕ) (e : (Fin K→Bool)≃Fin (d+1)),
          let v := firstVisit H σ 0 (1/10)
          let W : unitary (Reg K) := ⟨unitaryEvolution H.val (σ/2),unitaryEvolution_mem_unitary H.2 _⟩
          let B := reachableSigns e V W ((2:ℝ)^P)
          B.card ≤ 2^(2^K/2) ∧
          Tendsto (fun T : ℝ => midpointSignShare H e B (entryDates E (physicalArc (1/10)) T))
            atTop (𝓝 ((B.card:ℝ)/(2:ℝ)^d)) ∧
          ∃ x : Fin d→Bool, (∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (v/2)-
              z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/19) ∧
            (x∉B → (2:ℝ)^P < (v-σ)/2*‖u‖) := by
  filter_upwards [gaussian_original_scalar_midpoint_sign,gaussian_path_all_prefixes_maximally_projective]
    with ω hsign hE
  filter_upwards [hsign,eventually_ge_atTop 64] with k hk hk'
  intro K u H V E P
  obtain ⟨σ,hσ,hlevel,hpre,h⟩ := hk
  refine ⟨σ,hσ,hlevel,hpre,?_⟩
  intro d e v W B
  obtain ⟨x,⟨z,hz,hs⟩,_⟩ := h d e
  refine ⟨large_radius_card e V W (by omega),midpoint_sign_share H (hE k) e B,
    x,⟨z,hz,hs⟩,?_⟩
  intro hx
  apply lt_of_not_ge
  intro hcost
  let t := (v-σ)/2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ) < 1/10)).1.1) two_pos.le
  have hunit : W.val*unitaryEvolution (pathHamiltonian (t • u)) 1=unitaryEvolution H.val (v/2) := by
    exact half_date_step u σ v
  apply hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,t • u,?_,z⁻¹,by rw [norm_inv,hz,inv_one],?_⟩
  · simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] using hcost
  · rw [hunit,norm_sub_rev]
    have hz₀ : z≠0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    have heq : z⁻¹ • (unitaryEvolution H.val (v/2)-z • anchoredSpectralBooleanReflection e V x)=
        z⁻¹ • unitaryEvolution H.val (v/2)-anchoredSpectralBooleanReflection e V x := by
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hz₀,one_smul]
    rw [←heq,norm_smul,norm_inv,hz,inv_one,one_mul]
    exact hs

#print axioms gaussian_original_local_action
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
