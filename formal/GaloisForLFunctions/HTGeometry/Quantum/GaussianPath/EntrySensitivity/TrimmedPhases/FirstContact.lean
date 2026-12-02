import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.PhysicalResponse
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.FieldResponse
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # Eigenphase speeds when the first scalar return is retimed -/

open MeasureTheory Filter Topology Matrix Finset Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.TrimmedPhases
open PrecisionReturns FirstGate.ResponseWeights Dephasing.PairedFields.LongitudinalRank.QuadraticTest
noncomputable section

private theorem scaled_residual {I : Type*} [Fintype I] [DecidableEq I]
    (z E : I→ℝ) (T : Finset I) (a t : ℝ) (ht : 0<t)
    (h : ∀ b c : ℂ, a≤∑ j∈Tᶜ, ‖(z j:ℂ)-b-c*(E j:ℂ)‖) (β γ : ℝ) :
    t*a≤∑ j∈Tᶜ, |γ*E j+t*z j-β| := by
  have hh := h ((β/t:ℝ):ℂ) ((-γ/t:ℝ):ℂ)
  simp only [←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  apply (mul_le_mul_of_nonneg_left hh ht.le).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  conv_lhs => lhs; rw [←abs_of_pos ht]
  rw [←abs_mul]
  apply congrArg abs
  field_simp [ht.ne']
  ring

/-- Vary any onsite Z field and recompute the first scalar entry from the
original crossing held fixed. Even after a differentiable phase correction
and deletion of D/K¹⁷ levels, the mean absolute angular speed is at least
the original entry date divided by K¹⁷. Angles are in radians. -/
theorem gaussian_first_scalar_phase_speeds :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := (2:ℝ)^K
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ v : Fin K, let q : PathLabel (k+1) := .inl (v,2)
          let Z : selfAdjoint (Register K) := ⟨finitePauliMatrix (pathWord q),(finitePauliMatrix_isHermitian _).isSelfAdjoint⟩
          let τ (x : ℝ) := firstVisit (fieldLine H Z x) σ 0 (1/10)
          ∃ g : ℝ→(Fin K→Bool)→ℝ, g 0=H.2.isHermitian.eigenvalues ∧
            (∀ᶠ x : ℝ in 𝓝 0, ∃ p : Equiv.Perm (Fin K→Bool), g x=(fieldLine H Z x).2.isHermitian.eigenvalues ∘ p) ∧
            (∀ j, DifferentiableAt ℝ (fun x => g x j) 0) ∧ DifferentiableAt ℝ τ 0 ∧
            ∀ (T : Finset (Fin K→Bool)), (T.card:ℝ)≤D/(K:ℝ)^17 →
              ∀ φ : ℝ→ℝ, DifferentiableAt ℝ φ 0 →
                τ 0*(D/(K:ℝ)^17)≤∑ j∈Tᶜ, |deriv (fun x => τ x*g x j-φ x) 0| := by
  have hs : (1/10:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [gaussian_trimmed_field_response,gaussian_path_all_prefixes_maximally_projective,
    gaussian_first_empty_field_response (1/10) (by norm_num) hs,
    LocalPatches.gaussian_first_crossing_local_width] with ω htrim hi hfield hcross
  filter_upwards [(tendsto_add_atTop_nat 1).eventually htrim,hcross] with k hh hc
  intro K D u H P
  obtain ⟨σ,hσ,he,hpre,_⟩ := hc
  have hσpos : 0<σ := (by unfold LocalPatches.localCrossingWidth; positivity : 0≤LocalPatches.localCrossingWidth K).trans_lt hσ
  have hfar : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! hl
    obtain ⟨w,hw,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 _).mpr hl
    have h := (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp ⟨w,hw,C,hC.trans (Nat.zero_le _),hfit⟩
    change orbitCircuitDistance H P σ≤1/10 at h
    linarith only [he,h]
  obtain ⟨i,j,_,hret⟩ := hfield k σ hσpos hfar
  refine ⟨σ,hσpos,he,hpre,?_⟩
  intro v q Z τ
  obtain ⟨g,hg,hz,hgerm⟩ := spectral_line_branches H Z (hi k).injective
  have hτ : DifferentiableAt ℝ τ 0 := (hret Z).differentiableAt
  have hzero : fieldLine H Z 0=H := by ext1; simp [fieldLine]
  have hpos : 0<τ 0 := by
    change 0<firstVisit (fieldLine H Z 0) σ 0 (1/10)
    rw [hzero]
    exact hσpos.trans_le (firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ)<1/10)).1.1
  refine ⟨g,hg,hgerm,fun l => (hz l).differentiableAt,hτ,?_⟩
  intro T hT φ hφ
  have hd (l) : deriv (fun x => τ x*g x l-φ x) 0 =
      deriv τ 0*H.2.isHermitian.eigenvalues l+τ 0*localMean u q l-deriv φ 0 := by
    have hh := ((hτ.hasDerivAt.mul (hz l)).sub hφ.hasDerivAt).deriv
    rw [hg] at hh
    exact hh
  simp only [hd]
  exact scaled_residual (localMean u q) H.2.isHermitian.eigenvalues T _ (τ 0) hpos
    (hh v T hT) (deriv φ 0) (deriv τ 0)

#print axioms gaussian_first_scalar_phase_speeds
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.TrimmedPhases
