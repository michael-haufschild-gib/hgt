import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.RelativeCircuit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.FirstContact

/-! # Time gained at the actual first return from near-edge eigenphase counts -/

open Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons
noncomputable section

/-- Every circuit realizing the first physical return admits a quantitative
advance. Counting its relative eigenphases near the two arc edges determines
the cost, while the chosen edge width determines the gain in physical time. -/
theorem gaussian_first_wait_edge_gain :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ s ≤ P, let v := firstVisit H σ s (1/10)
        let U := unitaryEvolution H.val v
        ∀ (C : TwoQubitCircuit K) (z : ℂ), C.gateCount ≤ s → ‖z‖=1 → ‖U-z • C.eval.val‖≤1/10 →
          ∃ (V : unitary (Matrix (Fin K → Bool) (Fin K → Bool) ℂ)) (u : (Fin K → Bool) → ℂ),
            (∀ i, ‖u i‖=1) ∧ star V.val*(U*star (z • C.eval.val))*V.val=diagonal u ∧
            ‖U-z • C.eval.val‖=1/10 ∧ ∀ γ : ℝ, 0≤γ → γ≤1/400 →
              let b := (16*(2:ℝ)^K)⁻¹
              let j := s+((edgeLevels u γ).card^2+1)*(2*K+1)
              firstVisit H σ j (1/10) ≤ v-min (v-σ)
                ((1/10-Real.sqrt ((1/10:ℝ)^2-(γ*b/64)*b))/(1+circuitHamiltonianSpectralWidth H/2)) := by
  filter_upwards [gaussian_first_return_active_rank] with ω hw
  filter_upwards [hw] with k hk
  intro K H P σ s hs v U C z hC hz hfit
  let A := (⟨U,unitaryEvolution_mem_unitary H.2 v⟩ : unitary (Matrix (Fin K → Bool) (Fin K → Bool) ℂ))
  obtain ⟨V,u,hu,hV,hgain⟩ := relative_cluster_gain (by dsimp [K]; omega) A C z hz hfit
  refine ⟨V,u,hu,hV,((hk s hs).2 C z hC hz hfit).1,?_⟩
  intro γ hγ hγ' b j
  let δ := Real.sqrt ((1/10:ℝ)^2-(γ*b/64)*b)
  obtain ⟨w,hw,F,hF,hd⟩ := hgain γ hγ hγ'
  have ha : orbitCircuitDistance H j v ≤ δ := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
    ⟨w,hw,F,hF.trans (Nat.add_le_add_right hC _),hd⟩
  have he : δ≤1/10 := Real.sqrt_le_iff.mpr ⟨by norm_num,by
    apply sub_le_self
    have hb : 0≤b := by dsimp only [b]; positivity
    exact mul_nonneg (div_nonneg (mul_nonneg hγ hb) (by norm_num)) hb⟩
  have hp : (0:ℝ)<1/10 := by norm_num
  have hh := ElapsedWindow.first_visit_margin H σ j hp (firstVisit_isLeast H σ s hp).1.1 (ha.trans he)
  apply hh.trans
  apply sub_le_sub_left
  apply min_le_min_left
  obtain ⟨L,hL,_⟩ := orbitCircuitDistance_lipschitz_spectralWidth H j
  apply div_le_div_of_nonneg_right (sub_le_sub_left ha _)
  rw [←hL]
  positivity

#print axioms gaussian_first_wait_edge_gain
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
