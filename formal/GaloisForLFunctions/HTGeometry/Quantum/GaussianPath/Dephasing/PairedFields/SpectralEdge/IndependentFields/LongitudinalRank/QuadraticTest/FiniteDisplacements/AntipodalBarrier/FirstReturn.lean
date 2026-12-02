import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.FirstReturns
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.FieldPath

/-! # Discontinuity of the first scalar return under one longitudinal field change -/

open MeasureTheory Filter Finset Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open PrescribedTimes ShortWindows ReturnExcursions

noncomputable section

theorem visitDate_fit {n : ℕ} (u : PathShell n) (s : ℕ) :
    orbitCircuitDistance (generator u.ofLp) s (visitDate u s) ≤ 1/10 := by
  let x := fun i => u (pathCoeffEquiv n i)
  have hh := (ElapsedWindow.first_wait_fit n (nearHilbertContinuousCircuitBudget (n+2)) s x).2
  change pathGateDistance n s x (visitDate u s) ≤ 1/10 at hh
  unfold pathGateDistance at hh
  unfold orbitCircuitDistance
  rwa [show numberedGenerator n x=pathHamiltonian u from numberedGenerator_shell _] at hh

/-- On either side of every longitudinal field, the first scalar-return
date has a discontinuity within a⁻ᴷ for each fixed 1 < a < 2. At every
field the date is measured from that field's own robust crossing. -/
theorem gaussian_first_scalar_return_discontinuity {a : ℝ} (ha : 1<a) (ha₂ : a<2) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      ∀ (v : Fin K) (d : ℝ), 1/a^K≤|d| → |d|≤1/(K:ℝ)^16 →
        ∃ x∈uIcc 0 d, ¬ContinuousWithinAt
          (fun y => visitDate (WithLp.toLp 2 (shift u.ofLp (.inl (v,2)) y)) 0) (uIcc 0 d) x := by
  filter_upwards [gaussian_antipodal_barrier,original_date_resolves ha ha₂ (8*(2*π+1))] with ω hh hs
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hh,hs] with k hn hscale
  intro K u v d hl hu
  let q : PathLabel (k+1) := .inl (v,2)
  let u' (x : ℝ) : PathShell (k+1) := WithLp.toLp 2 (shift u.ofLp q x)
  let τ (x : ℝ) := visitDate (u' x) 0
  change ∃ x∈uIcc 0 d, ¬ContinuousWithinAt τ (uIcc 0 d) x
  by_contra! hall
  have hzero : τ 0=visitDate u 0 := by simp only [τ,u',shift_zero,WithLp.toLp_ofLp]
  have hprod : 8*(2*π+1)*(K:ℝ)^17 < |d*τ 0| := by rw [hzero]; exact hscale 0 d hl
  have hd := abs_pos.mp ((one_div_pos.mpr (pow_pos (zero_lt_one.trans ha) K)).trans_le hl)
  obtain ⟨x,_,_,_,_,_,_,_,hfloor⟩ := hn v d hd hu τ hall hprod ∅ (by simp; positivity)
  have hfit := visitDate_fit (u' x) 0
  change orbitCircuitDistance (generator (shift u.ofLp q x)) 0 (τ x) ≤ 1/10 at hfit
  exact (show (1/10:ℝ)<sqrt 2 from (by norm_num : (1/10:ℝ)<1).trans_le (one_le_sqrt.mpr (by norm_num))).not_ge
    (hfloor.trans hfit)

#print axioms gaussian_first_scalar_return_discontinuity
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
