import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.VisitWindows.PhysicalStrip
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.FirstReturn

/-! # Displacement of the first scalar return by a superlinear time window -/

open Filter MeasureTheory Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

private theorem sign_size {s : ℝ} (hs : s∈({-1,1}:Set ℝ)) : |s|=1 := by
  rcases Set.mem_insert_iff.mp hs with h|h
  · rw [h,abs_neg,abs_one]
  · rw [Set.mem_singleton_iff.mp h,abs_one]

private theorem first_date_outside {n : ℕ} (h : Coeff n) (t L : ℝ)
    (hole : ∀ u : ℝ, |u-t|≤L → 1/10 < orbitCircuitDistance (generator h) 0 u) :
    L < |visitDate (WithLp.toLp 2 h) 0-t| := by
  let u : PathShell n := WithLp.toLp 2 h
  exact lt_of_not_ge fun hl => (hole (visitDate u 0) hl).not_ge (visitDate_fit u 0)

/-- On either side of each onsite longitudinal field, some change at
most a⁻ᴷ erases every scalar fit within c K^(65/64) of the original first
scalar visit. The new first date moves by more than that radius, including
the change of the first robust crossing. -/
theorem gaussian_first_scalar_window_displacement :
    ∃ c>0, ∀ a∈Ioo (1:ℝ) 2, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let t := visitDate u 0
      let L := c*(K:ℝ)^(65/64:ℝ)
      ∀ v : Fin K, ∀ s∈({-1,1}:Set ℝ), ∃ x∈uIcc 0 (s/a^K),
        let u' : PathShell (k+1) := WithLp.toLp 2 (shift u.ofLp (.inl (v,2)) x)
        L < |visitDate u' 0-t| ∧ ∀ w : ℝ, |w-t|≤L → 1/10 < orbitCircuitDistance (generator u'.ofLp) 0 w := by
  obtain ⟨c,hc,hw⟩ := gaussian_missing_scalar_window
  refine ⟨c,hc,?_⟩
  intro a ha
  have ha₀ := zero_lt_one.trans ha.1
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 16 ha.1
  have hsmall := hlim.eventually_lt_const (zero_lt_one : (0:ℝ)<1)
  filter_upwards [hw,original_date_resolves ha.1 ha.2 (8*(2*π+1))] with ω hω hdate
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hω,hdate,(tendsto_add_atTop_nat 3).eventually hsmall] with k hn hd hscale
  intro K u t L v s hs
  have hk : (0:ℝ)<K := by dsimp only [K]; positivity
  have hp := pow_pos ha₀ K
  have habs : |s|=1 := sign_size hs
  have hd' : |s/a^K|=1/a^K := by rw [abs_div,habs,abs_of_pos hp]
  have hband : |s/a^K|≤1/(K:ℝ)^16 := by
    rw [hd']
    exact one_div_le_one_div_of_le (pow_pos hk 16) ((div_lt_one hp).mp hscale).le
  have hprod : 8*(2*π+1)*(K:ℝ)^17 < |(s/a^K)*t| := hd 0 (s/a^K) hd'.ge
  have hfit : orbitCircuitDistance (generator u.ofLp) 0 t ≤ 1/10 := visitDate_fit u 0
  obtain ⟨x,hx,hole⟩ := hn v (s/a^K) t hband hprod hfit
  exact ⟨x,hx,first_date_outside (shift u.ofLp (.inl (v,2)) x) t L hole,hole⟩

#print axioms gaussian_first_scalar_window_displacement
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
