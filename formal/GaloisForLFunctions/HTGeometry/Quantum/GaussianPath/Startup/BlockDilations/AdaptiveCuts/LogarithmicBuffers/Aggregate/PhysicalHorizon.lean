import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.DateTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.TimeGrids.FirstDip

/-! # An extensive physical gate floor through a logarithmically corrected K^(10/9) horizon -/

open Real Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

private theorem aggregateSeamHorizon_le_sq {δ : ℝ} (hδ : δ≤1) :
    ∀ᶠ k : ℕ in atTop, δ*aggregateSeamHorizon k≤(k:ℝ)^2 := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)
  filter_upwards [ht,eventually_ge_atTop 1] with k hl hk
  have hK : 1≤(k:ℝ) := by exact_mod_cast hk
  have hlog : 1≤log (k:ℝ) := hl
  have hden := Real.one_le_rpow hlog (by norm_num : (0:ℝ)≤19/9)
  have hn := (rpow_pos_of_pos (zero_lt_one.trans_le hK) (10/9:ℝ)).le
  apply (mul_le_of_le_one_left (div_nonneg hn (zero_le_one.trans hden)) hδ).trans
  apply (div_le_self hn hden).trans
  simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le hK (by norm_num : (10/9:ℝ)≤((2:ℕ):ℝ))

/-- Almost surely on one nested chain, a positive density of gates is
necessary at every physical date from inverse size through K^(10/9)/(log K)^(19/9). -/
theorem gaussian_aggregate_gate_floor :
    ∃ τ>0, ∃ A>0, ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      ∀ t : ℝ, A≤K * |t| → |t|≤δ*aggregateSeamHorizon K → ∀ s : ℕ,
        HasProjectiveCircuitApproximation (n+2) (1/4) s
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) → τ*K<(s:ℝ) := by
  obtain ⟨τ,hτ,a,ha,δ,hδ,E,hE,hp⟩ := gaussian_aggregate_date_tail
  let T (n : ℕ) := δ*aggregateSeamHorizon ((n+2:ℕ):ℝ)
  have htop : ∀ᶠ n : ℕ in atTop, T n≤((n+2:ℕ):ℝ)^2 :=
    (tendsto_add_atTop_nat 2).eventually (aggregateSeamHorizon_le_sq hδ.2)
  obtain ⟨κ,hκ,A,hA,hfloor⟩ := physical_floor_from_date_tail hτ ha T E htop hE hp
  exact ⟨κ,hκ,A,hA,δ,hδ.1,hfloor⟩

/-- Two low-budget visits must cluster on the inverse-size scale or
be separated by more than the full superlinear exclusion horizon. -/
theorem gaussian_aggregate_visit_spacing :
    ∃ κ>0, ∃ A>0, ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ (t w : ℝ) (r s : ℕ) (e f : ℝ), e+f≤1/4 → (r+s:ℕ)≤κ*K →
        HasProjectiveCircuitApproximation (n+2) e r (unitaryEvolution H t) →
        HasProjectiveCircuitApproximation (n+2) f s (unitaryEvolution H w) →
        |w-t|<A/K ∨ δ*aggregateSeamHorizon K < |w-t| := by
  obtain ⟨κ,hκ,A,hA,δ,hδ,h⟩ := gaussian_aggregate_gate_floor
  exact ⟨κ,hκ,A,hA,δ,hδ,visit_spacing_from_floor κ A _ h⟩

/-- On both sides of the actual first low visit after the near-Hilbert
crossing, an inverse-size lag already forces an extensive combined
cost. This persists throughout the superlinear window. -/
theorem gaussian_aggregate_first_dip :
    ∃ κ>0, ∃ A>0, ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H : selfAdjoint (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω n),isSelfAdjoint_pathHamiltonian _⟩
      ∀ (s r : ℕ) (h : ℝ), A/K≤|h| → |h|≤δ*aggregateSeamHorizon K →
        let v := RepeatedGates.PhysicalBlocks.firstLowAfterCrossing ω n s
        HasProjectiveCircuitApproximation (n+2) (3/20) r (unitaryEvolution H.val (v+h)) →
        κ*K<((s+r:ℕ):ℝ) := by
  obtain ⟨κ,hκ,A,hA,δ,hδ,hg⟩ := gaussian_aggregate_visit_spacing
  exact ⟨κ,hκ,A,hA,δ,hδ,first_dip_from_spacing κ A _ hg⟩

#print axioms gaussian_aggregate_gate_floor
#print axioms gaussian_aggregate_visit_spacing
#print axioms gaussian_aggregate_first_dip
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
