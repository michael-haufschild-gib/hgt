import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.PhysicalFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.GaussianRate

/-! # Sharp affordable frequency and mean spacing on the original first-wait lattice -/

open Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AdaptiveSampling PrecisionReturns
noncomputable section

private theorem subcritical_below_divisor {s : ℕ → ℕ} (hs : SharpOccupation.subcriticalBudget s)
    (q : ℕ) (hq : 0<q) : ∀ᶠ n : ℕ in atTop, s n≤2^n/(q*(n+1)) := by
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
  filter_upwards [hs.eventually_lt_const (one_div_pos.mpr hq')] with n hn
  have hD : 0<(2:ℝ)^n := by positivity
  have h := ((div_lt_div_iff₀ hD hq').mp hn).le
  rw [one_mul] at h
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hq (Nat.succ_pos _))).mpr
  have hsmall : (s n:ℝ)*((q:ℝ)*((n:ℝ)+1))≤(2:ℝ)^n := calc
    _ = (((n:ℝ)+1)*(s n:ℝ))*q := by ring
    _ ≤ (((n:ℝ)+1)*((s n:ℝ)+1))*q := by gcongr; linarith
    _ ≤ _ := h
  exact_mod_cast hsmall

/-- At the same one-tenth error defining the first scalar contact, all
subcritical budgets have sharp occupation and reciprocal mean spacing
on every integer subdivision of the clock through that contact. The
record limit precedes the qubit limit. -/
theorem gaussian_first_wait_tick_rates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ s : ℕ → ℕ, SharpOccupation.subcriticalBudget s →
      ∀ b : ℝ, SharpOccupation.physicalArc (1/10)<b → ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := 2^K
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          let Δ := firstVisit H σ 0 (1/10)-σ
          0 < Δ ∧ ∀ (m : ℕ) (_ : 0 < m), let τ := Δ/(m:ℝ)
            IsLeast {n : ℕ | σ+(n:ℝ)*τ∈SharpOccupation.visitSet H 0 (1/10)} m ∧
            ∀ j ≤ s K, let A := SharpOccupation.visitSet H j (1/10)
              let hit (n : ℕ) := σ+(n:ℝ)*τ∈A
              ∃ p∈Icc ((SharpOccupation.physicalArc (1/10))^(D-1)) (b^D),
                Tendsto (fun n => (timeLaw σ τ n).real A) atTop (𝓝 p) ∧
                Tendsto (fun n : ℕ => (Nat.nth hit n:ℝ)/n) atTop (𝓝 p⁻¹) := by
  have he : (0:ℝ)<1/10 := by norm_num
  have ht : (1/10:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let x := SharpOccupation.physicalArc (1/10)
  obtain ⟨hx,hε⟩ := SharpOccupation.physicalArc_spec he ht
  filter_upwards [gaussian_first_wait_frequency_floor,gaussian_hilbert_budget] with ω hlow hu s hs b hxb
  have hlim := (tendsto_const_nhds (x:=Real.log x)).add (tendsto_const_div_atTop_nhds_zero_nat (32*Real.log 2))
  obtain ⟨q,hq,hlog⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually_lt_const (by rw [add_zero]; exact Real.log_lt_log hx.1 hxb))).exists
  have hcut := (tendsto_add_atTop_nat 3).eventually (subcritical_below_divisor hs q hq)
  filter_upwards [hlow,hu q hq x hx b (hx.1.trans hxb) hlog,hcut] with k hlo hup hbudget
  intro K D H P
  obtain ⟨σ,hσ,hcross,hpre,hpos,hfreq⟩ := hlo
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro Δ
  refine ⟨hpos,?_⟩
  intro m hm τ
  obtain ⟨hfirst,hfreq'⟩ := hfreq m hm
  refine ⟨hfirst,?_⟩
  intro j hj A hit
  obtain ⟨p,hp,hf,hmean⟩ := hfreq' j
  refine ⟨p,⟨hp,?_⟩,hf,hmean⟩
  apply le_of_tendsto hf
  have hτ : 0<τ := div_pos hpos (Nat.cast_pos.mpr hm)
  filter_upwards [hup σ τ hτ.ne'] with M hM
  simpa only [x,hε] using (hM j (hj.trans hbudget)).le

#print axioms gaussian_first_wait_tick_rates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
