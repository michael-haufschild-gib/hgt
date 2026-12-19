import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.RenewedGrowth.DipArithmetic
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.GaussianWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.Horizon
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.FixedDateCeiling

/-!
# Every dip of the spread is V-shaped

On the Gaussian chain the floors and ceilings for the spread of U_τ from the identity transfer
to every date s at which the evolution has a fit of spread R, through the lag law
|τ| ∈ D(r + R, ε + ε') whenever s ∈ D(R, ε) and s + τ ∈ D(r, ε'):

* ballistic regrowth: for |τ| ≤ T and large K, every fit at s ± τ (error ε' with
  ε + ε' ≤ 1/20) has spread above |τ|/8 - 2 - R;
* on polynomial horizons the regrowth floor is of order log K / log |τ|, less R;
* for fixed τ and large K, s ± τ have fits of spread R + ⌊80 log K / log log K⌋.

This holds at all dips simultaneously, including returns at doubly exponential dates: after
every return to low spread the spread grows again at least ballistically, and before it the
spread decreases at most ballistically.
-/

open Filter MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.RenewedGrowth
open UntouchedSites SpreadPlateau SharpOccupation
noncomputable section

/-- **Ballistic regrowth around every dip.** Almost surely, for every horizon T, on all long
enough prefixes: if the evolution has a fit of spread R at error ε at a date s, then for
|τ| ≤ T with 8(r + R + 2) ≤ |τ| it has no fit of spread r at error ε' at s + τ, whenever
ε + ε' ≤ 1/20. -/
theorem gaussian_dip_regrowth :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ T : ℝ, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Register (n+2)) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω n), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R r : ℕ, ∀ ε ε' : ℝ, ε+ε' ≤ 1/20 → ∀ s τ : ℝ, |τ| ≤ T → 8*((r:ℝ)+R+2) ≤ |τ| →
        s ∈ spreadVisitSet H R ε → s+τ ∉ spreadVisitSet H r ε' := by
  filter_upwards [gaussian_ballistic_spread_floor] with ω hω T
  filter_upwards [hω T] with n hn
  intro H R r ε ε' hεε s τ hT hτ hs hsτ
  obtain ⟨c, hc, V, hVu, hVs, hV⟩ := abs_mem_spreadVisitSet H hs hsτ
  have hV' : ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) |τ|-c • V‖ ≤
      ε'+ε := hV
  have := hn |τ| hT (r+R) (by push_cast; linarith) V hVu hVs c hc
  linarith

/-- **Regrowth on polynomial horizons.** Almost surely, on all long enough prefixes of n + 2
sites: if ((10⁵(m+1)²2^k)^(200(m+1)) ≤ n, (m - 1)2^k ≤ |τ| ≤ m 2^k and 16(r + R + 2) ≤ m, a
fit of spread R at error ε at s excludes fits of spread r at error ε' at s + τ, whenever
ε + ε' ≤ 1/20. -/
theorem gaussian_dip_regrowth_polynomial :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Register (n+2)) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω n), isSelfAdjoint_pathHamiltonian _⟩
      ∀ m k : ℕ, ((10:ℝ)^5*((m:ℝ)+1)^2*2^k)^(200*(m+1)) ≤ n → ∀ R r : ℕ, 16*(r+R+2) ≤ m →
        ∀ ε ε' : ℝ, ε+ε' ≤ 1/20 → ∀ s τ : ℝ, (m:ℝ)-1 ≤ |τ|/2^k → |τ|/2^k ≤ m →
          s ∈ spreadVisitSet H R ε → s+τ ∉ spreadVisitSet H r ε' := by
  filter_upwards [gaussian_ballistic_horizon] with ω hω
  filter_upwards [hω] with n hn
  intro H m k hK R r hm ε ε' hεε s τ h1 h2 hs hsτ
  obtain ⟨c, hc, V, hVu, hVs, hV⟩ := abs_mem_spreadVisitSet H hs hsτ
  have hV' : ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) |τ|-c • V‖ ≤
      ε'+ε := hV
  have := hn m k hK |τ| h1 h2 (r+R) hm V hVu hVs c hc
  linarith

/-- **Regrowth ceiling around every dip.** Almost surely, for every τ ≥ 0 and ε' > 0, on all
long enough prefixes of K = n + 2 sites: a fit of spread R at error ε at s gives fits of
spread R + ⌊80 log K / log log K⌋ at error ε + ε' at s + τ and at s - τ. -/
theorem gaussian_dip_ceiling :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ τ : ℝ, 0 ≤ τ → ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Register (n+2)) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω n), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R : ℕ, ∀ ε s : ℝ, s ∈ spreadVisitSet H R ε →
        s+τ ∈ spreadVisitSet H (R+⌊80*log ((n:ℝ)+2)/log (log ((n:ℝ)+2))⌋₊) (ε+ε') ∧
        s-τ ∈ spreadVisitSet H (R+⌊80*log ((n:ℝ)+2)/log (log ((n:ℝ)+2))⌋₊) (ε+ε') := by
  filter_upwards [gaussian_fixed_date_ceiling] with ω hω τ hτ ε' hε'
  filter_upwards [hω τ hτ ε' hε'] with n hn
  intro H R ε s hs
  obtain ⟨V, hVu, hVs, hV⟩ := hn
  have hτm : τ ∈ spreadVisitSet H ⌊80*log ((n:ℝ)+2)/log (log ((n:ℝ)+2))⌋₊ ε' :=
    ⟨1, norm_one, V, hVu, hVs, by rw [one_smul]; exact hV⟩
  refine ⟨add_mem_spreadVisitSet H hs hτm, ?_⟩
  rw [sub_eq_add_neg]
  exact add_mem_spreadVisitSet H hs (neg_mem_spreadVisitSet H hτm)

#print axioms gaussian_dip_regrowth
#print axioms gaussian_dip_regrowth_polynomial
#print axioms gaussian_dip_ceiling

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.RenewedGrowth
