import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.Sites

/-! # Uniform inverse-power moment tests on a frozen chain -/

open MeasureTheory Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Almost surely every longitudinal coordinate on each sufficiently long
prefix passes its quadratic moment test at normalized size 2/K¹². -/
theorem frozen_site_tests :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ v : Fin (n+2), 2*(2:ℝ)^(n+2)/((n+2:ℕ):ℝ)^12 ≤
        |fieldTest (fun i => pathPauliDisorderShell ω n i) (.inl (v,2))| := by
  let K (n : ℕ) : ℝ := (n+2:ℕ)
  let r (n : ℕ) := 1/(K n)^3
  let A (n : ℕ) := {ω | ∃ v : Fin (n+2),
    |fieldTest (fun i => pathPauliDisorderShell ω n i) (.inl (v,2))| < 2*(2:ℝ)^(n+2)*(r n)^4}
  have hk (n : ℕ) : 0<K n := Nat.cast_pos.mpr (by omega)
  have hs : Summable fun n => pathPauliDisorderLaw.real (A n) := by
    have hp := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
    apply (hp.mul_left 8).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply (all_site_tail n (r:=r n) (one_div_pos.mpr (pow_pos (hk n) _))).trans
    change 8*K n*(1/(K n)^3)≤8*(1/(K n)^2)
    exact le_of_eq (by field_simp [(hk n).ne'])
  have hgood : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ω∉A n := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top
  filter_upwards [hgood] with ω hh
  filter_upwards [hh] with n hn v
  have hv := le_of_not_gt (fun h => hn ⟨v,h⟩)
  change 2*(2:ℝ)^(n+2)*(1/(K n)^3)^4 ≤ _ at hv
  simpa only [div_eq_mul_inv,one_mul,inv_pow,←pow_mul,K] using hv

#print axioms frozen_site_tests
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
