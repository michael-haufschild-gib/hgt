import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Conditional
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPathCoefficientMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPathMicroscopicCircuitOrder

/-! # Two frozen chains and one longitudinal direction

For almost every fixed base chain, almost every choice of the
second chain works on all sufficiently long prefixes. Only the
onsite Z components of the second chain enter the perturbation. -/

open Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {n : ℕ}
open Orbit Repulsion UniformResponse
open scoped ENNReal

theorem prefix_exclusion (F : ∀ k, Set (Coeff (k+1))) (C : ℝ)
    (h : ∀ᶠ k : ℕ in atTop, (fieldLaw (k+1)).real (F k) ≤ C*(1/((k+3:ℕ):ℝ)^2)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, draw (k+1) ω ∉ F k := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  let A k := if m ≤ k then draw (k+1) ⁻¹' F k else ∅
  have hp (k : ℕ) : pathPauliDisorderLaw (A k) ≤ ENNReal.ofReal (C*(1/((k+3:ℕ):ℝ)^2)) := by
    by_cases hk : m ≤ k
    · rw [show A k = draw (k+1) ⁻¹' F k from if_pos hk]
      have hμ := BlockDilations.prefix_measure (k+1)
      apply (Measure.le_map_apply (μ:=pathPauliDisorderLaw)
        hμ.measurable.aemeasurable (F k)).trans
      rw [hμ.map_eq]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (hm k hk))
    · rw [show A k = ∅ from if_neg hk,measure_empty]
      exact bot_le
  have hs := (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have hgood : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ A k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (hs.mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hp)
  filter_upwards [hgood] with ω hw
  filter_upwards [hw,eventually_ge_atTop m] with k hk hk'
  rwa [show A k = draw (k+1) ⁻¹' F k from if_pos hk'] at hk

private theorem masked (y : Coeff n) : mass (longitudinal y) ≤ mass y := by
  apply sum_le_sum
  intro l _
  rcases l with ⟨j,a⟩ | b
  · by_cases h : a=2 <;> simp [longitudinal,h,abs_nonneg]
  · simp [longitudinal,abs_nonneg]

theorem light :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      mass (draw (k+1) ω) ≤ ((k+3:ℕ):ℝ)^2 := by
  obtain ⟨_,b,_,_,h⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨m,hm⟩ := exists_nat_gt (12+b)
  filter_upwards [h] with ω hw
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hw,eventually_ge_atTop m] with k hk hk'
  apply (path_pauli_coefficient_mass_le (pathPauliDisorderShell ω (k+1)) b hk.2).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (hm.le.trans (by exact_mod_cast (show m ≤ k+3 by omega))) (by positivity)

theorem typical :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᵐ ξ ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let x := draw (k+1) ω
      let y := longitudinal (draw (k+1) ξ)
      Usable x y ∧ mass x ≤ ((k+3:ℕ):ℝ)^2 ∧ mass y ≤ ((k+3:ℕ):ℝ)^2 ∧
        ∀ v : Coeff (k+1), rise variation x v ≤ UniformResponse.rate (k+1)*mass v^2 := by
  have hb := prefix_exclusion (fun k => {x | ¬prepared (k+1) x}) _ section_price
  filter_upwards [hb,light,gaussian_spread] with ω hw hx hs
  let F (k : ℕ) := {y | ¬Usable (draw (k+1) ω) (longitudinal y)}
  have hy : ∀ᵐ ξ ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, draw (k+1) ξ ∉ F k := by
    apply prefix_exclusion F 1
    filter_upwards [hw] with k hk
    rw [one_mul]
    exact price _ (not_not.mp hk)
  filter_upwards [hy,light] with ξ hξ hz
  filter_upwards [hξ,hx,hz,(tendsto_add_atTop_nat 1).eventually hs] with k hk hx' hz' hs'
  exact ⟨not_not.mp hk,hx',(masked _).trans hz',hs'⟩

#print axioms typical

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
