import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.RelativeCircuit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.BudgetComparisons.BondTies
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.Precision.QuadraticBits
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.IntervalMinima.WindowScale

/-! # Exponential affordable time intervals from relative eigenphase counts -/

open Filter Real MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open PhaseBoundary.FiniteCertificates.BudgetComparisons
noncomputable section

/-- Real-part width at each edge of the projective error ball. The factor
in the numerator covers the dimension loss in correcting the relative phases. -/
def returnEdgeWidth (K m : ℕ) : ℝ := (2:ℝ)^(2*K+14)/(2:ℝ)^((K/m)^2)

private theorem width_le (m : ℕ) (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop, returnEdgeWidth (k+3) m ≤ 1/400 := by
  filter_upwards [AccuracyScales.IntervalMinima.windowBits_le_precision 12 m hm] with k hk
  let K := k+3
  have hK := AccuracyScales.IntervalMinima.prefix_le_windowBits k
  have he : 2*K+14+9 ≤ (K/m)^2 := by dsimp only [K]; omega
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^((K/m)^2))).mpr
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) he
  rw [pow_add (2:ℝ) (2*K+14) 9] at h
  norm_num at h
  nlinarith only [h,show 0≤(2:ℝ)^(2*K+14) by positivity]

/-- On the frozen chain, a circuit fitting at any date centers an affordable
interval of radius 2^(βK) at the same error. The extra cost comprises a
simulation of the lag and a correction quadratic in the edge population. -/
theorem gaussian_relative_edge_windows (β α : ℝ) (hβ : 0≤β) (hβα : β<α) (hα : α≤1) :
    ∃ m > 0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (pathPauliDisorderShell ω (k+1))
      let γ := returnEdgeWidth K m
      ∀ (v : ℝ) (C : TwoQubitCircuit K) (z : ℂ), ‖z‖=1 →
        let U := unitaryEvolution H.val v
        ‖U-z • C.eval.val‖≤1/10 →
        ∃ (V : unitary (Matrix (Fin K → Bool) (Fin K → Bool) ℂ)) (u : (Fin K → Bool) → ℂ),
          (∀ i, ‖u i‖=1) ∧ star V.val*(U*star (z • C.eval.val))*V.val=diagonal u ∧
            ∀ t : ℝ, |t-v|≤(2:ℝ)^(β*(K:ℝ)) →
              HasProjectiveCircuitApproximation K (1/10)
                (C.gateCount+((edgeLevels u γ).card^2+1)*(2*K+1)+⌊(2:ℝ)^(α*(K:ℝ))⌋₊)
                (unitaryEvolution H.val t) := by
  obtain ⟨m,hm,hcompiler⟩ := LocalPatches.gaussian_quadratic_precision_compiler β α hβ hβα hα
  refine ⟨m,hm,?_⟩
  filter_upwards [hcompiler] with ω hw
  filter_upwards [hw,width_le m hm] with k hsim hsmall
  intro K H γ v C z hz U hfit
  let A := (⟨U,unitaryEvolution_mem_unitary H.2 v⟩ : unitary (LocalPatches.Register K))
  obtain ⟨V,u,hu,hV,hgain⟩ := relative_cluster_gain (by dsimp [K]; omega) A C z hz hfit
  refine ⟨V,u,hu,hV,?_⟩
  let e := 1/(2:ℝ)^((K/m)^2)
  let b := (16*(2:ℝ)^K)⁻¹
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hγ : 0 ≤ γ := by dsimp only [γ,returnEdgeWidth]; positivity
  have hh : γ*b/64*b=e := by
    dsimp only [γ,returnEdgeWidth,b,e]
    rw [Nat.mul_comm 2 K,pow_add,pow_mul]
    norm_num
    field_simp
    ring
  have hb : b ≤ 1 := by
    have hD : 1≤(2:ℝ)^K := one_le_pow₀ (by norm_num)
    dsimp only [b]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hD]
  have hb0 : 0≤b := by dsimp only [b]; positivity
  have heγ : e ≤ γ/64 := by
    rw [←hh]
    exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hγ) (by norm_num))
      hb hb0 (by positivity)).trans_eq (by ring)
  have herr : sqrt ((1/10:ℝ)^2-e)+e ≤ 1/10 := by
    have hsl : sqrt ((1/10:ℝ)^2-e) ≤ 1/10-e := sqrt_le_iff.mpr
      ⟨by change γ ≤ 1/400 at hsmall; linarith only [heγ,hsmall],
        by nlinarith only [he,sq_nonneg e]⟩
    linarith only [hsl]
  have hg := hgain γ hγ hsmall
  change HasProjectiveCircuitApproximation K (sqrt ((1/10:ℝ)^2-(γ*b/64)*b)) _ (unitaryEvolution H.val v) at hg
  rw [hh] at hg
  intro t ht
  have h := affordable_add_time H hg (hsim (t-v) ht)
  rw [show v+(t-v)=t by ring] at h
  exact LocalPatches.approx_enlarge h herr le_rfl

#print axioms gaussian_relative_edge_windows
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
