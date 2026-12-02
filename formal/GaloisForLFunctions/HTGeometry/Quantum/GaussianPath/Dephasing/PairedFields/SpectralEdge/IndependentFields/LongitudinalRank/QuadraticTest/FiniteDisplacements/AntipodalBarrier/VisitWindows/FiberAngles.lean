import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.VisitWindows.UnwrappedLags
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.FieldPath

/-! # Two nearby scalar visits of a field-shifted chain have the same relative windings -/

open Finset MeasureTheory Filter Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open SharpOccupation
open private shift_difference from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.DeletionPrice
noncomputable section

private theorem arc_room : 4*arcsin (1/8)<2*π*(1-2*physicalArc (1/10)) := by
  have hπ : π/6∈Icc (-(π/2)) (π/2) := ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩
  have h (y : ℝ) (h₀ : 0≤y) (hy : y<1/2) : arcsin y<π/6 :=
    (arcsin_lt_iff_lt_sin ⟨by linarith only [h₀],by linarith only [hy]⟩ hπ).mpr
      (by rwa [sin_pi_div_six])
  unfold physicalArc
  field_simp [pi_ne_zero]
  nlinarith only [h (1/8) (by norm_num) (by norm_num),h ((1/10)/2) (by norm_num) (by norm_num)]

/-- A pair of scalar fits one tenth from identity gives a lag fit at
one fifth. Transporting it back to the original generator costs |x(t-u)|. -/
private theorem lag_transfer {n : ℕ} (h : Coeff n) (q : PathLabel n) (x t u : ℝ)
    (ht : orbitCircuitDistance (generator (shift h q x)) 0 t ≤ 1/10)
    (hu : orbitCircuitDistance (generator (shift h q x)) 0 u ≤ 1/10)
    (hsmall : |u-t| * |x|≤1/20) :
    HasProjectiveCircuitApproximation (n+2) (1/4) 0 (unitaryEvolution (generator h).val |u-t|) := by
  let F := generator (shift h q x)
  let E := generator h
  have hf := affordable_add_time F (x:= -t) (y:=u)
    (((hasProjectiveCircuitApproximation_iff_infDist ..).mpr ht).neg_time F)
    ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hu)
  rw [show -t+u=u-t by ring] at hf
  have hab : HasProjectiveCircuitApproximation (n+2) (1/10+1/10) 0 (unitaryEvolution F.val |u-t|) := by
    rcases le_total 0 (u-t) with hp|hp
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp]
      exact hf.neg_time F
  obtain ⟨a,ha,C,hC,hfit⟩ := hab
  refine ⟨a,ha,C,hC,?_⟩
  have hn := norm_unitaryEvolution_sub_le E.val F.val E.2 F.2 |u-t|
  have hfield : ‖E.val-F.val‖=|x| := by
    rw [norm_sub_rev,show F.val-E.val=(x:ℂ) • finitePauliMatrix (pathWord q) from shift_difference ..,
      norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [hfield,abs_abs] at hn
  exact (norm_sub_le_norm_sub_add_norm_sub _ (unitaryEvolution F.val |u-t|) _).trans
    (by linarith only [hn,hfit,hsmall])

/-- If the shifted field has two scalar visits within the superlinear
horizon, every relative unwrapped gap moves less than the separation
between two distinct winding intervals. -/
theorem gaussian_fiber_angles :
    ∃ δ>0, ∃ η>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let h := (pathPauliDisorderShell ω n).ofLp
      ∀ (q : PathLabel n) (x t u : ℝ), |u-t| ≤ δ*K^(65/64:ℝ) → |u-t| * |x|≤η →
        let F := generator (shift h q x)
        orbitCircuitDistance F 0 t ≤ 1/10 → orbitCircuitDistance F 0 u ≤ 1/10 →
        ∀ i j, |(u-t)*(F.2.isHermitian.eigenvalues i-F.2.isHermitian.eigenvalues j)/(2*π)| <
          1-2*physicalArc (1/10) := by
  obtain ⟨δ,hδ,hh⟩ := gaussian_unwrapped_scalar_lags
  let R := 2*π*(1-2*physicalArc (1/10))-4*arcsin (1/8)
  have hR : 0<R := sub_pos.mpr arc_room
  refine ⟨δ,hδ,min (1/20) (R/4),lt_min (by norm_num) (by positivity),?_⟩
  filter_upwards [hh] with ω hw
  filter_upwards [hw] with n hn
  intro K h q x t u htime hsl F ht hu i j
  let E := generator h
  have he k : |energy (shift h q x) k-energy h k|≤|x| := by
    have hg := (energy_lipschitz h q k).dist_le_mul x 0
    simpa only [Real.dist_eq,shift_zero,NNReal.coe_one,one_mul,sub_zero] using hg
  have hgap : |energy (shift h q x) i-energy (shift h q x) j|≤circuitHamiltonianSpectralWidth E+2*|x| := by
    have hp := abs_sub_le_width univ_nonempty (energy h) i j
    change |energy h i-energy h j|≤circuitHamiltonianSpectralWidth E at hp
    have hi := abs_sub_le (energy (shift h q x) i) (energy h i) (energy (shift h q x) j)
    have hj := abs_sub_le (energy h i) (energy h j) (energy (shift h q x) j)
    rw [abs_sub_comm (energy h j)] at hj
    linarith only [hi,hj,hp,he i,he j]
  have hwidth := hn |u-t| ⟨abs_nonneg _,htime⟩ (lag_transfer h q x t u ht hu (hsl.trans (min_le_left ..)))
  change |u-t| * circuitHamiltonianSpectralWidth E≤4*arcsin (1/8) at hwidth
  rw [abs_div,abs_mul,abs_of_pos two_pi_pos,div_lt_iff₀ two_pi_pos]
  have hm := mul_le_mul_of_nonneg_left hgap (abs_nonneg (u-t))
  have hr := hsl.trans (min_le_right ..)
  change |u-t| * |energy (shift h q x) i-energy (shift h q x) j| < _
  dsimp only [R] at hr hR
  linarith only [hm,hr,hwidth,hR]

#print axioms gaussian_fiber_angles
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
