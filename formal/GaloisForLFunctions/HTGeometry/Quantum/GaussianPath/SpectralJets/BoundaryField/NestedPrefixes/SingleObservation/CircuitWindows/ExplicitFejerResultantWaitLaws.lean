import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.EffectiveRk3ThresholdDichotomy
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCrossingWaitBoundary
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Resolved.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.JointHaar
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.AbsoluteDetuning
import GaloisForLFunctions.HTGeometry.AffineEigenbranchGeneralSecondOrderLaw
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Explicit Fejér–Resultant Exterior Thresholds and `Ω_rk3` Virtual-Superexchange Post-Crossing Wait Laws

This module establishes five unconditional results governing post-crossing waits on the
`U(2)^⊗K`-invariant full-bond-rank and nonzero-field bulk event `bondRankThreeFieldEvent n η`
(`Ω_rk3(n, η)`) and discharging `Nat.find` in exterior capture thresholds via `(D - 1)`-fold Fejér
convolution and Gaussian-integer terminal-slope orbit polynomials:

1. `rk3_virtual_superexchange_floor_and_zero_delay_grid_dichotomy`: an `SO(3)`-invariant
   determinant-Gram inequality
   `4 * B_L.det ^ 2 * B_R.det ^ 2 ≤ bondLongitudinalNormSq B_L nvec * bondLongitudinalNormSq B_Rᵀ nvec * frobSq3 (secularSuperexchangeMatrix B_L B_R O) ^ 2`
   lower-bounding the secular three-body virtual superexchange coupling across any gapped spin and
   any local Zeeman axis `nvec ∈ S²` on `Ω_rk3(n, η)`, paired with post-crossing short-delay grid
   persistence above `4 * (1 / 2) ^ D` on `Ω_rk3(k + 1, η)` across all delays
   `d ∈ [0, localCrossingWidth (k + 3)]`.
2. `rk3_short_wait_gaussian_suppression_and_resolved_contrast_dichotomy`: super-exponential
   Gaussian suppression of short half-budget post-crossing waits and large onsite fields on
   `Ω_rk3`, together with the almost-sure eventual zero-delay dichotomy on
   `Ω_rk3(k + 1, (k + 3)⁻²)` between `(11 / 10) ^ D < v_s - σ_k` and macroscopic `(D / 4)`-Hamming
   `resolvedContrast`.
3. `explicit_fejer_convolution_majorant_packetCapture`: explicit `(2 ^ K - 1)`-fold Fejér
   convolution majorization of `packetCapture H E r s (19 / 160)` on `UnitAddTorus` at frequency
   cutoff `M = 204800 * 2 ^ K` with `c_0 ≤ 2 * (frameCapacity K s (1 / 8)).toReal`,
   `‖d_ν‖ ≤ c_0`, and strengthened base-`1 / 6` capacity
   `frameCapacity K (2^K / (32*(K+1))) (1 / 8) ≤ (1 / 6) ^ (2 ^ K)`.
4. `gaussian_pauli_terminal_slope_resultant_sublevel`: a homogeneous degree-`D! * (D * (D - 1))`
   Gaussian-integer symmetric-orbit polynomial `pauliTerminalSlopePolynomial k c` with leading
   coefficient modulus `≥ 1` controlling all `D!` permutations of terminal-`Z` spectral slopes
   under standard Gaussian Pauli disorder.
5. `explicit_natFindFree_exterior_threshold_and_wait`: an explicit closed-form arithmetic sequence
   `explicitExteriorThreshold : ℕ → ℝ` (with zero `Nat.find`) replacing `uniform_exterior_threshold`
   and `gaussian_exterior_first_wait` for every measurable exterior-selected origin, simultaneously
   on `Ω_rk3(k + 1, (k + 3)⁻²)`.
-/

open Filter Set MeasureTheory ProbabilityTheory Topology Matrix Real intervalIntegral
open scoped ENNReal BigOperators ComplexConjugate

namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation

open AccuracyScales.TenthPlateau
open Dephasing.GappedSpin.CentralCut.FreeAxis
open LocalPatches LocalPatches.PhysicalSpeed
open PrescribedTimes PrescribedTimes.ShortWindows FieldWindows PrefixCouplings
open ReturnExcursions ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open AngularWindings.PhysicalTubes PrecisionReturns
  PhaseBoundary.FiniteCertificates.BudgetComparisons CrossingWitnesses
open SharpOccupation
open private phaseWeight packet_on_eigenline from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.PhysicalPacket
open private move_phase transfer_capture from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.CircuitCapture
open private volume_packetCapture_eq_projectiveTarget from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.SingleTargetWitness
open private initial_sublevel from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ElapsedWindow.InitialAscent
open private unit_overhead from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ReturnWindows
open private physical_wait from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FirstWait
open private homogeneous_of_doubling from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.ModeDegree
open private card_prefixIndex from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCrossingWaitBoundary
open private norm_gaussianPDF_nonstationary_phase_le_aux gaussianPDFReal_intervalIntegral_eq_real from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.EffectiveRk3ThresholdDichotomy
open private localPauli_mem_gaussianInt from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.Discriminant
open private crossingTimes from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin

section ElementwiseEigenbranch

open scoped Matrix.Norms.Elementwise

/-- First and second derivatives of sorted eigenvalues along an affine Hermitian pencil `A + y • Z`
at a simple-spectrum point `y₀`, expressed directly via the unitary eigenbasis at `y₀`. -/
private theorem affine_sortedFieldLevels_first_and_second_deriv
    {I : Type*} [Fintype I] [DecidableEq I] {A Z : Matrix I I ℂ}
    (hA : A.IsHermitian) (hZ : Z.IsHermitian)
    (hH : ∀ y : ℝ, (A + (y : ℂ) • Z).IsHermitian) {y₀ : ℝ}
    (hinj : Function.Injective (hH y₀).eigenvalues) (j : Fin (Fintype.card I)) :
    let F := fun y => BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y j
    let eqv := Fintype.equivFin I
    let p := (Tuple.sort ((hH y₀).eigenvalues ∘ eqv.symm)).trans eqv.symm
    let U := (hH y₀).eigenvectorUnitary
    let V : Matrix I I ℂ := (U : Matrix I I ℂ)ᴴ * Z * (U : Matrix I I ℂ)
    let x := p j
    AnalyticAt ℝ F y₀ ∧
    deriv F y₀ = (V x x).re ∧
    deriv (deriv F) y₀ =
      2 * ∑ m ∈ Finset.univ.erase x,
        ‖V x m‖ ^ 2 / ((hH y₀).eigenvalues x - (hH y₀).eigenvalues m) := by
  classical
  intro F eqv p U V x
  have hF_ana : AnalyticAt ℝ F y₀ :=
    BoundaryField.sortedFieldLevels_analytic hA hZ hH hinj j
  have hU1 : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
    have h := Unitary.coe_star_mul_self U
    rwa [Matrix.star_eq_conjTranspose] at h
  let energy (i : I) : ℂ := ((hH y₀).eigenvalues i : ℂ)
  have hinjC : Function.Injective energy := fun a b h => hinj (Complex.ofReal_injective h)
  let G_fam (g : ℂ) : Matrix I I ℂ := Matrix.diagonal energy + g • V
  have hG_ana : AnalyticAt ℂ G_fam 0 := by
    refine analyticAt_matrix_of_entries fun a b => ?_
    dsimp only [G_fam, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have h1_unit : (1 : Matrix I I ℂ)ᴴ * (1 : Matrix I I ℂ) = 1 := by simp
  have hG0 : (1 : Matrix I I ℂ)ᴴ * G_fam 0 * (1 : Matrix I I ℂ) = Matrix.diagonal energy := by
    simp [G_fam]
  obtain ⟨branch, hb_ana, hb0, hroot⟩ :=
    exists_analyticBranch_of_unitaryDiagonal hG_ana h1_unit energy hinjC hG0 x
  have hfirst_c : deriv branch 0 = V x x :=
    affineEigenbranch_firstDerivative_eq_diagonal energy hinjC V x branch hb_ana hb0 hroot
  have hsecond_c : deriv (deriv branch) 0 =
      2 * ∑ m ∈ Finset.univ.erase x, V x m * V m x / (energy x - energy m) :=
    affineEigenbranch_secondDerivative_eq_general energy hinjC V x branch hb_ana hb0 hroot
  have hconj_base : (U : Matrix I I ℂ)ᴴ * (A + (y₀ : ℂ) • Z) * (U : Matrix I I ℂ) =
      Matrix.diagonal energy := conjTranspose_mul_mul_eigenvectorUnitary (hH y₀)
  have hconj_shift (t : ℝ) :
      (U : Matrix I I ℂ)ᴴ * (A + ((y₀ + t : ℝ) : ℂ) • Z) * (U : Matrix I I ℂ) =
        G_fam (t : ℂ) := by
    have hsplit : A + ((y₀ + t : ℝ) : ℂ) • Z = (A + (y₀ : ℂ) • Z) + (t : ℂ) • Z := by
      rw [Complex.ofReal_add, add_smul, add_assoc]
    rw [hsplit, Matrix.mul_add, Matrix.add_mul, hconj_base]
    simp only [G_fam, V, Matrix.mul_smul, Matrix.smul_mul]
  have hreal_mem : ∀ᶠ t : ℝ in 𝓝 0, ∃ k_idx : Fin (Fintype.card I),
      (branch (t : ℂ)).re = BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) (y₀ + t) k_idx := by
    have hpull : ∀ᶠ t : ℝ in 𝓝 0, matrixCharpolyRelation (G_fam (t : ℂ), branch (t : ℂ)) = 0 :=
      (Complex.continuous_ofReal.tendsto 0).eventually hroot
    filter_upwards [hpull] with t ht
    rw [← hconj_shift t, matrixCharpolyRelation_unitary_conj hU1] at ht
    obtain ⟨i_eig, hi_eig⟩ := exists_eigenvalue_eq_of_charpolyDet_eq_zero (hH (y₀ + t)) ht
    obtain ⟨k_idx, hk_idx⟩ := exists_sortedTuple_eq ((hH (y₀ + t)).eigenvalues ∘ eqv.symm) (eqv i_eig)
    refine ⟨k_idx, ?_⟩
    have hi_eig' : branch (t : ℂ) = ((hH (y₀ + t)).eigenvalues i_eig : ℂ) := hi_eig
    have hk_eq : (hH (y₀ + t)).eigenvalues i_eig =
        BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) (y₀ + t) k_idx := by
      change (hH (y₀ + t)).eigenvalues i_eig =
        sortedTuple ((hH (y₀ + t)).eigenvalues ∘ eqv.symm) k_idx
      rw [← hk_idx, Function.comp_apply, eqv.symm_apply_apply]
    rw [hi_eig', Complex.ofReal_re, hk_eq]
  have hF0_eq : (branch (0 : ℂ)).re = F y₀ := by
    rw [hb0]
    dsimp only [energy, x, p, eqv, F, BoundaryField.sortedFieldLevels, sortedTuple]
    simp
  have hSinj : Function.Injective (BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y₀) :=
    injective_sortedTuple (hinj.comp eqv.symm.injective)
  have hcont_sort (k_idx : Fin (Fintype.card I)) :
      Continuous (fun s : ℝ => BoundaryField.sortedFieldLevels (fun u => (hH u).eigenvalues) s k_idx) := by
    have hcH : Continuous (fun s : ℝ => A + (s : ℂ) • Z) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hcG : Continuous (fun s : ℝ => Matrix.reindex eqv eqv (A + (s : ℂ) • Z)) :=
      continuous_pi fun a => continuous_pi fun b =>
        (continuous_apply (eqv.symm b)).comp ((continuous_apply (eqv.symm a)).comp hcH)
    have hh := continuous_sortedTuple_eigenvalues hcG (fun s => (hH s).reindex eqv)
    exact ((continuous_apply k_idx).comp hh).congr fun s =>
      congrFun (sortedTuple_eigenvalues_reindex eqv (hH s)) k_idx
  let g_re (t : ℝ) : ℝ := (branch (t : ℂ)).re
  have h_ofReal0 : ContinuousAt Complex.ofReal (0 : ℝ) := Complex.continuous_ofReal.continuousAt
  have hb_cont0 : ContinuousAt branch (Complex.ofReal (0 : ℝ)) := by
    simpa only [Complex.ofReal_zero] using hb_ana.continuousAt
  have hg_re_cont : ContinuousAt g_re 0 :=
    Complex.continuous_re.continuousAt.comp (hb_cont0.comp h_ofReal0)
  have hsep : ∀ k_idx : Fin (Fintype.card I), k_idx ≠ j →
      ∀ᶠ t : ℝ in 𝓝 0,
        BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) (y₀ + t) k_idx ≠ g_re t := by
    intro k_idx hk
    let gap := |BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y₀ k_idx - F y₀|
    have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr fun h => hk (hSinj h))
    have h1 : ∀ᶠ t : ℝ in 𝓝 0,
        |BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) (y₀ + t) k_idx -
          BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y₀ k_idx| < gap / 2 := by
      have hc : ContinuousAt (fun t : ℝ =>
          BoundaryField.sortedFieldLevels (fun u => (hH u).eigenvalues) (y₀ + t) k_idx) 0 :=
        ((hcont_sort k_idx).comp (continuous_const_add y₀)).continuousAt
      have hball := hc (Metric.ball_mem_nhds _ (half_pos hgap_pos))
      filter_upwards [hball] with t ht
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, add_zero] at ht
      exact ht
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, |g_re t - F y₀| < gap / 2 := by
      have hg0 : g_re 0 = F y₀ := by
        dsimp only [g_re]; rw [Complex.ofReal_zero]; exact hF0_eq
      have hc := hg_re_cont (Metric.ball_mem_nhds (g_re 0) (half_pos hgap_pos))
      filter_upwards [hc] with t ht
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hg0] at ht
      exact ht
    filter_upwards [h1, h2] with t ht1 ht2 heq
    have htri := abs_sub_le
      (BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y₀ k_idx)
      (g_re t) (F y₀)
    have ht1' : |BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y₀ k_idx - g_re t| <
        gap / 2 := by
      rw [← heq, abs_sub_comm]; exact ht1
    change gap ≤ _ at htri
    linarith only [htri, ht1', ht2]
  have hall_sep : ∀ᶠ t : ℝ in 𝓝 0, ∀ k_idx : Fin (Fintype.card I), k_idx ≠ j →
      BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) (y₀ + t) k_idx ≠ g_re t := by
    rw [Filter.eventually_all]
    intro k_idx
    by_cases hk : k_idx = j
    · subst hk; exact Eventually.of_forall fun _ h => (h rfl).elim
    · exact (hsep k_idx hk).mono fun _ h _ => h
  have hloc_eq : (fun t : ℝ => F (y₀ + t)) =ᶠ[𝓝 0] g_re := by
    filter_upwards [hreal_mem, hall_sep] with t ⟨k_idx, hk_eq⟩ hneq
    by_cases hkj : k_idx = j
    · subst hkj; exact hk_eq.symm
    · exact (hneq k_idx hkj hk_eq.symm).elim
  have hg1 : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt g_re ((deriv branch (t : ℂ)).re) t := by
    filter_upwards [(Complex.continuous_ofReal.tendsto 0).eventually hb_ana.eventually_analyticAt]
      with t hbt
    have hc : HasDerivAt (fun s : ℝ => branch (s : ℂ)) (deriv branch (t : ℂ)) t := by
      simpa using hbt.differentiableAt.hasDerivAt.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc)
  have hg1_0 : deriv g_re 0 = (deriv branch 0).re := by
    simpa using hg1.self_of_nhds.deriv
  have hg2_0 : deriv (deriv g_re) 0 = (deriv (deriv branch) 0).re := by
    have hd_eq : deriv g_re =ᶠ[𝓝 0] fun t : ℝ => (deriv branch (t : ℂ)).re :=
      hg1.mono fun _ h => h.deriv
    have hc2 : HasDerivAt (fun t : ℝ => (deriv branch (t : ℂ)).re)
        ((deriv (deriv branch) 0).re) 0 := by
      have hc : HasDerivAt (fun s : ℝ => deriv branch (s : ℂ)) (deriv (deriv branch) 0) 0 := by
        simpa using hb_ana.deriv.differentiableAt.hasDerivAt.comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
    rw [hd_eq.deriv_eq, hc2.deriv]
  have hshift1 : deriv F y₀ = deriv (fun t : ℝ => F (y₀ + t)) 0 := by
    rw [deriv_comp_const_add, add_zero]
  have hshift2 : deriv (deriv F) y₀ = deriv (deriv (fun t : ℝ => F (y₀ + t))) 0 := by
    have hd_fun : deriv (fun t : ℝ => F (y₀ + t)) = fun t : ℝ => deriv F (y₀ + t) :=
      funext (deriv_comp_const_add F y₀)
    rw [hd_fun, deriv_comp_const_add, add_zero]
  have hV_herm : V.IsHermitian := by
    dsimp only [V]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hZ.eq]
    simp only [mul_assoc]
  refine ⟨hF_ana, ?_, ?_⟩
  · rw [hshift1, hloc_eq.deriv_eq, hg1_0, hfirst_c]
  · rw [hshift2, hloc_eq.deriv.deriv_eq, hg2_0, hsecond_c]
    have hsum_real : (2 * ∑ m ∈ Finset.univ.erase x, V x m * V m x / (energy x - energy m)) =
        ((2 * ∑ m ∈ Finset.univ.erase x,
          ‖V x m‖ ^ 2 / ((hH y₀).eigenvalues x - (hH y₀).eigenvalues m) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmx : V m x = conj (V x m) := (congrFun (congrFun hV_herm m) x).symm
      rw [hmx, Complex.mul_conj']
    rw [hsum_real, Complex.ofReal_re]

end ElementwiseEigenbranch

open scoped Matrix.Norms.L2Operator

noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-! ## Section 1: `SO(3)`-Invariant Virtual Superexchange Rigidity and Short-Delay Grid Persistence -/

/-- Secular (`nvec · σ^(q)`-commuting) three-body virtual superexchange coupling matrix across an
interior spin `q` induced by incident `3 × 3` bond matrices `B_L, B_R` in an orthonormal spin frame
`O` whose row `2` is the local longitudinal axis `nvec`. -/
def secularSuperexchangeMatrix (B_L B_R O : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun p t => (B_L * Oᵀ) p 0 * (O * B_R) 1 t - (B_L * Oᵀ) p 1 * (O * B_R) 0 t

private theorem gram2_trace_sq_ge_four_det {P00 P01 P11 Q00 Q01 Q11 : ℝ}
    (hP0 : 0 ≤ P00) (hdetP : 0 ≤ P00 * P11 - P01 ^ 2)
    (hP0_zero : P00 = 0 → P01 = 0) :
    4 * (P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2) ≤
      (P00 * Q11 + P11 * Q00 - 2 * P01 * Q01) ^ 2 := by
  rcases eq_or_lt_of_le hP0 with h0 | hpos
  · have hP0' : P00 = 0 := h0.symm
    have hP01' : P01 = 0 := hP0_zero hP0'
    rw [hP0', hP01']
    have hzero : 4 * ((0 : ℝ) * P11 - 0 ^ 2) * (Q00 * Q11 - Q01 ^ 2) = 0 := by ring
    rw [hzero]
    exact sq_nonneg _
  · have hP0_sq : 0 < P00 ^ 2 := sq_pos_of_pos hpos
    have hid : P00 ^ 2 * ((P00 * Q11 + P11 * Q00 - 2 * P01 * Q01) ^ 2 -
          4 * (P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2)) =
        (P00 * (P00 * Q11 - P11 * Q00) - 2 * P01 * (P00 * Q01 - P01 * Q00)) ^ 2 +
          4 * (P00 * P11 - P01 ^ 2) * (P00 * Q01 - P01 * Q00) ^ 2 := by
      ring
    have hrhs_nn : 0 ≤ (P00 * (P00 * Q11 - P11 * Q00) - 2 * P01 * (P00 * Q01 - P01 * Q00)) ^ 2 +
        4 * (P00 * P11 - P01 ^ 2) * (P00 * Q01 - P01 * Q00) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hdetP]) (sq_nonneg _))
    have hprod_nn : 0 ≤ P00 ^ 2 * ((P00 * Q11 + P11 * Q00 - 2 * P01 * Q01) ^ 2 -
        4 * (P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2)) := hid ▸ hrhs_nn
    have hdiff_nn : 0 ≤ (P00 * Q11 + P11 * Q00 - 2 * P01 * Q01) ^ 2 -
        4 * (P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2) :=
      nonneg_of_mul_nonneg_right hprod_nn hP0_sq
    linarith only [hdiff_nn]

private theorem four_det_mul_det_le_superexchange_sq
    (B_L B_R O : Matrix (Fin 3) (Fin 3) ℝ) (nvec : Fin 3 → ℝ)
    (hO : Oᵀ * O = 1) (hn : ∀ q : Fin 3, O 2 q = nvec q) :
    4 * B_L.det ^ 2 * B_R.det ^ 2 ≤
      bondLongitudinalNormSq B_L nvec * bondLongitudinalNormSq B_Rᵀ nvec *
        frobSq3 (secularSuperexchangeMatrix B_L B_R O) ^ 2 := by
  have hO_det_sq : O.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hO
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at hd
  let U : Matrix (Fin 3) (Fin 3) ℝ := B_L * Oᵀ
  let V : Matrix (Fin 3) (Fin 3) ℝ := O * B_R
  have hU_det : U.det ^ 2 = B_L.det ^ 2 := by
    dsimp only [U]
    rw [Matrix.det_mul, Matrix.det_transpose, mul_pow, hO_det_sq, mul_one]
  have hV_det : V.det ^ 2 = B_R.det ^ 2 := by
    dsimp only [V]
    rw [Matrix.det_mul, mul_pow, hO_det_sq, one_mul]
  have hU_col2 (p : Fin 3) : U p 2 = ∑ q : Fin 3, B_L p q * nvec q := by
    dsimp only [U]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.transpose_apply, hn q]
  have hV_row2 (t : Fin 3) : V 2 t = ∑ q : Fin 3, B_Rᵀ t q * nvec q := by
    dsimp only [V]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hn q, Matrix.transpose_apply, mul_comm]
  let u2 := U 0 2 ^ 2 + U 1 2 ^ 2 + U 2 2 ^ 2
  let v2 := V 2 0 ^ 2 + V 2 1 ^ 2 + V 2 2 ^ 2
  have hu2_eq : u2 = bondLongitudinalNormSq B_L nvec := by
    simp only [u2, bondLongitudinalNormSq, Fin.sum_univ_three, hU_col2]
  have hv2_eq : v2 = bondLongitudinalNormSq B_Rᵀ nvec := by
    simp only [v2, bondLongitudinalNormSq, Fin.sum_univ_three, hV_row2]
  let P00 := U 0 0 ^ 2 + U 1 0 ^ 2 + U 2 0 ^ 2
  let P01 := U 0 0 * U 0 1 + U 1 0 * U 1 1 + U 2 0 * U 2 1
  let P11 := U 0 1 ^ 2 + U 1 1 ^ 2 + U 2 1 ^ 2
  let Q00 := V 0 0 ^ 2 + V 0 1 ^ 2 + V 0 2 ^ 2
  let Q01 := V 0 0 * V 1 0 + V 0 1 * V 1 1 + V 0 2 * V 1 2
  let Q11 := V 1 0 ^ 2 + V 1 1 ^ 2 + V 1 2 ^ 2
  let c0 := U 1 0 * U 2 1 - U 1 1 * U 2 0
  let c1 := U 2 0 * U 0 1 - U 2 1 * U 0 0
  let c2 := U 0 0 * U 1 1 - U 0 1 * U 1 0
  let d0 := V 0 1 * V 1 2 - V 0 2 * V 1 1
  let d1 := V 0 2 * V 1 0 - V 0 0 * V 1 2
  let d2 := V 0 0 * V 1 1 - V 0 1 * V 1 0
  have hdetP_eq : P00 * P11 - P01 ^ 2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 := by
    dsimp only [P00, P01, P11, c0, c1, c2]; ring
  have hdetQ_eq : Q00 * Q11 - Q01 ^ 2 = d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by
    dsimp only [Q00, Q01, Q11, d0, d1, d2]; ring
  have hU_cs : U.det ^ 2 ≤ u2 * (P00 * P11 - P01 ^ 2) := by
    have hdetU : U.det = U 0 2 * c0 + U 1 2 * c1 + U 2 2 * c2 := by
      rw [Matrix.det_fin_three]; dsimp only [c0, c1, c2]; ring
    have hid : u2 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) - (U 0 2 * c0 + U 1 2 * c1 + U 2 2 * c2) ^ 2 =
        (U 0 2 * c1 - U 1 2 * c0) ^ 2 + (U 1 2 * c2 - U 2 2 * c1) ^ 2 +
          (U 2 2 * c0 - U 0 2 * c2) ^ 2 := by
      dsimp only [u2]; ring
    rw [hdetU, hdetP_eq]
    linarith only [hid, sq_nonneg (U 0 2 * c1 - U 1 2 * c0),
      sq_nonneg (U 1 2 * c2 - U 2 2 * c1), sq_nonneg (U 2 2 * c0 - U 0 2 * c2)]
  have hV_cs : V.det ^ 2 ≤ v2 * (Q00 * Q11 - Q01 ^ 2) := by
    have hdetV : V.det = V 2 0 * d0 + V 2 1 * d1 + V 2 2 * d2 := by
      rw [Matrix.det_fin_three]; dsimp only [d0, d1, d2]; ring
    have hid : v2 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) - (V 2 0 * d0 + V 2 1 * d1 + V 2 2 * d2) ^ 2 =
        (V 2 0 * d1 - V 2 1 * d0) ^ 2 + (V 2 1 * d2 - V 2 2 * d1) ^ 2 +
          (V 2 2 * d0 - V 2 0 * d2) ^ 2 := by
      dsimp only [v2]; ring
    rw [hdetV, hdetQ_eq]
    linarith only [hid, sq_nonneg (V 2 0 * d1 - V 2 1 * d0),
      sq_nonneg (V 2 1 * d2 - V 2 2 * d1), sq_nonneg (V 2 2 * d0 - V 2 0 * d2)]
  have hfrob_se : frobSq3 (secularSuperexchangeMatrix B_L B_R O) =
      P00 * Q11 + P11 * Q00 - 2 * P01 * Q01 := by
    simp only [frobSq3, secularSuperexchangeMatrix, Matrix.of_apply, Fin.sum_univ_three]
    dsimp only [U, V, P00, P01, P11, Q00, Q01, Q11]
    ring
  have hP0_nn : 0 ≤ P00 := by dsimp only [P00]; positivity
  have hdetP_nn : 0 ≤ P00 * P11 - P01 ^ 2 := by rw [hdetP_eq]; positivity
  have hP0_zero : P00 = 0 → P01 = 0 := by
    intro h0
    have h00 : U 0 0 = 0 := by
      have : U 0 0 ^ 2 ≤ 0 := by
        dsimp only [P00] at h0; linarith only [h0, sq_nonneg (U 1 0), sq_nonneg (U 2 0)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have h10 : U 1 0 = 0 := by
      have : U 1 0 ^ 2 ≤ 0 := by
        dsimp only [P00] at h0; linarith only [h0, sq_nonneg (U 0 0), sq_nonneg (U 2 0)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have h20 : U 2 0 = 0 := by
      have : U 2 0 ^ 2 ≤ 0 := by
        dsimp only [P00] at h0; linarith only [h0, sq_nonneg (U 0 0), sq_nonneg (U 1 0)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    dsimp only [P01]; rw [h00, h10, h20]; ring
  have hgram := gram2_trace_sq_ge_four_det (Q00 := Q00) (Q01 := Q01) (Q11 := Q11)
    hP0_nn hdetP_nn hP0_zero
  rw [← hfrob_se] at hgram
  have hprod_cs : U.det ^ 2 * V.det ^ 2 ≤
      u2 * v2 * ((P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2)) := by
    have hm := mul_le_mul hU_cs hV_cs (sq_nonneg _)
      (mul_nonneg (by dsimp only [u2]; positivity) hdetP_nn)
    linarith only [hm, show (u2 * (P00 * P11 - P01 ^ 2)) * (v2 * (Q00 * Q11 - Q01 ^ 2)) =
      u2 * v2 * ((P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2)) by ring]
  rw [← hU_det, ← hV_det, ← hu2_eq, ← hv2_eq]
  have hu2v2_nn : 0 ≤ u2 * v2 := mul_nonneg (by dsimp only [u2]; positivity)
    (by dsimp only [v2]; positivity)
  calc 4 * U.det ^ 2 * V.det ^ 2
      = 4 * (U.det ^ 2 * V.det ^ 2) := by ring
    _ ≤ 4 * (u2 * v2 * ((P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2))) :=
        mul_le_mul_of_nonneg_left hprod_cs (by norm_num)
    _ = u2 * v2 * (4 * (P00 * P11 - P01 ^ 2) * (Q00 * Q11 - Q01 ^ 2)) := by ring
    _ ≤ u2 * v2 * frobSq3 (secularSuperexchangeMatrix B_L B_R O) ^ 2 :=
        mul_le_mul_of_nonneg_left hgram hu2v2_nn

private theorem four_two_pow_neg_D_lt_iso_mass {k : ℕ} (hs : 128 ≤ (k + 3).sqrt) :
    4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) <
      (gaussianDensityFloor / 6) ^ (12 * (k + 1) + 15) := by
  let n := k + 1
  let K := k + 3
  let D := 2 ^ K
  have hK_ge : 16384 ≤ K := by
    have hsq := Nat.sqrt_le K
    have h128 : 128 * 128 ≤ K.sqrt * K.sqrt := Nat.mul_le_mul hs hs
    dsimp only [K] at hsq h128 ⊢; omega
  have hfloor : (1 / 2 : ℝ) ^ (6 : ℕ) < gaussianDensityFloor / 6 := by
    have hexp_gt : (3 : ℝ)⁻¹ < Real.exp (-(1 : ℝ) / 2) := by
      have hinv : Real.exp (-(1 : ℝ) / 2) = (Real.exp (1 / 2))⁻¹ := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      rw [hinv]
      have hexp_lt : Real.exp (1 / 2 : ℝ) < 3 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hexp1 : Real.exp 1 < 9 := Real.exp_one_lt_d9.trans (by norm_num)
        by_contra! hge
        have h9 : (9 : ℝ) ≤ Real.exp 1 := by
          calc (9 : ℝ) = 3 ^ 2 := by norm_num
            _ ≤ Real.exp (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
            _ = Real.exp 1 := hsq
        linarith only [h9, hexp1]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_lt
    have h2pi_lt : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hgdf_eq : gaussianDensityFloor = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2) := rfl
    rw [hgdf_eq]
    have hinv_gt : (3 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ :=
      (inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))).mpr h2pi_lt
    have hprod_gt : (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2) :=
      mul_lt_mul'' hinv_gt hexp_gt (by norm_num) (by norm_num)
    linarith only [hprod_gt, show (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ = 1 / 9 by norm_num,
      show (1 / 2 : ℝ) ^ (6 : ℕ) = 1 / 64 by norm_num]
  have hexp_le : 6 * (12 * n + 15) + 3 ≤ D := by
    have hpow14 : 2 ^ 14 * (K - 13) ≤ 2 ^ K := by
      have h2 : K - 13 ≤ 2 ^ (K - 14) := by
        have hlt2 := Nat.lt_two_pow_self (n := K - 14)
        omega
      calc 2 ^ 14 * (K - 13) ≤ 2 ^ 14 * 2 ^ (K - 14) := Nat.mul_le_mul_left (2 ^ 14) h2
        _ = 2 ^ K := by rw [← pow_add]; congr 1; omega
    dsimp only [D, n, K] at hpow14 ⊢
    omega
  have hp1 : 4 * (1 / 2 : ℝ) ^ D ≤ 4 * (1 / 2 : ℝ) ^ (6 * (12 * n + 15) + 3) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le)
      (by norm_num)
  have hp2 : 4 * (1 / 2 : ℝ) ^ (6 * (12 * n + 15) + 3) <
      ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * n + 15) := by
    have h6 : 4 * (1 / 2 : ℝ) ^ (6 * (12 * n + 15) + 3) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * n + 15) := by
      rw [pow_add, pow_mul]; ring
    have hpos : 0 < ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * n + 15) := by positivity
    rw [h6]; linarith only [hpos]
  have hp3 : ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * n + 15) <
      (gaussianDensityFloor / 6) ^ (12 * n + 15) :=
    pow_lt_pow_left₀ hfloor (by norm_num) (by dsimp only [n]; omega)
  exact (hp1.trans_lt hp2).trans hp3

/-- `SO(3)`-invariant virtual superexchange rigidity and post-crossing short-delay grid persistence:
1. For any incident `3 × 3` bond matrices `B_L, B_R`, unit Zeeman spin axis `nvec ∈ S²`, and
   orthogonal spin frame `O` (`Oᵀ * O = 1`) whose row `2` equals `nvec`, the secular three-body
   virtual superexchange coupling `secularSuperexchangeMatrix B_L B_R O` satisfies
   `4 * B_L.det ^ 2 * B_R.det ^ 2 ≤ bondLongitudinalNormSq B_L nvec * bondLongitudinalNormSq B_Rᵀ nvec * frobSq3 (secularSuperexchangeMatrix B_L B_R O) ^ 2`.
   Consequently, on `bondRankThreeFieldEvent n η` (`η ≥ 0`), every pair of bonds `e₁, e₂` obeys
   `4 * η ^ 12 ≤ frobSq3 B₁ * frobSq3 B₂ * frobSq3 (secularSuperexchangeMatrix B₁ B₂ O) ^ 2`, and
   bounding `frobSq3 B₁, frobSq3 B₂ ≤ M ^ 2` (`M > 0`) together with second-order transition budget
   `√(frobSq3 M_se) ≤ G * δ_cut` (`G ≥ 0`, `δ_cut > 0`) forces `√2 * η ^ 3 / (M * δ_cut) ≤ G`.
2. Even after central-cut sectors are excised by `bondRankThreeFieldEvent (k + 1) η` (`0 ≤ η ≤ 1 / 2`),
   eventually in `k`, for every post-crossing delay `d ∈ [0, localCrossingWidth (k + 3)]` (including
   `d = 0` and `d = 1`), the joint event `prefixPoint k ω ∈ Ω_rk3(k + 1, η) ∧ ω ∈ relaxedGridHit k (prefixCrossing k) (fun _ => d)`
   has probability at least `(gaussianDensityFloor / 6) ^ (12k + 27) > 4 * (1 / 2) ^ (2 ^ (k + 3))`. -/
theorem rk3_virtual_superexchange_floor_and_zero_delay_grid_dichotomy :
    (∀ (B_L B_R O : Matrix (Fin 3) (Fin 3) ℝ) (nvec : Fin 3 → ℝ),
      Oᵀ * O = 1 → (∀ q : Fin 3, O 2 q = nvec q) →
        4 * B_L.det ^ 2 * B_R.det ^ 2 ≤
          bondLongitudinalNormSq B_L nvec * bondLongitudinalNormSq B_Rᵀ nvec *
            frobSq3 (secularSuperexchangeMatrix B_L B_R O) ^ 2) ∧
    (∀ (n : ℕ) {η : ℝ}, 0 ≤ η → ∀ x ∈ bondRankThreeFieldEvent n η,
      ∀ (e₁ e₂ : Fin (n + 1)) (O : Matrix (Fin 3) (Fin 3) ℝ) (nvec : Fin 3 → ℝ),
        Oᵀ * O = 1 → (∀ q : Fin 3, O 2 q = nvec q) →
        let B₁ := bondMatrixOfPrefix n x e₁
        let B₂ := bondMatrixOfPrefix n x e₂
        let M_se := secularSuperexchangeMatrix B₁ B₂ O
        4 * η ^ 12 ≤ frobSq3 B₁ * frobSq3 B₂ * frobSq3 M_se ^ 2 ∧
        ∀ {M G δ_cut : ℝ}, 0 < M → 0 ≤ G → 0 < δ_cut →
          frobSq3 B₁ ≤ M ^ 2 → frobSq3 B₂ ≤ M ^ 2 →
          Real.sqrt (frobSq3 M_se) ≤ G * δ_cut →
          Real.sqrt 2 * η ^ 3 / (M * δ_cut) ≤ G) ∧
    (∀ᶠ k : ℕ in atTop, ∀ {η d : ℝ}, 0 ≤ η → η ≤ 1 / 2 →
      0 ≤ d → d ≤ localCrossingWidth (k + 3) →
      4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) <
        (gaussianDensityFloor / 6) ^ (12 * k + 27) ∧
      (gaussianDensityFloor / 6) ^ (12 * k + 27) ≤
        pathPauliDisorderLaw.real
          {ω | prefixPoint k ω ∈ bondRankThreeFieldEvent (k + 1) η ∧
            ω ∈ relaxedGridHit k (prefixCrossing k) (fun _ => d)}) := by
  refine ⟨fun B_L B_R O nvec hO hn =>
    four_det_mul_det_le_superexchange_sq B_L B_R O nvec hO hn, ?_, ?_⟩
  · intro n η hη x hx e₁ e₂ O nvec hO hn B₁ B₂ M_se
    have hO_row : nvec 0 ^ 2 + nvec 1 ^ 2 + nvec 2 ^ 2 = 1 := by
      have hOO : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
      have h22 := congrFun (congrFun hOO 2) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, hn, ← sq] at h22
      exact h22
    have hbase := four_det_mul_det_le_superexchange_sq B₁ B₂ O nvec hO hn
    have hlong1 : bondLongitudinalNormSq B₁ nvec ≤ frobSq3 B₁ := by
      have h := (rk3_hadamard_transverse_rigidity_and_sector_excision.1 B₁ nvec hO_row).1
      linarith only [h]
    have hlong2 : bondLongitudinalNormSq B₂ᵀ nvec ≤ frobSq3 B₂ := by
      have h := (rk3_hadamard_transverse_rigidity_and_sector_excision.1 B₂ᵀ nvec hO_row).1
      have htr : frobSq3 B₂ᵀ = frobSq3 B₂ := by
        simp only [frobSq3, Matrix.transpose_apply]; exact Finset.sum_comm
      linarith only [h, htr]
    have hdet1 : η ^ 6 ≤ B₁.det ^ 2 := by
      have h1 := hx.1 e₁
      have hsq := pow_le_pow_left₀ (pow_nonneg hη 3) h1 2
      rwa [sq_abs, ← pow_mul] at hsq
    have hdet2 : η ^ 6 ≤ B₂.det ^ 2 := by
      have h2 := hx.1 e₂
      have hsq := pow_le_pow_left₀ (pow_nonneg hη 3) h2 2
      rwa [sq_abs, ← pow_mul] at hsq
    have hη12 : 4 * η ^ 12 ≤ 4 * B₁.det ^ 2 * B₂.det ^ 2 := by
      have hm := mul_le_mul hdet1 hdet2 (pow_nonneg hη 6) (sq_nonneg _)
      calc 4 * η ^ 12 = 4 * (η ^ 6 * η ^ 6) := by ring
        _ ≤ 4 * (B₁.det ^ 2 * B₂.det ^ 2) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = 4 * B₁.det ^ 2 * B₂.det ^ 2 := by ring
    have hprod_long : bondLongitudinalNormSq B₁ nvec * bondLongitudinalNormSq B₂ᵀ nvec ≤
        frobSq3 B₁ * frobSq3 B₂ :=
      mul_le_mul hlong1 hlong2
        (by unfold bondLongitudinalNormSq; positivity)
        (by unfold frobSq3; positivity)
    have hmain : 4 * η ^ 12 ≤ frobSq3 B₁ * frobSq3 B₂ * frobSq3 M_se ^ 2 :=
      hη12.trans (hbase.trans (mul_le_mul_of_nonneg_right hprod_long (sq_nonneg _)))
    refine ⟨hmain, fun {M G δ_cut} hM hG hδ hB1 hB2 hse => ?_⟩
    have hfrob_nn : 0 ≤ frobSq3 M_se := by unfold frobSq3; positivity
    have hse_sq : frobSq3 M_se ≤ (G * δ_cut) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hse 2
      rwa [Real.sq_sqrt hfrob_nn] at hsq
    have hse_pow4 : frobSq3 M_se ^ 2 ≤ (G * δ_cut) ^ 4 := by
      have hsq := pow_le_pow_left₀ hfrob_nn hse_sq 2
      calc frobSq3 M_se ^ 2 ≤ ((G * δ_cut) ^ 2) ^ 2 := hsq
        _ = (G * δ_cut) ^ 4 := by ring
    have hB12 : frobSq3 B₁ * frobSq3 B₂ ≤ M ^ 4 := by
      have hm := mul_le_mul hB1 hB2 (by unfold frobSq3; positivity) (sq_nonneg M)
      calc frobSq3 B₁ * frobSq3 B₂ ≤ M ^ 2 * M ^ 2 := hm
        _ = M ^ 4 := by ring
    have hineq4 : (Real.sqrt 2 * η ^ 3) ^ 4 ≤ (M * G * δ_cut) ^ 4 := by
      have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 * η ^ 3) ^ 4
          = Real.sqrt 2 ^ 4 * η ^ 12 := by ring
        _ = 4 * η ^ 12 := by rw [hsq2]
        _ ≤ frobSq3 B₁ * frobSq3 B₂ * frobSq3 M_se ^ 2 := hmain
        _ ≤ M ^ 4 * (G * δ_cut) ^ 4 :=
            mul_le_mul hB12 hse_pow4 (sq_nonneg _) (pow_nonneg hM.le 4)
        _ = (M * G * δ_cut) ^ 4 := by ring
    have hle_prod : Real.sqrt 2 * η ^ 3 ≤ M * G * δ_cut := by
      by_contra! hgt
      have hlt4 : (M * G * δ_cut) ^ 4 < (Real.sqrt 2 * η ^ 3) ^ 4 :=
        pow_lt_pow_left₀ hgt (by positivity) (by decide)
      exact hlt4.not_ge hineq4
    rw [div_le_iff₀ (mul_pos hM hδ)]
    linarith only [hle_prod, show M * G * δ_cut = G * (M * δ_cut) by ring]
  · filter_upwards [eventually_ge_atTop 16381] with k hk_ge
    intro η d hη0 hη d0 hd
    have hs : 128 ≤ (k + 3).sqrt := Nat.le_sqrt.mpr (by omega)
    have h12 : 12 * (k + 1) + 15 = 12 * k + 27 := by ring
    have hgt := h12 ▸ four_two_pow_neg_D_lt_iso_mass hs
    refine ⟨hgt, ?_⟩
    let n := k + 1
    let K := k + 3
    let D := 2 ^ K
    let P := nearHilbertContinuousCircuitBudget K
    let μ := Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1
    letI : IsProbabilityMeasure pathPauliDisorderLaw := by
      unfold pathPauliDisorderLaw; infer_instance
    obtain ⟨Q, hQm, hQrk3, hQbox, hQmass⟩ :=
      rk3_hhkl_capture_and_unsigned_vdc_dichotomy.{0, 0}.1 n hη0 hη
    have hmp := gaussian_pauli_prefix_coordinates_law n
    have hpre_eq : pathPauliDisorderLaw.real (prefixPoint k ⁻¹' Q) = μ.real Q :=
      hmp.measureReal_preimage hQm.nullMeasurableSet
    rw [← h12]
    refine hQmass.trans (hpre_eq.symm.trans_le ?_)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hωQ
    have hω_rk3 : prefixPoint k ω ∈ bondRankThreeFieldEvent n η := hQrk3 hωQ
    refine ⟨hω_rk3, ?_⟩
    let u := pathPauliDisorderShell ω n
    let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u, isSelfAdjoint_pathHamiltonian u⟩
    have hσ0 : 0 ≤ prefixCrossing k ω := Real.sInf_nonneg fun _ hu => hu.1
    have hinit : pathGateDistance n P (prefixPoint k ω) (prefixCrossing k ω) ≤ 9 / 80 :=
      initial_sublevel n P (prefixPoint k ω) ⟨hσ0, le_rfl⟩
    have hfitσ : HasProjectiveCircuitApproximation K (9 / 80) P
        (unitaryEvolution H.val (prefixCrossing k ω)) := by
      rw [pathGateDistance, numberedGenerator_shell] at hinit
      exact (hasProjectiveCircuitApproximation_iff_infDist _ P (9 / 80 : ℝ)).mpr hinit
    have hR_pos : 0 < 2 * (K : ℝ) := by dsimp only [K]; positivity
    have hbox_2K : ∀ i, |prefixPoint k ω i| ≤ 2 * (K : ℝ) := fun i =>
      (hQbox (prefixPoint k ω) hωQ i).trans (by dsimp only [K]; push_cast; linarith)
    have hd_prod : 2 * (K : ℝ) * |d| ≤ travelProduct K := by
      rw [abs_of_nonneg d0]
      dsimp only [travelProduct]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    have hdist_d : pathGateDistance n (P / 2) (prefixPoint k ω) d ≤ 1 / 100 :=
      capped_increment (prefixPoint k ω) d hs hR_pos hbox_2K hd_prod
    have hfitd_num : HasProjectiveCircuitApproximation K (1 / 100) (P / 2)
        (unitaryEvolution H.val d) := by
      rw [pathGateDistance, numberedGenerator_shell] at hdist_d
      exact (hasProjectiveCircuitApproximation_iff_infDist _ (P / 2) (1 / 100 : ℝ)).mpr hdist_d
    obtain ⟨z, hz, W, hW, hdist⟩ := affordable_add_time H hfitσ hfitd_num
    have hPB : P + P / 2 ≤ D / (32 * (K + 1)) := by
      have h2P : 2 * P ≤ D / (32 * (K + 1)) := by
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < 32 * (K + 1))).mpr
        calc 2 * P * (32 * (K + 1)) = P * (64 * (K + 1)) := by ring
          _ ≤ D := Nat.div_mul_le_self D (64 * (K + 1))
      have hdiv2 : P / 2 ≤ P := Nat.div_le_self P 2
      omega
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, z, hz, W, hW.trans hPB, ?_⟩
    simpa only [Nat.cast_zero, add_zero] using hdist.trans (by norm_num)

/-! ## Section 2: `Ω_rk3` Short-Wait Suppression and Zero-Delay Resolved-Contrast Dichotomy -/

private theorem onsiteNormSq_tail_le (n : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    (Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1).real
      {x | ∃ v : Fin (n + 2), G ^ 2 ≤ onsiteNormSq (onsiteVecOfPrefix n x v)} ≤
      6 * ((n + 2 : ℕ) : ℝ) * Real.exp (-G ^ 2 / 6) := by
  let μ := Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1
  haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let r := G / Real.sqrt 3
  have hr : 0 ≤ r := div_nonneg hG (Real.sqrt_nonneg 3)
  let idx (vq : Fin (n + 2) × Fin 3) : PrefixIndex n :=
    (pathCoeffEquiv n).symm (.inl (vq.1, vq.2))
  let E (vq : Fin (n + 2) × Fin 3) : Set (PrefixIndex n → ℝ) := {x | r ≤ |x (idx vq)|}
  have hsub : {x | ∃ v : Fin (n + 2), G ^ 2 ≤ onsiteNormSq (onsiteVecOfPrefix n x v)} ⊆
      ⋃ vq : Fin (n + 2) × Fin 3, E vq := by
    rintro x ⟨v, hv⟩
    by_contra hnot
    have hlt (q : Fin 3) : (onsiteVecOfPrefix n x v q) ^ 2 < r ^ 2 := by
      have hmem : ¬ r ≤ |x (idx (v, q))| := fun h => hnot (mem_iUnion.mpr ⟨(v, q), h⟩)
      push Not at hmem
      have heq : onsiteVecOfPrefix n x v q = x (idx (v, q)) := rfl
      rw [heq]
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hr])
    have hsum_lt : onsiteNormSq (onsiteVecOfPrefix n x v) < 3 * r ^ 2 := by
      simp only [onsiteNormSq, Fin.sum_univ_three]
      linarith only [hlt 0, hlt 1, hlt 2]
    have h3r : 3 * r ^ 2 = G ^ 2 := by
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    rw [h3r] at hsum_lt
    exact hsum_lt.not_ge hv
  have hcoord (vq : Fin (n + 2) × Fin 3) : μ.real (E vq) ≤ 2 * Real.exp (-r ^ 2 / 2) := by
    have hmp := measurePreserving_eval (fun _ : PrefixIndex n => gaussianReal 0 1) (idx vq)
    exact measureReal_abs_ge_le_of_standardGaussian hmp.measurable.aemeasurable hmp.map_eq hr
  have hr_sq : -r ^ 2 / 2 = -G ^ 2 / 6 := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  calc μ.real {x | ∃ v : Fin (n + 2), G ^ 2 ≤ onsiteNormSq (onsiteVecOfPrefix n x v)}
      ≤ μ.real (⋃ vq : Fin (n + 2) × Fin 3, E vq) := measureReal_mono hsub
    _ ≤ ∑ vq : Fin (n + 2) × Fin 3, μ.real (E vq) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _vq : Fin (n + 2) × Fin 3, (2 * Real.exp (-G ^ 2 / 6)) :=
        Finset.sum_le_sum fun vq _ => (hcoord vq).trans_eq (by rw [hr_sq])
    _ = 6 * ((n + 2 : ℕ) : ℝ) * Real.exp (-G ^ 2 / 6) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

private theorem iterated_crossing_zero_eq_prefixCrossing (ω : PathPauliDisorder) (k : ℕ) :
    let K := k + 3
    let P := nearHilbertContinuousCircuitBudget K
    let H := generator (pathPauliDisorderShell ω (k + 1))
    Iterated.crossing H P 0 = prefixCrossing k ω := by
  intro K P H
  have hd (t : ℝ) : orbitCircuitDistance H P t = pathGateDistance (k + 1) P (prefixPoint k ω) t := by
    dsimp only [orbitCircuitDistance, pathGateDistance, prefixPoint, H, generator]
    rw [numberedGenerator_shell]
  have hset : {t : ℝ | 0 ≤ t ∧ 9 / 80 ≤ orbitCircuitDistance H P t} =
      crossingTimes (k + 1) P (9 / 80) (prefixPoint k ω) := by
    ext t
    simp only [crossingTimes, mem_setOf_eq, hd t]
  unfold Iterated.crossing prefixCrossing crossingOrigin
  exact congrArg sInf hset

/-- Short-wait Gaussian suppression and zero-delay resolved-contrast dichotomy on `Ω_rk3`:
1. Eventually in `k`, for every `t > 0` and `η ∈ ℝ`, the probability inside `Ω_rk3(k + 1, η)` of
   either `prefixCrossing k ω ≤ t` or `∃ s ≤ P / 2, crossingWait (k + 1) P s (prefixPoint k ω) ≤ t`
   is at most `2 * (12k + 27) * exp (-(travelProduct (k + 3) / t) ^ 2 / 2)`; moreover, for every
   `n : ℕ` and `G ≥ 0`, `{∃ v, G ^ 2 ≤ onsiteNormSq (h_v(x))}` has Gaussian probability at most
   `6 * (n + 2) * exp (-G ^ 2 / 6)`.
2. Almost surely under `pathPauliDisorderLaw`, eventually in `k` (`K = k + 3`, `D = 2 ^ K`,
   `P = nearHilbertContinuousCircuitBudget K`, `σ_k = prefixCrossing k ω`):
   - `prefixPoint k ω ∈ Ω_rk3(k + 1, (k + 3)⁻²)` and `localCrossingWidth K < σ_k`;
   - `∀ s ≤ P / 2, localCrossingWidth K < crossingWait (k + 1) P s (prefixPoint k ω)`; and
   - `∀ s ≤ P`, at `v_s = firstVisit H σ_k s (1 / 10)` (with zero exterior delay from `σ_k`),
     either `(11 / 10) ^ D < v_s - σ_k` or there exist a fitting `s`-gate circuit `C` at `v_s` and
     a contractive linear functional `L` vanishing on `U_H(σ_k)` with `(D / 4)`-Hamming-separated
     `resolvedContrast ≥ (D.choose (D / 2)) ^ 2 * (9 / 10) ^ D`. -/
theorem rk3_short_wait_gaussian_suppression_and_resolved_contrast_dichotomy :
    (∀ᶠ k : ℕ in atTop, ∀ (η : ℝ) {t : ℝ}, 0 < t →
      let K := k + 3
      let P := nearHilbertContinuousCircuitBudget K
      pathPauliDisorderLaw.real
        {ω | prefixPoint k ω ∈ bondRankThreeFieldEvent (k + 1) η ∧
          (prefixCrossing k ω ≤ t ∨
            ∃ s ≤ P / 2, crossingWait (k + 1) P s (prefixPoint k ω) ≤ t)} ≤
        2 * ((12 * k + 27 : ℕ) : ℝ) * Real.exp (-(travelProduct K / t) ^ 2 / 2)) ∧
    (∀ (n : ℕ) {G : ℝ}, 0 ≤ G →
      (Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1).real
        {x | ∃ v : Fin (n + 2), G ^ 2 ≤ onsiteNormSq (onsiteVecOfPrefix n x v)} ≤
        6 * ((n + 2 : ℕ) : ℝ) * Real.exp (-G ^ 2 / 6)) ∧
    (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let D : ℕ := 2 ^ K
      let P := nearHilbertContinuousCircuitBudget K
      let H := generator (pathPauliDisorderShell ω (k + 1))
      let σ := prefixCrossing k ω
      prefixPoint k ω ∈ bondRankThreeFieldEvent (k + 1) (((K : ℕ) : ℝ)⁻¹ ^ 2) ∧
      localCrossingWidth K < σ ∧
      (∀ s ≤ P / 2, localCrossingWidth K < crossingWait (k + 1) P s (prefixPoint k ω)) ∧
      ∀ s ≤ P,
        let v := firstVisit H σ s (1 / 10)
        (11 / 10 : ℝ) ^ D < v - σ ∨
          ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧
            v ∈ laboratoryDates H C.eval (1 / 10) ∧
            ∃ L : Reg K →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ L (unitaryEvolution H.val σ) = 0 ∧
              ((D.choose (D / 2) : ℕ) : ℝ) ^ 2 * (9 / 10 : ℝ) ^ D ≤
                resolvedContrast (Finset.univ.powersetCard (D / 2))
                  (coefficient H C.eval L σ)
                  (frequency H.2.isHermitian.eigenvalues)
                  ((11 / 10 : ℝ) ^ D + witnessTime H) ((9 / 10 : ℝ) ^ D) (D / 4)) := by
  refine ⟨?_, fun n G hG => onsiteNormSq_tail_le n hG, ?_⟩
  · filter_upwards [gaussian_early_first_passage_tail] with k hk η t ht
    letI : IsProbabilityMeasure pathPauliDisorderLaw := by
      unfold pathPauliDisorderLaw; infer_instance
    have hcard : Fintype.card (ChainLabel (k + 3)) = 12 * k + 27 := by
      have hc := card_prefixIndex (k + 1)
      rw [Fintype.card_fin] at hc
      omega
    have hsub : {ω | prefixPoint k ω ∈ bondRankThreeFieldEvent (k + 1) η ∧
        (prefixCrossing k ω ≤ t ∨
           ∃ s ≤ nearHilbertContinuousCircuitBudget (k + 3) / 2,
            crossingWait (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) s
              (prefixPoint k ω) ≤ t)} ⊆
        {ω | crossingOrigin (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) (9 / 80)
          (prefixPoint k ω) ≤ t ∨
          ∃ s ≤ nearHilbertContinuousCircuitBudget (k + 3) / 2,
            crossingWait (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) s
              (prefixPoint k ω) ≤ t} := fun _ h => h.2
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((hk t ht).trans_eq (by rw [hcard]))
  · filter_upwards [rk3_summable_crossing_onset_and_choi_regime_separation.2.2,
      gaussian_resolved_first_wait] with ω hrk3 hres
    filter_upwards [hrk3, hres] with k hk_rk3 hk_res
    intro K D P H σ
    obtain ⟨hmem, hσ_gt, hΔ_gt, _⟩ := hk_rk3
    refine ⟨hmem, hσ_gt, hΔ_gt, fun s hs => ?_⟩
    have hσ_eq : Iterated.crossing H P 0 = σ := iterated_crossing_zero_eq_prefixCrossing ω k
    rcases hk_res s hs with hlate | ⟨C, hC, hfit, L, hL, hzero, hrc⟩
    · left
      rwa [← hσ_eq]
    · right
      refine ⟨C, hC, ?_, L, hL, ?_, ?_⟩
      · rwa [← hσ_eq]
      · rwa [← hσ_eq]
      · rwa [← hσ_eq]

/-! ## Section 3: Explicit `(D - 1)`-Fold Fejér Convolution Majorant on `UnitAddTorus` -/

/-- Normalized one-dimensional Fejér kernel `‖∑_{n=0}^M fourier n t‖² / (M + 1)` on `UnitAddCircle`. -/
def unitFejerKernel (M : ℕ) (t : UnitAddCircle) : ℝ :=
  ‖∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t‖ ^ 2 / ((M : ℝ) + 1)

/-- Normalized product Fejér kernel on `UnitAddTorus d`. -/
def torusFejerKernel {d : Type*} [Fintype d] (M : ℕ) (x : UnitAddTorus d) : ℝ :=
  ∏ q : d, unitFejerKernel M (x q)

/-- Number of ordered pairs `(a, b) ∈ {0, ..., M}²` with `(a : ℤ) - (b : ℤ) = m`. -/
def fejerPairCount (M : ℕ) (m : ℤ) : ℕ :=
  ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
    fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = m).card

/-- Normalized product Fejér Fourier weight on `d → ℤ`. -/
def fejerTorusWeight {d : Type*} [Fintype d] (M : ℕ) (ν : d → ℤ) : ℝ :=
  ∏ q : d, ((fejerPairCount M (ν q) : ℝ) / ((M : ℝ) + 1))

/-- Nonzero integer frequency box `[-M, M]^d \ {0}`. -/
def fejerNonzeroBox (d : Type*) [Fintype d] [DecidableEq d] (M : ℕ) : Finset (d → ℤ) :=
  (Fintype.piFinset fun _ : d => Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0

/-- Zero-mode amplitude `2 * vol(packetCapture H E r s (1 / 8))` of the Fejér convolution majorant. -/
def fejerCaptureZeroMode {K : ℕ} (H : Reg K) (E : (Fin K → Bool) → ℝ)
    (r : Fin K → Bool) (s : ℕ) : ℝ :=
  2 * (volume (packetCapture H E r s (1 / 8))).toReal

/-- Complex Fourier coefficient of the Fejér convolution majorant at mode `ν`. -/
def fejerCaptureModeCoeff {K : ℕ} (M : ℕ) (H : Reg K) (E : (Fin K → Bool) → ℝ)
    (r : Fin K → Bool) (s : ℕ) (ν : {i : Fin K → Bool // i ≠ r} → ℤ) : ℂ :=
  ((2 * fejerTorusWeight M ν : ℝ) : ℂ) *
    ∫ z in packetCapture H E r s (1 / 8), star (UnitAddTorus.mFourier ν z)

private theorem fourier_arg_add (n : ℤ) (a b : UnitAddCircle) :
    fourier n (a + b) = fourier n a * fourier n b := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourier_arg_neg (n : ℤ) (b : UnitAddCircle) :
    fourier n (-b) = conj (fourier n b) := by
  rw [fourier_apply, smul_neg, ← neg_smul, ← fourier_apply, fourier_neg]

private theorem norm_fourier_int (n : ℤ) (x : UnitAddCircle) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private theorem fejerPairCount_zero (M : ℕ) : fejerPairCount M 0 = M + 1 := by
  unfold fejerPairCount
  have heq : ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = 0) =
      (Finset.range (M + 1)).image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _hb⟩, hsub⟩
      have hab : a = b := by omega
      exact ⟨a, ha, rfl, hab⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨⟨hc, hc⟩, sub_self _⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]

private theorem fejerPairCount_le (M : ℕ) (m : ℤ) : fejerPairCount M m ≤ M + 1 := by
  unfold fejerPairCount
  let S := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
    fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = m
  have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 ha
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    dsimp only at ha
    have hb : b1 = b2 := by omega
    exact Prod.ext ha hb
  have hsub : S.image Prod.fst ⊆ Finset.range (M + 1) := by
    intro a ha
    obtain ⟨⟨a', _b'⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (M + 1)).card := Finset.card_le_card hsub
    _ = M + 1 := Finset.card_range (M + 1)

private theorem fejerTorusWeight_bounds {d : Type*} [Fintype d] (M : ℕ) (ν : d → ℤ) :
    0 ≤ fejerTorusWeight M ν ∧ fejerTorusWeight M ν ≤ 1 := by
  unfold fejerTorusWeight
  refine ⟨Finset.prod_nonneg fun q _ => by positivity, ?_⟩
  refine Finset.prod_le_one (fun q _ => by positivity) fun q _ => ?_
  rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
  exact_mod_cast fejerPairCount_le M (ν q)

private theorem fejerTorusWeight_zero {d : Type*} [Fintype d] (M : ℕ) :
    fejerTorusWeight M (0 : d → ℤ) = 1 := by
  unfold fejerTorusWeight
  refine Finset.prod_eq_one fun q _ => ?_
  simp only [Pi.zero_apply, fejerPairCount_zero]
  push_cast
  exact div_self (by positivity)

private theorem unitFejerKernel_nonneg (M : ℕ) (t : UnitAddCircle) :
    0 ≤ unitFejerKernel M t := by
  unfold unitFejerKernel; positivity

private theorem torusFejerKernel_nonneg {d : Type*} [Fintype d] (M : ℕ) (x : UnitAddTorus d) :
    0 ≤ torusFejerKernel M x :=
  Finset.prod_nonneg fun q _ => unitFejerKernel_nonneg M (x q)

private theorem continuous_unitFejerKernel (M : ℕ) : Continuous (unitFejerKernel M) := by
  unfold unitFejerKernel
  have hsum : Continuous (fun t : UnitAddCircle =>
      ∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t) :=
    continuous_finsetSum (Finset.range (M + 1)) fun n _ => (fourier (n : ℤ)).continuous
  exact ((continuous_pow 2).comp hsum.norm).div_const ((M : ℝ) + 1)

private theorem continuous_torusFejerKernel {d : Type*} [Fintype d] (M : ℕ) :
    Continuous (torusFejerKernel (d := d) M) :=
  continuous_finsetProd _ fun q _ => (continuous_unitFejerKernel M).comp (continuous_apply q)

private theorem unitFejerKernel_eq_modeSum (M : ℕ) (t : UnitAddCircle) :
    (unitFejerKernel M t : ℂ) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (((fejerPairCount M m : ℝ) / ((M : ℝ) + 1) : ℝ) : ℂ) * fourier m t := by
  let S := ∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t
  have hsq : ((‖S‖ : ℂ) ^ 2) = S * star S := by
    rw [Complex.star_def]
    exact (Complex.mul_conj' S).symm
  have hdouble : S * star S =
      ∑ ab ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        fourier ((ab.1 : ℤ) - (ab.2 : ℤ)) t := by
    dsimp only [S]
    rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    rw [Complex.star_def, ← fourier_neg, ← fourier_add, sub_eq_add_neg]
  have hmaps : ∀ ab ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      (ab.1 : ℤ) - (ab.2 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rw [Finset.mem_range] at ha hb
    rw [Finset.mem_Icc]
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun ab : ℕ × ℕ => fourier ((ab.1 : ℤ) - (ab.2 : ℤ)) t)
  have hfib_simp : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = m),
        fourier ((ab.1 : ℤ) - (ab.2 : ℤ)) t) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (fejerPairCount M m : ℂ) * fourier m t := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∀ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) = m),
        fourier ((ab.1 : ℤ) - (ab.2 : ℤ)) t = fourier m t := by
      intro ab hab
      rw [(Finset.mem_filter.mp hab).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rfl
  unfold unitFejerKernel
  push_cast
  change ((‖S‖ : ℂ) ^ 2) / ((M : ℂ) + 1) = _
  rw [hsq, hdouble, ← hfib, hfib_simp, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private theorem torusFejerKernel_eq_modeSum {d : Type*} [Fintype d] [DecidableEq d]
    (M : ℕ) (x : UnitAddTorus d) :
    (torusFejerKernel M x : ℂ) =
      ∑ ν ∈ Fintype.piFinset (fun _ : d => Finset.Icc (-(M : ℤ)) (M : ℤ)),
        (fejerTorusWeight M ν : ℂ) * UnitAddTorus.mFourier ν x := by
  unfold torusFejerKernel
  rw [Complex.ofReal_prod]
  rw [Finset.prod_congr rfl fun q _ => unitFejerKernel_eq_modeSum M (x q)]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold fejerTorusWeight
  push_cast
  rfl

private theorem integral_mFourier_volume {d : Type*} [Fintype d] (ν : d → ℤ) :
    (∫ x : UnitAddTorus d, UnitAddTorus.mFourier ν x ∂volume) = if ν = 0 then 1 else 0 := by
  rw [← finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]
  exact finiteTorusHaarProbabilityMeasure_mFourier_integral ν

private theorem integral_torusFejerKernel_eq_one {d : Type*} [Fintype d] (M : ℕ) :
    (∫ x : UnitAddTorus d, torusFejerKernel M x ∂volume) = 1 := by
  classical
  have hint_c : (∫ x : UnitAddTorus d, (torusFejerKernel M x : ℂ) ∂volume) = 1 := by
    simp_rw [torusFejerKernel_eq_modeSum M]
    rw [integral_finsetSum _ fun ν _ =>
      (((UnitAddTorus.mFourier ν).continuous.const_mul (fejerTorusWeight M ν : ℂ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have h0_mem : (0 : d → ℤ) ∈ Fintype.piFinset (fun _ : d => Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      rw [Fintype.mem_piFinset]; intro q; simp only [Pi.zero_apply, Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : d → ℤ)]
    · rw [MeasureTheory.integral_const_mul, integral_mFourier_volume, if_pos rfl,
        fejerTorusWeight_zero, Complex.ofReal_one, mul_one]
    · intro ν _ hν0
      rw [MeasureTheory.integral_const_mul, integral_mFourier_volume, if_neg hν0, mul_zero]
    · exact fun hnot => (hnot h0_mem).elim
  rw [integral_complex_ofReal] at hint_c
  exact Complex.ofReal_injective hint_c

private theorem integral_torusFejerKernel_erase_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    (M : ℕ) (q₀ : d) :
    (∫ x : UnitAddTorus d, (∏ q ∈ Finset.univ.erase q₀, unitFejerKernel M (x q)) ∂volume) = 1 := by
  let B := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S_er := Fintype.piFinset fun q : d => if q = q₀ then ({0} : Finset ℤ) else B
  have hexp (x : UnitAddTorus d) :
      ((∏ q ∈ Finset.univ.erase q₀, unitFejerKernel M (x q) : ℝ) : ℂ) =
        ∑ ν ∈ S_er, (∏ q ∈ Finset.univ.erase q₀,
          (((fejerPairCount M (ν q) : ℝ) / ((M : ℝ) + 1) : ℝ) : ℂ)) *
          UnitAddTorus.mFourier ν x := by
    have h1 : ((∏ q ∈ Finset.univ.erase q₀, unitFejerKernel M (x q) : ℝ) : ℂ) =
        ∏ q : d, (if q = q₀ then (1 : ℂ) else (unitFejerKernel M (x q) : ℂ)) := by
      rw [Complex.ofReal_prod, ← Finset.mul_prod_erase Finset.univ
        (fun q => if q = q₀ then (1 : ℂ) else (unitFejerKernel M (x q) : ℂ)) (Finset.mem_univ q₀)]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [if_neg (Finset.mem_erase.mp hq).1]
    have hfactor (q : d) : (if q = q₀ then (1 : ℂ) else (unitFejerKernel M (x q) : ℂ)) =
        ∑ m ∈ (if q = q₀ then ({0} : Finset ℤ) else B),
          (if q = q₀ then (1 : ℂ) else (((fejerPairCount M m : ℝ) / ((M : ℝ) + 1) : ℝ) : ℂ)) *
            fourier m (x q) := by
      by_cases hq : q = q₀
      · subst hq; simp
      · simp only [if_neg hq, B]
        exact unitFejerKernel_eq_modeSum M (x q)
    rw [h1, Finset.prod_congr rfl fun q _ => hfactor q, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun q => if q = q₀ then (1 : ℂ) else (((fejerPairCount M (ν q) : ℝ) / ((M : ℝ) + 1) : ℝ) : ℂ))
      (Finset.mem_univ q₀)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [if_neg (Finset.mem_erase.mp hq).1]
  have hint_c : (∫ x : UnitAddTorus d,
      ((∏ q ∈ Finset.univ.erase q₀, unitFejerKernel M (x q) : ℝ) : ℂ) ∂volume) = 1 := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun ν _ =>
      (((UnitAddTorus.mFourier ν).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have h0_mem : (0 : d → ℤ) ∈ S_er := by
      rw [Fintype.mem_piFinset]
      intro q
      by_cases hq : q = q₀
      · simp [hq]
      · simp only [if_neg hq, B, Pi.zero_apply, Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : d → ℤ)]
    · rw [MeasureTheory.integral_const_mul, integral_mFourier_volume, if_pos rfl, mul_one]
      refine Finset.prod_eq_one fun q _ => ?_
      simp only [Pi.zero_apply, fejerPairCount_zero]
      push_cast
      exact div_self (by exact_mod_cast Nat.succ_ne_zero M)
    · intro ν _ hν0
      rw [MeasureTheory.integral_const_mul, integral_mFourier_volume, if_neg hν0, mul_zero]
    · exact fun hnot => (hnot h0_mem).elim
  rw [integral_complex_ofReal] at hint_c
  exact Complex.ofReal_injective hint_c

private theorem unitFejerKernel_le_of_chordal_gt (M : ℕ) {t : UnitAddCircle} {δ : ℝ}
    (hδ : 0 < δ) (ht : δ < ‖fourier 1 t - 1‖) :
    unitFejerKernel M t ≤ 4 / (((M : ℝ) + 1) * δ ^ 2) := by
  let z : ℂ := fourier 1 t
  have hz_norm : ‖z‖ = 1 := norm_fourier_int 1 t
  have hz_ne : z ≠ 1 := fun h => by
    have ht0 : δ < 0 := by simpa [z, h] using ht
    exact (hδ.trans ht0).false
  have hpow_eq (n : ℕ) : fourier (n : ℤ) t = z ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]
  have hsum_eq : (∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t) =
      (z ^ (M + 1) - 1) / (z - 1) := by
    simp_rw [hpow_eq]
    exact geom_sum_eq hz_ne (M + 1)
  have hnum : ‖z ^ (M + 1) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hz_norm, one_pow]; norm_num)
  have hden_pos : 0 < ‖z - 1‖ := hδ.trans ht
  have hsum_le : ‖∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t‖ ≤ 2 / δ := by
    rw [hsum_eq, norm_div]
    calc ‖z ^ (M + 1) - 1‖ / ‖z - 1‖
        ≤ 2 / ‖z - 1‖ := div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ 2 / δ := div_le_div_of_nonneg_left (by norm_num) hδ ht.le
  unfold unitFejerKernel
  have hsq_le : ‖∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t‖ ^ 2 ≤ 4 / δ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    calc ‖∑ n ∈ Finset.range (M + 1), fourier (n : ℤ) t‖ ^ 2
        ≤ (2 / δ) ^ 2 := h1
      _ = 4 / δ ^ 2 := by rw [div_pow]; norm_num
  rw [mul_comm ((M : ℝ) + 1) (δ ^ 2), ← div_div]
  exact div_le_div_of_nonneg_right hsq_le (by positivity)

private theorem half_le_setIntegral_chordalCube {d : Type*} [Fintype d] [DecidableEq d]
    {D : ℕ} (hcard : Fintype.card d < D) :
    let M := 204800 * D
    let C_cube : Set (UnitAddTorus d) :=
      {x | ∀ q : d, ‖fourier 1 (x q) - 1‖ ≤ 1 / 160}
    (1 / 2 : ℝ) ≤ ∫ x in C_cube, torusFejerKernel M x ∂volume := by
  classical
  intro M C_cube
  let δ : ℝ := 1 / 160
  have hδ : 0 < δ := by norm_num
  let E_bad (q : d) : Set (UnitAddTorus d) := {x | δ < ‖fourier 1 (x q) - 1‖}
  have hE_meas (q : d) : MeasurableSet (E_bad q) :=
    (isOpen_lt continuous_const (((fourier 1).continuous.comp (continuous_apply q)).sub
      continuous_const).norm).measurableSet
  have hC_meas : MeasurableSet C_cube := by
    have hC_eq : C_cube = ⋂ q : d, {x : UnitAddTorus d | ‖fourier 1 (x q) - 1‖ ≤ 1 / 160} := by
      ext x; simp [C_cube]
    rw [hC_eq]
    exact (isClosed_iInter fun q : d => isClosed_le
      (((fourier 1).continuous.comp (continuous_apply q)).sub continuous_const).norm
      continuous_const).measurableSet
  have hcompl_eq : C_cubeᶜ = ⋃ q : d, E_bad q := by
    ext x
    simp only [C_cube, E_bad, δ, mem_compl_iff, mem_setOf_eq, mem_iUnion]
    push Not
    rfl
  have hf_int : Integrable (torusFejerKernel (d := d) M) volume :=
    (continuous_torusFejerKernel M).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEq_bound (q : d) :
      (∫ x in E_bad q, torusFejerKernel M x ∂volume) ≤ 4 / (((M : ℝ) + 1) * δ ^ 2) := by
    let rem (x : UnitAddTorus d) : ℝ := ∏ j ∈ Finset.univ.erase q, unitFejerKernel M (x j)
    have hrem_cont : Continuous rem :=
      continuous_finsetProd _ fun j _ => (continuous_unitFejerKernel M).comp (continuous_apply j)
    have hrem_int : Integrable rem volume :=
      hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x : UnitAddTorus d,
        (E_bad q).indicator (torusFejerKernel M) x ≤ (4 / (((M : ℝ) + 1) * δ ^ 2)) * rem x := by
      intro x
      by_cases hx : x ∈ E_bad q
      · rw [indicator_of_mem hx]
        unfold torusFejerKernel
        rw [← Finset.mul_prod_erase Finset.univ (fun j => unitFejerKernel M (x j)) (Finset.mem_univ q)]
        exact mul_le_mul_of_nonneg_right (unitFejerKernel_le_of_chordal_gt M hδ hx)
          (Finset.prod_nonneg fun j _ => unitFejerKernel_nonneg M (x j))
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg fun j _ => unitFejerKernel_nonneg M (x j))
    rw [← MeasureTheory.integral_indicator (hE_meas q)]
    calc (∫ x, (E_bad q).indicator (torusFejerKernel M) x ∂volume)
        ≤ ∫ x, (4 / (((M : ℝ) + 1) * δ ^ 2)) * rem x ∂volume :=
          integral_mono (hf_int.indicator (hE_meas q)) (hrem_int.const_mul _) hpt
      _ = (4 / (((M : ℝ) + 1) * δ ^ 2)) * ∫ x, rem x ∂volume :=
          MeasureTheory.integral_const_mul _ _
      _ = 4 / (((M : ℝ) + 1) * δ ^ 2) := by
          rw [integral_torusFejerKernel_erase_eq_one M q, mul_one]
  have hunion_le : (∫ x in C_cubeᶜ, torusFejerKernel M x ∂volume) ≤ 1 / 2 := by
    have hind_le : ∀ x : UnitAddTorus d,
        (C_cubeᶜ).indicator (torusFejerKernel M) x ≤
          ∑ q : d, (E_bad q).indicator (torusFejerKernel M) x := by
      intro x
      by_cases hx : x ∈ C_cubeᶜ
      · rw [indicator_of_mem hx]
        rw [hcompl_eq, mem_iUnion] at hx
        obtain ⟨q₀, hq₀⟩ := hx
        calc torusFejerKernel M x
            = (E_bad q₀).indicator (torusFejerKernel M) x := (indicator_of_mem hq₀ _).symm
          _ ≤ ∑ q : d, (E_bad q).indicator (torusFejerKernel M) x :=
              Finset.single_le_sum (fun q _ => indicator_nonneg
                (fun y _ => torusFejerKernel_nonneg M y) x) (Finset.mem_univ q₀)
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun q _ =>
          indicator_nonneg (fun y _ => torusFejerKernel_nonneg M y) x
    rw [← MeasureTheory.integral_indicator hC_meas.compl]
    have hsum_int : (∫ x, (C_cubeᶜ).indicator (torusFejerKernel M) x ∂volume) ≤
        ∑ q : d, ∫ x in E_bad q, torusFejerKernel M x ∂volume := by
      refine (integral_mono (hf_int.indicator hC_meas.compl)
        (integrable_finsetSum _ fun q _ => hf_int.indicator (hE_meas q)) hind_le).trans_eq ?_
      rw [integral_finsetSum _ fun q _ => hf_int.indicator (hE_meas q)]
      refine Finset.sum_congr rfl fun q _ => MeasureTheory.integral_indicator (hE_meas q)
    have hcard_le : (Fintype.card d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcard.le
    calc (∫ x, (C_cubeᶜ).indicator (torusFejerKernel M) x ∂volume)
        ≤ ∑ _q : d, (4 / (((M : ℝ) + 1) * δ ^ 2)) :=
          hsum_int.trans (Finset.sum_le_sum fun q _ => hEq_bound q)
      _ = (Fintype.card d : ℝ) * (4 / (((M : ℝ) + 1) * δ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (4 / (((M : ℝ) + 1) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ 1 / 2 := by
          dsimp only [M, δ]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          push_cast
          linarith
  have hsplit := integral_add_compl hC_meas hf_int
  rw [integral_torusFejerKernel_eq_one M] at hsplit
  linarith only [hsplit, hunion_le]

private theorem eventually_frame_capacity_sixth :
    ∀ᶠ K : ℕ in atTop, frameCapacity K (2 ^ K / (32 * (K + 1))) (1 / 8) ≤
      ENNReal.ofReal ((1 / 6 : ℝ) ^ (2 ^ K : ℕ)) ∧
      ((1 / 6 : ℝ) ^ (2 ^ K : ℕ)) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ K : ℕ) := by
  have hlog : Real.log (1 / 16) + 32 * Real.log 2 / 32 < Real.log (1 / 6) := by
    have h18 : Real.log (1 / 16) + 32 * Real.log 2 / 32 = Real.log (1 / 8) := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num,
        show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num,
        Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
      ring
    rw [h18]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let m := 512
  have hm : 0 < m := by decide
  have hprice : (1 / 8 : ℝ) + 1 / 32 + 2 * Real.pi / m ≤ zeroGateArcTolerance (1 / 16) := by
    have hh := three_mul_le_arcTolerance (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
    dsimp only [m, Nat.cast_ofNat]
    linarith only [hh, Real.pi_lt_four]
  filter_upwards [positive_budget_exponent 32 (by decide) (1 / 32) (1 / 16) (1 / 6) (by norm_num)
    (by norm_num) (by norm_num) hlog, eventually_ge_atTop m] with K hexp hK
  let D := 2 ^ K
  let s := 2 ^ K / (32 * (K + 1))
  let E := ((s : ℝ) + 1) * (((K + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / (1 / 32)) ^ 32) ^ s
  have hmy : (m : ℝ) * (1 / 16 : ℝ) ^ D ≤ zeroGateArcDensity D (1 / 16) := by
    have hmD : (m : ℝ) ≤ D := by exact_mod_cast hK.trans (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul hmD (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
      (Nat.sub_le D 1)) (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_, ?_⟩
  · apply iSup_le; intro e; apply iSup_le; intro V
    rw [← ENNReal.ofReal_toReal (measure_ne_top volume _)]
    apply ENNReal.ofReal_le_ofReal
    have h := UnitaryBalls.circuit_volume_bound e V s m hm (by norm_num : (0 : ℝ) < 1 / 32)
      (show (1 / 16 : ℝ) ∈ Ico 0 1 from ⟨by norm_num, by norm_num⟩) hprice
    change _ ≤ (m : ℝ) * E * (1 / 16 : ℝ) ^ D at h
    change E * zeroGateArcDensity D (1 / 16) < (1 / 6 : ℝ) ^ D at hexp
    refine h.trans ((le_of_eq (by ring : (m : ℝ) * E * (1 / 16 : ℝ) ^ D =
      E * ((m : ℝ) * (1 / 16 : ℝ) ^ D))).trans ?_)
    exact (mul_le_mul_of_nonneg_left hmy (by dsimp only [E]; positivity)).trans hexp.le
  · have hD2 : 2 ≤ D := by
      have : 2 ≤ 512 := by decide
      exact this.trans (hK.trans (Nat.lt_two_pow_self (n := K)).le)
    have h23 : (2 / 3 : ℝ) ^ D ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hD2).trans (by norm_num)
    calc (1 / 6 : ℝ) ^ D = (2 / 3 : ℝ) ^ D * (1 / 4 : ℝ) ^ D := by
          rw [← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ D :=
          mul_le_mul_of_nonneg_right h23 (by positivity)

/-- Explicit `(D - 1)`-fold Fejér convolution majorant on `UnitAddTorus`:
1. For every `K, s : ℕ`, simple Hermitian `H : Reg K` with orthonormal eigenbasis `e`, anchor `r`,
   and explicit cutoff `M = 204800 * 2 ^ K`, the finite trigonometric polynomial with zero-mode
   `fejerCaptureZeroMode H E r s` and nonzero mode set `fejerNonzeroBox {i // i ≠ r} M` majorizes
   `packetCapture H E r s (19 / 160)` everywhere on `UnitAddTorus {i // i ≠ r}`, with
   `0 ≤ c_0 ≤ 2 * (frameCapacity K s (1 / 8)).toReal`, `‖d_ν‖ ≤ c_0` for all `ν`, and
   `|(fejerNonzeroBox {i // i ≠ r} M)| ≤ (2 * M + 1) ^ (2 ^ K - 1)`.
2. Strengthening `eventually_frame_capacity` from base `1 / 4` to base `1 / 6`, eventually in `K`,
   `frameCapacity K (2 ^ K / (32 * (K + 1))) (1 / 8) ≤ ENNReal.ofReal ((1 / 6) ^ (2 ^ K))`, whence
   `fejerCaptureZeroMode H E r (2 ^ K / (32 * (K + 1))) ≤ (1 / 4) ^ (2 ^ K)`. -/
theorem explicit_fejer_convolution_majorant_packetCapture :
    (∀ {K s : ℕ} {H : Reg K} {E : (Fin K → Bool) → ℝ}
      {e : (Fin K → Bool) → (Fin K → Bool) → ℂ},
      IsOrthoEigenBasis H e E → Function.Injective E → ∀ (r : Fin K → Bool),
      let D := 2 ^ K
      let M := 204800 * D
      let Λ := fejerNonzeroBox {i : Fin K → Bool // i ≠ r} M
      let c0 := fejerCaptureZeroMode H E r s
      let d_coef := fejerCaptureModeCoeff M H E r s
      0 ≤ c0 ∧
      c0 ≤ 2 * (frameCapacity K s (1 / 8)).toReal ∧
      Λ.card ≤ (2 * M + 1) ^ (D - 1) ∧
      (∀ ν ∈ Λ, ‖d_coef ν‖ ≤ c0) ∧
      (∀ u : UnitAddTorus {i : Fin K → Bool // i ≠ r},
        (packetCapture H E r s (19 / 160)).indicator (fun _ => (1 : ℝ)) u ≤
          c0 + ∑ ν ∈ Λ, (d_coef ν * UnitAddTorus.mFourier ν u).re)) ∧
    (∀ᶠ K : ℕ in atTop,
      frameCapacity K (2 ^ K / (32 * (K + 1))) (1 / 8) ≤
        ENNReal.ofReal ((1 / 6 : ℝ) ^ (2 ^ K : ℕ)) ∧
      ∀ {H : Reg K} {E : (Fin K → Bool) → ℝ}
        {e : (Fin K → Bool) → (Fin K → Bool) → ℂ},
        IsOrthoEigenBasis H e E → Function.Injective E → ∀ r : Fin K → Bool,
          fejerCaptureZeroMode H E r (2 ^ K / (32 * (K + 1))) ≤ (1 / 4 : ℝ) ^ (2 ^ K : ℕ)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro K s H E e he hi r D M Λ c0 d_coef
    let Ir := {i : Fin K → Bool // i ≠ r}
    let S8 := packetCapture H E r s (1 / 8)
    have hS8_meas : MeasurableSet S8 := (closed_packetCapture H E r s (1 / 8)).measurableSet
    have hD_pos : 0 < D := Nat.two_pow_pos K
    have hcard_Ir : Fintype.card Ir = D - 1 := by
      dsimp only [Ir]
      rw [Fintype.card_subtype_compl (fun i : Fin K → Bool => i = r), Fintype.card_subtype_eq]
      simp [D]
    have hc0_nn : 0 ≤ c0 := by dsimp only [c0, fejerCaptureZeroMode]; positivity
    have hvol_le : volume S8 ≤ frameCapacity K s (1 / 8) := by
      obtain ⟨eqv, V, hh⟩ := volume_packetCapture_eq_projectiveTarget he hi r
        (Nat.sub_add_cancel hD_pos) s (1 / 8)
      change volume S8 = volume (projectiveContinuousCircuitCaptureTarget eqv V s (1 / 8)) at hh
      exact hh.le.trans
        ((le_iSup (fun W => volume (projectiveContinuousCircuitCaptureTarget eqv W s (1 / 8))) V).trans
          (le_iSup (fun f : (Fin K → Bool) ≃ Fin (2 ^ K - 1 + 1) =>
            ⨆ W, volume (projectiveContinuousCircuitCaptureTarget f W s (1 / 8))) eqv))
    have hfc_ne_top : frameCapacity K s (1 / 8) ≠ ⊤ := by
      have hle1 : frameCapacity K s (1 / 8) ≤ 1 := by
        apply iSup_le; intro eqv; apply iSup_le; intro V
        rw [← finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]
        exact prob_le_one
      exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
    have hc0_le : c0 ≤ 2 * (frameCapacity K s (1 / 8)).toReal := by
      dsimp only [c0, fejerCaptureZeroMode]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfc_ne_top hvol_le) (by norm_num)
    have hcard_Λ : Λ.card ≤ (2 * M + 1) ^ (D - 1) := by
      dsimp only [Λ, fejerNonzeroBox]
      calc ((Fintype.piFinset fun _ : Ir => Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0).card
          ≤ (Fintype.piFinset fun _ : Ir => Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
            Finset.card_erase_le
        _ = ∏ _q : Ir, (Finset.Icc (-(M : ℤ)) (M : ℤ)).card := Fintype.card_piFinset _
        _ = ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card) ^ (D - 1) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_Ir]
        _ = (2 * M + 1) ^ (D - 1) := by
            congr 1
            rw [Int.card_Icc]
            omega
    have hd_norm : ∀ ν ∈ Λ, ‖d_coef ν‖ ≤ c0 := by
      intro ν _hν
      dsimp only [d_coef, fejerCaptureModeCoeff, c0, fejerCaptureZeroMode]
      obtain ⟨hw0, hw1⟩ := fejerTorusWeight_bounds M ν
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hint_norm : ‖∫ z in S8, star (UnitAddTorus.mFourier ν z)‖ ≤ (volume S8).toReal := by
        have h1 : ∀ z : UnitAddTorus Ir, ‖star (UnitAddTorus.mFourier ν z)‖ ≤ 1 := fun z => by
          rw [norm_star, UnitAddTorus.mFourier]
          simp only [ContinuousMap.coe_mk, norm_prod]
          exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun q _ => (norm_fourier_int _ _).le
        refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top volume S8)
          fun z _ => h1 z).trans_eq ?_
        simp [Measure.real]
      calc (2 * fejerTorusWeight M ν) * ‖∫ z in S8, star (UnitAddTorus.mFourier ν z)‖
          ≤ (2 * 1) * (volume S8).toReal :=
            mul_le_mul (by linarith only [hw1]) hint_norm (norm_nonneg _) (by norm_num)
        _ = 2 * (volume S8).toReal := by ring
    refine ⟨hc0_nn, hc0_le, hcard_Λ, hd_norm, fun u => ?_⟩
    have hmFourier_star_sub (ν : Ir → ℤ) (a b : UnitAddTorus Ir) :
        star (UnitAddTorus.mFourier ν (a - b)) =
          UnitAddTorus.mFourier ν b * star (UnitAddTorus.mFourier ν a) := by
      have hsub : UnitAddTorus.mFourier ν (a - b) =
          UnitAddTorus.mFourier ν a * star (UnitAddTorus.mFourier ν b) := by
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
        rw [star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [Complex.star_def, ← fourier_arg_neg, ← fourier_arg_add, Pi.sub_apply, sub_eq_add_neg]
      rw [hsub, star_mul', star_star]
      exact mul_comm _ _
    let Box := Fintype.piFinset (fun _ : Ir => Finset.Icc (-(M : ℤ)) (M : ℤ))
    have hkernel_diff (z : UnitAddTorus Ir) :
        (torusFejerKernel M (z - u) : ℂ) =
          ∑ ν ∈ Box, (fejerTorusWeight M ν : ℂ) *
            (UnitAddTorus.mFourier ν u * star (UnitAddTorus.mFourier ν z)) := by
      have hreal_star : (torusFejerKernel M (z - u) : ℂ) =
          star (torusFejerKernel M (z - u) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hreal_star, torusFejerKernel_eq_modeSum M (z - u), star_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [star_mul', hmFourier_star_sub]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal]
    have hconv_eq : 2 * (∫ z in S8, torusFejerKernel M (z - u) ∂volume) =
        c0 + ∑ ν ∈ Λ, (d_coef ν * UnitAddTorus.mFourier ν u).re := by
      have hint_c : ((2 * ∫ z in S8, torusFejerKernel M (z - u) ∂volume : ℝ) : ℂ) =
          (c0 : ℂ) + ∑ ν ∈ Λ, d_coef ν * UnitAddTorus.mFourier ν u := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← integral_complex_ofReal]
        simp_rw [hkernel_diff]
        rw [integral_finsetSum _ fun ν _ =>
          ((((UnitAddTorus.mFourier ν).continuous.star.const_mul _).const_mul _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn]
        rw [Finset.mul_sum]
        have h0_mem : (0 : Ir → ℤ) ∈ Box := by
          rw [Fintype.mem_piFinset]; intro q; simp only [Pi.zero_apply, Finset.mem_Icc]; omega
        rw [← Finset.add_sum_erase Box _ h0_mem]
        congr 1
        · rw [fejerTorusWeight_zero, Complex.ofReal_one]
          have h0_f : ∀ z : UnitAddTorus Ir,
              (1 : ℂ) * (UnitAddTorus.mFourier 0 u * star (UnitAddTorus.mFourier 0 z)) = 1 := by
            intro z; simp [UnitAddTorus.mFourier_zero]
          simp_rw [h0_f]
          rw [setIntegral_const, Measure.real, Complex.real_smul, mul_one]
          dsimp only [c0, fejerCaptureZeroMode]
          push_cast; ring
        · refine Finset.sum_congr rfl fun ν _ => ?_
          have hpull : ∀ z : UnitAddTorus Ir,
              (fejerTorusWeight M ν : ℂ) *
                (UnitAddTorus.mFourier ν u * star (UnitAddTorus.mFourier ν z)) =
              ((fejerTorusWeight M ν : ℂ) * UnitAddTorus.mFourier ν u) *
                star (UnitAddTorus.mFourier ν z) := fun _ => by ring
          simp_rw [hpull]
          rw [MeasureTheory.integral_const_mul]
          dsimp only [d_coef, fejerCaptureModeCoeff]
          push_cast; ring
      have hre := congrArg Complex.re hint_c
      simpa [Complex.add_re, Complex.re_sum] using hre
    rw [← hconv_eq]
    by_cases hu_mem : u ∈ packetCapture H E r s (19 / 160)
    · rw [indicator_of_mem hu_mem]
      let C_cube : Set (UnitAddTorus Ir) :=
        {x | ∀ q : Ir, ‖fourier 1 (x q) - 1‖ ≤ 1 / 160}
      have hcube_sub : C_cube ⊆ (fun x => u + x) ⁻¹' S8 := by
        intro x hx
        change HasProjectiveCircuitApproximation K (1 / 8) s (physicalPacket H E r (u + x))
        obtain ⟨z_ph, hz_ph, C_cir, hC_cir, herr_u⟩ := hu_mem
        refine ⟨z_ph, hz_ph, C_cir, hC_cir, ?_⟩
        have hiso := quantitative_natFindFree_nonstationary_capture_bound.2.1 he hi r (u + x) u
        have hpi_le : ‖fun q : Ir => fourier 1 ((u + x) q) - fourier 1 (u q)‖ ≤ 1 / 160 := by
          refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun q => ?_
          have hq_diff : fourier 1 (u q + x q) - fourier 1 (u q) =
              fourier 1 (u q) * (fourier 1 (x q) - 1) := by
            rw [fourier_arg_add]; ring
          change ‖fourier 1 (u q + x q) - fourier 1 (u q)‖ ≤ 1 / 160
          rw [hq_diff, norm_mul, norm_fourier_int, one_mul]
          exact hx q
        have htri := norm_sub_le_norm_sub_add_norm_sub (physicalPacket H E r (u + x))
          (physicalPacket H E r u) (z_ph • (C_cir.eval : Reg K))
        rw [hiso] at htri
        linarith only [htri, hpi_le, herr_u]
      have htrans_int : (∫ z in S8, torusFejerKernel M (z - u) ∂volume) =
          ∫ x in (fun x => u + x) ⁻¹' S8, torusFejerKernel M x ∂volume := by
        let T_add : Set (UnitAddTorus Ir) := (fun y => u + y) ⁻¹' S8
        have hT_meas : MeasurableSet T_add :=
          hS8_meas.preimage (continuous_const.add continuous_id).measurable
        have hL : (∫ z in S8, torusFejerKernel M (z - u) ∂volume) =
            ∫ z, S8.indicator (fun w => torusFejerKernel M (w - u)) z ∂volume :=
          (MeasureTheory.integral_indicator hS8_meas).symm
        have hR : (∫ x in T_add, torusFejerKernel M x ∂volume) =
            ∫ x, T_add.indicator (torusFejerKernel M) x ∂volume :=
          (MeasureTheory.integral_indicator hT_meas).symm
        change _ = ∫ x in T_add, torusFejerKernel M x ∂volume
        rw [hL, hR]
        have hcomp : ∀ z : UnitAddTorus Ir,
            S8.indicator (fun w => torusFejerKernel M (w - u)) z =
            (T_add.indicator (torusFejerKernel M)) ((-u) + z) := by
          intro z
          have harg : z - u = (-u) + z := sub_eq_neg_add z u
          by_cases hz : z ∈ S8
          · have hadd_mem : (-u) + z ∈ T_add := by
              change u + ((-u) + z) ∈ S8
              rwa [add_neg_cancel_left]
            rw [indicator_of_mem hz, indicator_of_mem hadd_mem, harg]
          · have hadd_not : (-u) + z ∉ T_add := by
              change u + ((-u) + z) ∉ S8
              rwa [add_neg_cancel_left]
            rw [indicator_of_notMem hz, indicator_of_notMem hadd_not]
        simp_rw [hcomp]
        exact integral_add_left_eq_self (T_add.indicator (torusFejerKernel M)) (-u)
      have hf_int : Integrable (torusFejerKernel (d := Ir) M) volume :=
        (continuous_torusFejerKernel M).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmono_int : (∫ x in C_cube, torusFejerKernel M x ∂volume) ≤
          ∫ x in (fun x => u + x) ⁻¹' S8, torusFejerKernel M x ∂volume :=
        setIntegral_mono_set hf_int.integrableOn
          (Eventually.of_forall fun x => torusFejerKernel_nonneg M x) hcube_sub.eventuallyLE
      have hhalf := half_le_setIntegral_chordalCube (d := Ir) (D := D)
        (by rw [hcard_Ir]; exact Nat.sub_lt hD_pos Nat.one_pos)
      rw [htrans_int]
      linarith only [hhalf, hmono_int]
    · rw [indicator_of_notMem hu_mem]
      exact mul_nonneg (by norm_num)
        (integral_nonneg fun z => torusFejerKernel_nonneg M (z - u))
  · filter_upwards [eventually_frame_capacity_sixth] with K ⟨hfc, h64⟩
    refine ⟨hfc, fun {H E e} he hi r => ?_⟩
    let D := 2 ^ K
    let s := D / (32 * (K + 1))
    let S8 := packetCapture H E r s (1 / 8)
    have hvol_le : volume S8 ≤ ENNReal.ofReal ((1 / 6 : ℝ) ^ D) := by
      obtain ⟨eqv, V, hh⟩ := volume_packetCapture_eq_projectiveTarget he hi r
        (Nat.sub_add_cancel (Nat.two_pow_pos K)) s (1 / 8)
      change volume S8 = volume (projectiveContinuousCircuitCaptureTarget eqv V s (1 / 8)) at hh
      exact (hh.le.trans
        ((le_iSup (fun W => volume (projectiveContinuousCircuitCaptureTarget eqv W s (1 / 8))) V).trans
          (le_iSup (fun f : (Fin K → Bool) ≃ Fin (2 ^ K - 1 + 1) =>
            ⨆ W, volume (projectiveContinuousCircuitCaptureTarget f W s (1 / 8))) eqv))).trans hfc
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
    unfold fejerCaptureZeroMode
    linarith only [htoReal, h64]

/-! ## Section 4: Gaussian-Integer Terminal-Slope Symmetric-Orbit Polynomial -/

private def lagrangeNumeratorPoly (R : Type*) [CommRing R] (D : ℕ) (j : Fin D) :
    Polynomial (MvPolynomial (Fin D) R) :=
  ∏ l ∈ Finset.univ.erase j,
    (Polynomial.X - Polynomial.C (MvPolynomial.X l))

private def lagrangeTracePoly {R : Type*} [CommRing R] {D : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (j : Fin D) : MvPolynomial (Fin D) R :=
  ∑ r ∈ Finset.range D,
    (lagrangeNumeratorPoly R D j).coeff r * MvPolynomial.C ((Z * M ^ r).trace)

private def orderedVandermondeRest (R : Type*) [CommRing R] (D : ℕ) (j : Fin D) :
    MvPolynomial (Fin D) R :=
  ∏ a ∈ Finset.univ.erase j, ∏ b ∈ Finset.univ.erase a,
    (MvPolynomial.X a - MvPolynomial.X b)

private def scaledSlopeTerm {R : Type*} [CommRing R] {D : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (j : Fin D) : MvPolynomial (Fin D) R :=
  orderedVandermondeRest R D j * lagrangeTracePoly M Z j

private def slopeOrbitPoly {R : Type*} [CommRing R] {D : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (c : Fin D → ℤ) : MvPolynomial (Fin D) R := by
  classical
  exact ∏ σ : Equiv.Perm (Fin D),
    ∑ i : Fin D, MvPolynomial.C (c i : R) * scaledSlopeTerm M Z (σ i)

private theorem prod_erase_perm {α β : Type*} [Fintype α] [DecidableEq α] [CommMonoid β]
    (τ : Equiv.Perm α) (j : α) (f : α → β) :
    (∏ l ∈ Finset.univ.erase (τ j), f l) = ∏ l ∈ Finset.univ.erase j, f (τ l) := by
  have hmap : (Finset.univ.erase j).map τ.toEmbedding = Finset.univ.erase (τ j) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ τ.injective.ne ha,
      fun hx => ⟨τ.symm x, fun h => hx (by rw [← h, τ.apply_symm_apply]), τ.apply_symm_apply x⟩⟩
  rw [← hmap, Finset.prod_map]
  rfl

private theorem rename_lagrangeNumeratorPoly (R : Type*) [CommRing R] (D : ℕ)
    (τ : Equiv.Perm (Fin D)) (j : Fin D) :
    Polynomial.map (MvPolynomial.rename τ).toRingHom (lagrangeNumeratorPoly R D j) =
      lagrangeNumeratorPoly R D (τ j) := by
  unfold lagrangeNumeratorPoly
  rw [Polynomial.map_prod, prod_erase_perm τ j]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp [Polynomial.map_sub]

private theorem rename_scaledSlopeTerm {R : Type*} [CommRing R] {D : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (τ : Equiv.Perm (Fin D)) (j : Fin D) :
    MvPolynomial.rename τ (scaledSlopeTerm M Z j) = scaledSlopeTerm M Z (τ j) := by
  unfold scaledSlopeTerm
  rw [map_mul]
  congr 1
  · unfold orderedVandermondeRest
    rw [map_prod, prod_erase_perm τ j]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_prod, prod_erase_perm τ a]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp
  · unfold lagrangeTracePoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.rename_C]
    congr 1
    have hc := congrArg (fun p => p.coeff r) (rename_lagrangeNumeratorPoly R D τ j)
    simpa [Polynomial.coeff_map] using hc

private theorem slopeOrbitPoly_isSymmetric {R : Type*} [CommRing R] {D : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (c : Fin D → ℤ) :
    (slopeOrbitPoly M Z c).IsSymmetric := by
  classical
  intro τ
  unfold slopeOrbitPoly
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [map_sum, map_mul, MvPolynomial.rename_C, rename_scaledSlopeTerm]
  rfl

private theorem map_slopeOrbitPoly {R S : Type*} [CommRing R] [CommRing S] {D : ℕ}
    (φ : R →+* S) (M Z : Matrix (Fin D) (Fin D) R) (c : Fin D → ℤ) :
    MvPolynomial.map φ (slopeOrbitPoly M Z c) =
      slopeOrbitPoly (φ.mapMatrix M) (φ.mapMatrix Z) c := by
  classical
  unfold slopeOrbitPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.map_C, map_intCast]
  congr 1
  unfold scaledSlopeTerm
  rw [map_mul]
  congr 1
  · unfold orderedVandermondeRest
    simp [map_prod]
  · unfold lagrangeTracePoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.map_C]
    congr 1
    · have hnum : Polynomial.map (MvPolynomial.map φ) (lagrangeNumeratorPoly R D (σ i)) =
          lagrangeNumeratorPoly S D (σ i) := by
        unfold lagrangeNumeratorPoly
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun l _ => ?_
        simp [Polynomial.map_sub]
      simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff r) hnum
    · congr 1
      rw [← trace_mapMatrix, map_mul, map_pow]

/-- Symmetric-orbit polynomial in the physical Pauli couplings of prefix `k` (`K = k + 3`,
`D = 2 ^ K`) whose value at simple spectra equals the `D!`-fold product of `Δ_ord(E)` times the
`c`-weighted sum of terminal-`Z` eigenvalue slopes. -/
def pauliTerminalSlopePolynomial (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ) :
    MvPolynomial (Fin (Fintype.card (ChainLabel (k + 3)))) ℂ := by
  classical
  let K := k + 3
  let D : ℕ := 2 ^ K
  let Idx := Fin (Fintype.card (ChainLabel K))
  let RC := MvPolynomial Idx ℂ
  let MC := spectralGenericMatrix (chainPauliFin K)
  let ZC : Matrix (Fin D) (Fin D) RC := MvPolynomial.C.mapMatrix (BoundaryField.terminalZ k)
  let coeffPoly : MvPolynomial (Fin (Fintype.card (Fin D))) RC :=
    (MvPolynomial.esymmAlgEquiv (Fin D) RC rfl).symm
      ⟨slopeOrbitPoly MC ZC c, slopeOrbitPoly_isSymmetric MC ZC c⟩
  exact MvPolynomial.eval₂ (RingHom.id RC) (matrixCharacteristicElementaryPolynomial MC) coeffPoly

private theorem terminalZ_entry_mem_gaussianInt (k : ℕ) (i j : Fin (2 ^ (k + 3))) :
    BoundaryField.terminalZ k i j ∈ GaussianInt.toComplex.range := by
  unfold BoundaryField.terminalZ
  rw [SpinExtension.lastPauli_word]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finitePauliMatrix]
  exact GaussianInt.toComplex.range.prod_mem fun t _ => localPauli_mem_gaussianInt _ _ _

private theorem pauliTerminalSlopePolynomial_integral (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ) :
    pauliTerminalSlopePolynomial k c ∈ (MvPolynomial.map GaussianInt.toComplex).range := by
  classical
  let K := k + 3
  let D : ℕ := 2 ^ K
  let Idx := Fin (Fintype.card (ChainLabel K))
  let RG := MvPolynomial Idx GaussianInt
  let RC := MvPolynomial Idx ℂ
  let φ : RG →+* RC := MvPolynomial.map GaussianInt.toComplex
  obtain ⟨MG, hMG⟩ := exists_integral_path_pauli_matrix K
  choose z_ent hz_ent using terminalZ_entry_mem_gaussianInt k
  let ZG : Matrix (Fin D) (Fin D) RG := fun i j => MvPolynomial.C (z_ent i j)
  have hZG : φ.mapMatrix ZG = MvPolynomial.C.mapMatrix (BoundaryField.terminalZ k) := by
    refine Matrix.ext fun i j => ?_
    change φ (MvPolynomial.C (z_ent i j)) = MvPolynomial.C (BoundaryField.terminalZ k i j)
    rw [MvPolynomial.map_C, hz_ent]
  have hMG' : φ.mapMatrix MG = spectralGenericMatrix (chainPauliFin K) :=
    Matrix.ext fun i j => congrFun (congrFun hMG i) j
  let cG (j : Fin (Fintype.card (Fin D))) : RG :=
    (-1) ^ (j.val + 1) * MG.charpoly.coeff (Fintype.card (Fin D) - (j.val + 1))
  have hcG (j : Fin (Fintype.card (Fin D))) :
      φ (cG j) = matrixCharacteristicElementaryPolynomial (spectralGenericMatrix (chainPauliFin K)) j := by
    change φ ((-1) ^ (j.val + 1) * MG.charpoly.coeff _) = (-1) ^ (j.val + 1) * _
    rw [map_mul, map_pow, map_neg, map_one, ← hMG, Matrix.charpoly_map, Polynomial.coeff_map]
  let qG : MvPolynomial (Fin (Fintype.card (Fin D))) RG :=
    (MvPolynomial.esymmAlgEquiv (Fin D) RG rfl).symm
      ⟨slopeOrbitPoly MG ZG c, slopeOrbitPoly_isSymmetric MG ZG c⟩
  let MC := spectralGenericMatrix (chainPauliFin K)
  let ZC : Matrix (Fin D) (Fin D) RC := MvPolynomial.C.mapMatrix (BoundaryField.terminalZ k)
  let qC : MvPolynomial (Fin (Fintype.card (Fin D))) RC :=
    (MvPolynomial.esymmAlgEquiv (Fin D) RC rfl).symm
      ⟨slopeOrbitPoly MC ZC c, slopeOrbitPoly_isSymmetric MC ZC c⟩
  have hq_map : MvPolynomial.map φ qG = qC := by
    have hcomm (p : MvPolynomial (Fin (Fintype.card (Fin D))) RG) :
        (MvPolynomial.esymmAlgHom (Fin D) RC _ (MvPolynomial.map φ p)).val =
          MvPolynomial.map φ (MvPolynomial.esymmAlgHom (Fin D) RG _ p).val := by
      simp only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
      simp only [MvPolynomial.map_esymm]
      congr 1
      exact RingHom.ext fun r => by simp
    apply (MvPolynomial.esymmAlgEquiv (Fin D) RC rfl).injective
    apply Subtype.ext
    change (MvPolynomial.esymmAlgHom (Fin D) RC _ (MvPolynomial.map φ qG)).val =
      (MvPolynomial.esymmAlgHom (Fin D) RC _ qC).val
    have hG_sym : (MvPolynomial.esymmAlgHom (Fin D) RG _ qG).val = slopeOrbitPoly MG ZG c := by
      change ((MvPolynomial.esymmAlgEquiv (Fin D) RG rfl) qG).val = _
      simp [qG]
    have hC_sym : (MvPolynomial.esymmAlgHom (Fin D) RC _ qC).val = slopeOrbitPoly MC ZC c := by
      change ((MvPolynomial.esymmAlgEquiv (Fin D) RC rfl) qC).val = _
      simp [qC]
    rw [hcomm, hG_sym, hC_sym, map_slopeOrbitPoly, hMG', hZG]
  refine ⟨MvPolynomial.eval₂ (RingHom.id RG) cG qG, ?_⟩
  unfold pauliTerminalSlopePolynomial
  dsimp only
  change φ (MvPolynomial.eval₂ (RingHom.id RG) cG qG) = MvPolynomial.eval₂ (RingHom.id RC) _ qC
  rw [MvPolynomial.hom_eval₂, ← hq_map, MvPolynomial.eval₂_map]
  simp only [RingHom.comp_id, RingHom.id_comp, hcG]
  rfl

private theorem trace_eq_sum_orthoEigenBasis {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    {e : Fin D → Fin D → ℂ} {lam : Fin D → ℝ} (heb : IsOrthoEigenBasis H e lam)
    (A : Matrix (Fin D) (Fin D) ℂ) :
    A.trace = ∑ m : Fin D, finiteComplexInner (e m) (A *ᵥ e m) := by
  let U : Matrix (Fin D) (Fin D) ℂ := fun x j => e j x
  have hstarU_U : Uᴴ * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [U, Matrix.conjTranspose_apply, Complex.star_def, finiteComplexInner] using heb.orth j k
  have hU_starU : U * Uᴴ = 1 := mul_eq_one_comm.mp hstarU_U
  have htr : (Uᴴ * A * U).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hU_starU, one_mul]
  rw [← htr, Matrix.trace]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
    finiteComplexInner, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem eval_scaledSlopeTerm_orthoEigenBasis {D : ℕ}
    {H Z : Matrix (Fin D) (Fin D) ℂ} {e : Fin D → Fin D → ℂ} {E : Fin D → ℝ}
    (heb : IsOrthoEigenBasis H e E) (_hinj : Function.Injective E) (j : Fin D) :
    MvPolynomial.eval (fun a : Fin D => (E a : ℂ)) (scaledSlopeTerm H Z j) =
      (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, ((E a : ℂ) - (E b : ℂ))) *
        finiteComplexInner (e j) (Z *ᵥ e j) := by
  let EC (a : Fin D) : ℂ := (E a : ℂ)
  let q_eval : Polynomial ℂ := Polynomial.map (MvPolynomial.eval EC) (lagrangeNumeratorPoly ℂ D j)
  have hq_eq : q_eval = ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (EC l)) := by
    dsimp only [q_eval, lagrangeNumeratorPoly]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp [Polynomial.map_sub]
  have hq_deg : q_eval.natDegree < D := by
    rw [hq_eq]
    have hle : (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (EC l))).natDegree ≤
        ∑ _l ∈ Finset.univ.erase j, 1 := by
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [Polynomial.natDegree_X_sub_C]
    have hD_pos : 0 < D := Fin.pos j
    have hcard : (Finset.univ.erase j : Finset (Fin D)).card = D - 1 := by simp
    simp only [Finset.sum_const, hcard, smul_eq_mul, mul_one] at hle
    omega
  let Amat : Matrix (Fin D) (Fin D) ℂ := ∑ r ∈ Finset.range D, q_eval.coeff r • H ^ r
  have hpow_eigen (r : ℕ) (m : Fin D) : H ^ r *ᵥ e m = (EC m ^ r) • e m := by
    induction r with
    | zero => simp [EC]
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heb.eigen m, smul_smul,
        pow_succ']
      congr 1
      dsimp only [EC]; ring
  have hA_eigen (m : Fin D) :
      Amat *ᵥ e m = (∏ l ∈ Finset.univ.erase j, (EC m - EC l)) • e m := by
    dsimp only [Amat]
    rw [Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hpow_eigen, smul_smul, ← Finset.sum_smul]
    congr 1
    have hpoly_eval : q_eval.eval (EC m) = ∑ r ∈ Finset.range D, q_eval.coeff r * EC m ^ r :=
      Polynomial.eval_eq_sum_range' hq_deg (EC m)
    rw [← hpoly_eval, hq_eq, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp
  have htr_eval : MvPolynomial.eval EC (lagrangeTracePoly H Z j) =
      (∏ l ∈ Finset.univ.erase j, (EC j - EC l)) * finiteComplexInner (e j) (Z *ᵥ e j) := by
    unfold lagrangeTracePoly
    rw [map_sum]
    have hsum_tr : (∑ r ∈ Finset.range D,
        MvPolynomial.eval EC ((lagrangeNumeratorPoly ℂ D j).coeff r *
          MvPolynomial.C ((Z * H ^ r).trace))) = (Z * Amat).trace := by
      dsimp only [Amat]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, MvPolynomial.eval_C, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp [q_eval, Polynomial.coeff_map]
    rw [hsum_tr, trace_eq_sum_orthoEigenBasis heb (Z * Amat)]
    rw [Finset.sum_eq_single j]
    · rw [← Matrix.mulVec_mulVec, hA_eigen j, Matrix.mulVec_smul, finiteComplexInner_smul_right]
    · intro m _ hmj
      have hzero_prod : (∏ l ∈ Finset.univ.erase j, (EC m - EC l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (sub_self _)
      rw [← Matrix.mulVec_mulVec, hA_eigen m, hzero_prod, zero_smul, Matrix.mulVec_zero]
      simp [finiteComplexInner]
    · exact fun hnot => (hnot (Finset.mem_univ j)).elim
  unfold scaledSlopeTerm
  rw [map_mul, htr_eval]
  have hvand : MvPolynomial.eval EC (orderedVandermondeRest ℂ D j) =
      ∏ a ∈ Finset.univ.erase j, ∏ b ∈ Finset.univ.erase a, (EC a - EC b) := by
    unfold orderedVandermondeRest
    simp [map_prod, EC]
  rw [hvand, ← mul_assoc]
  congr 1
  rw [mul_comm, Finset.mul_prod_erase Finset.univ
    (fun a => ∏ b ∈ Finset.univ.erase a, (EC a - EC b)) (Finset.mem_univ j)]

private theorem pauliTerminalSlopePolynomial_eval_ortho (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ)
    (x : Fin (Fintype.card (ChainLabel (k + 3))) → ℝ)
    {e : Fin (2 ^ (k + 3)) → Fin (2 ^ (k + 3)) → ℂ} {E : Fin (2 ^ (k + 3)) → ℝ}
    (heb : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin (k + 3)) x) e E)
    (hinj : Function.Injective E) :
    let D : ℕ := 2 ^ (k + 3)
    MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTerminalSlopePolynomial k c) =
      (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, ((E a : ℂ) - (E b : ℂ))) ^ D.factorial *
        ∏ σ : Equiv.Perm (Fin D),
          ∑ i : Fin D, (c i : ℂ) *
            finiteComplexInner (e (σ i)) (BoundaryField.terminalZ k *ᵥ e (σ i)) := by
  classical
  intro D
  let K := k + 3
  let Idx := Fin (Fintype.card (ChainLabel K))
  let xC (a : Idx) : ℂ := (x a : ℂ)
  let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x
  let H : Matrix (Fin D) (Fin D) ℂ := spectralEnsembleMatrix (chainPauliFin K) x
  let Z : Matrix (Fin D) (Fin D) ℂ := BoundaryField.terminalZ k
  let MC : Matrix (Fin D) (Fin D) (MvPolynomial Idx ℂ) := spectralGenericMatrix (chainPauliFin K)
  let ZC : Matrix (Fin D) (Fin D) (MvPolynomial Idx ℂ) := MvPolynomial.C.mapMatrix Z
  let evHom : MvPolynomial Idx ℂ →+* ℂ := MvPolynomial.eval xC
  let qC := (MvPolynomial.esymmAlgEquiv (Fin D) (MvPolynomial Idx ℂ) rfl).symm
    ⟨slopeOrbitPoly MC ZC c, slopeOrbitPoly_isSymmetric MC ZC c⟩
  have h1 : MvPolynomial.eval xC (pauliTerminalSlopePolynomial k c) =
      MvPolynomial.eval (fun j => evHom (matrixCharacteristicElementaryPolynomial MC j))
        (MvPolynomial.map evHom qC) := by
    unfold pauliTerminalSlopePolynomial
    dsimp only
    change evHom (MvPolynomial.eval₂ (RingHom.id _) (matrixCharacteristicElementaryPolynomial MC) qC) = _
    rw [MvPolynomial.hom_eval₂, MvPolynomial.eval_map]
    rfl
  have hMC_eval : evHom.mapMatrix MC = H := map_spectralGenericMatrix_eq x
  have hZC_eval : evHom.mapMatrix ZC = Z := by
    refine Matrix.ext fun i j => ?_
    change evHom (MvPolynomial.C (Z i j)) = Z i j
    simp [evHom]
  have hqC_map : MvPolynomial.map evHom qC =
      (MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).symm
        ⟨slopeOrbitPoly H Z c, slopeOrbitPoly_isSymmetric H Z c⟩ := by
    have hcomm (p : MvPolynomial (Fin (Fintype.card (Fin D))) (MvPolynomial Idx ℂ)) :
        (MvPolynomial.esymmAlgHom (Fin D) ℂ _ (MvPolynomial.map evHom p)).val =
          MvPolynomial.map evHom (MvPolynomial.esymmAlgHom (Fin D) (MvPolynomial Idx ℂ) _ p).val := by
      simp only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
      simp only [MvPolynomial.map_esymm]
      congr 1
      exact RingHom.ext fun r => by simp
    apply (MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).injective
    apply Subtype.ext
    have hL : (MvPolynomial.esymmAlgHom (Fin D) (MvPolynomial Idx ℂ) _ qC).val =
        slopeOrbitPoly MC ZC c := by
      change ((MvPolynomial.esymmAlgEquiv (Fin D) (MvPolynomial Idx ℂ) rfl) qC).val = _
      simp [qC]
    have hR : ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl)
        ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).symm
          ⟨slopeOrbitPoly H Z c, slopeOrbitPoly_isSymmetric H Z c⟩)).val =
        slopeOrbitPoly H Z c := by
      simp
    rw [hR]
    change (MvPolynomial.esymmAlgHom (Fin D) ℂ _ (MvPolynomial.map evHom qC)).val =
      slopeOrbitPoly H Z c
    rw [hcomm, hL, map_slopeOrbitPoly, hMC_eval, hZC_eval]
  -- Relate `E` to `hH.eigenvalues` via power-sum equality of sorted tuples.
  have hpow_E (p : ℕ) : (∑ i : Fin D, E i ^ p) = ((H ^ p).trace).re := by
    rw [trace_eq_sum_orthoEigenBasis heb (H ^ p)]
    have hp (m : Fin D) : H ^ p *ᵥ e m = ((E m ^ p : ℝ) : ℂ) • e m := by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heb.eigen m, smul_smul]
        congr 1
        rw [pow_succ']
        push_cast; ring
    simp_rw [hp, finiteComplexInner_smul_right, heb.orth _ _, if_true, mul_one]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => (Complex.ofReal_re _).symm
  have hsorted_eq : sortedTuple E = sortedTuple hH.eigenvalues := by
    refine eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple E) (monotone_sortedTuple _) fun p => ?_
    rw [sum_pow_sortedTuple, sum_pow_sortedTuple, hpow_E p, sum_pow_eigenvalues_eq_trace_pow_re hH p]
  let τ_perm : Equiv.Perm (Fin D) :=
    (Tuple.sort E).symm.trans (Tuple.sort hH.eigenvalues)
  have hE_perm (i : Fin D) : hH.eigenvalues (τ_perm i) = E i := by
    have hi := congrFun hsorted_eq ((Tuple.sort E).symm i)
    simpa [sortedTuple, τ_perm] using hi.symm
  have hcoeff_esymm (j : Fin (Fintype.card (Fin D))) :
      evHom (matrixCharacteristicElementaryPolynomial MC j) =
        MvPolynomial.eval (fun i : Fin D => (E i : ℂ))
          (MvPolynomial.esymm (Fin D) ℂ (j.val + 1)) := by
    change MvPolynomial.eval₂ (RingHom.id ℂ) xC (matrixCharacteristicElementaryPolynomial MC j) = _
    rw [eval_matrixCharacteristicElementaryPolynomial, map_spectralGenericMatrix_eq x,
      matrixCharacteristicElementaryCoefficient_eq_hermitianEigenvalues _ hH j]
    have hq_to_c : MvPolynomial.eval₂ (Rat.castHom ℂ) (fun i => (hH.eigenvalues i : ℂ))
        (MvPolynomial.esymm (Fin D) ℚ (j.val + 1)) =
        MvPolynomial.eval (fun i => (hH.eigenvalues i : ℂ))
          (MvPolynomial.esymm (Fin D) ℂ (j.val + 1)) := by
      rw [← MvPolynomial.eval_map, MvPolynomial.map_esymm]
    rw [hq_to_c]
    have hsym := MvPolynomial.esymm_isSymmetric (Fin D) ℂ (j.val + 1) τ_perm
    have hev := congrArg (MvPolynomial.eval (fun i : Fin D => (hH.eigenvalues i : ℂ))) hsym
    rw [MvPolynomial.eval_rename] at hev
    exact hev.symm.trans (congrArg (fun f => MvPolynomial.eval f _)
      (funext fun i => by simp [Function.comp_apply, hE_perm i]))
  rw [h1, hqC_map]
  simp_rw [hcoeff_esymm]
  have hesymm_inv : MvPolynomial.eval
      (fun j : Fin (Fintype.card (Fin D)) =>
        MvPolynomial.eval (fun i : Fin D => (E i : ℂ)) (MvPolynomial.esymm (Fin D) ℂ (j.val + 1)))
      ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).symm
        ⟨slopeOrbitPoly H Z c, slopeOrbitPoly_isSymmetric H Z c⟩) =
      MvPolynomial.eval (fun i : Fin D => (E i : ℂ)) (slopeOrbitPoly H Z c) := by
    let pSym := (MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).symm
      ⟨slopeOrbitPoly H Z c, slopeOrbitPoly_isSymmetric H Z c⟩
    have h := congrArg (MvPolynomial.aeval (fun i : Fin D => (E i : ℂ)))
      (show (MvPolynomial.esymmAlgHom (Fin D) ℂ (Fintype.card (Fin D)) pSym).val =
        slopeOrbitPoly H Z c by
        change ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl) pSym).val = _; simp [pSym])
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply] at h
    have hid : algebraMap ℂ ℂ = RingHom.id ℂ := RingHom.ext fun _ => rfl
    simpa only [MvPolynomial.aeval_def, hid, MvPolynomial.eval₂_id] using h
  rw [hesymm_inv]
  unfold slopeOrbitPoly
  rw [map_prod]
  let Δ_val : ℂ := ∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, ((E a : ℂ) - (E b : ℂ))
  have hprod_eq : (∏ σ : Equiv.Perm (Fin D),
      MvPolynomial.eval (fun i : Fin D => (E i : ℂ))
        (∑ i : Fin D, MvPolynomial.C (c i : ℂ) * scaledSlopeTerm H Z (σ i))) =
      ∏ σ : Equiv.Perm (Fin D),
        (Δ_val * ∑ i : Fin D, (c i : ℂ) * finiteComplexInner (e (σ i)) (Z *ᵥ e (σ i))) := by
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.eval_C, eval_scaledSlopeTerm_orthoEigenBasis heb hinj (σ i)]
    dsimp only [Δ_val]; ring
  rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

private theorem star_dotProduct_eq_finiteComplexInner {I : Type*} [Fintype I] (u v : I → ℂ) :
    star u ⬝ᵥ v = finiteComplexInner u v := by
  unfold dotProduct finiteComplexInner
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.star_apply, RCLike.star_def]

private theorem hermitian_inner_self_im_zero {I : Type*} [Fintype I] [DecidableEq I]
    {Z : Matrix I I ℂ} (hZ : Z.IsHermitian) (v : I → ℂ) :
    (finiteComplexInner v (Z *ᵥ v)).im = 0 := by
  rw [← star_dotProduct_eq_finiteComplexInner]
  exact hZ.im_star_dotProduct_mulVec_self v

private theorem terminalZ_isHermitian (k : ℕ) : (BoundaryField.terminalZ k).IsHermitian := by
  unfold BoundaryField.terminalZ
  have hZ : (SpinExtension.lastPauli (k + 2) 2).IsHermitian := by
    rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
  exact hZ.reindex _

private theorem terminalZ_sq_eq_one (k : ℕ) :
    BoundaryField.terminalZ k * BoundaryField.terminalZ k = 1 := by
  unfold BoundaryField.terminalZ
  have hmul : Matrix.reindex (qubitConfigFin (k + 3)) (qubitConfigFin (k + 3))
      (SpinExtension.lastPauli (k + 2) 2) *
      Matrix.reindex (qubitConfigFin (k + 3)) (qubitConfigFin (k + 3))
      (SpinExtension.lastPauli (k + 2) 2) =
      Matrix.reindex (qubitConfigFin (k + 3)) (qubitConfigFin (k + 3))
      (SpinExtension.lastPauli (k + 2) 2 * SpinExtension.lastPauli (k + 2) 2) :=
    (Matrix.reindexAlgEquiv ℂ ℂ (qubitConfigFin (k + 3))).map_mul _ _ |>.symm
  rw [hmul, SpinExtension.lastPauli_square]
  exact (Matrix.reindexAlgEquiv ℂ ℂ (qubitConfigFin (k + 3))).map_one

private theorem abs_terminalZ_expectation_le_one (k : ℕ) {v : Fin (2 ^ (k + 3)) → ℂ}
    (hv : finiteComplexInner v v = 1) :
    |(finiteComplexInner v (BoundaryField.terminalZ k *ᵥ v)).re| ≤ 1 := by
  let Z : Matrix (Fin (2 ^ (k + 3))) (Fin (2 ^ (k + 3))) ℂ := BoundaryField.terminalZ k
  have hZ_herm := terminalZ_isHermitian k
  have hZ_sq := terminalZ_sq_eq_one k
  have hnorm_Zv : finiteComplexInner (Z *ᵥ v) (Z *ᵥ v) = 1 := by
    rw [← star_dotProduct_eq_finiteComplexInner, Matrix.star_mulVec, hZ_herm.eq,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hZ_sq, Matrix.one_mulVec,
      star_dotProduct_eq_finiteComplexInner, hv]
  have hconj_inner : conj (finiteComplexInner v (Z *ᵥ v)) = finiteComplexInner (Z *ᵥ v) v := by
    simp only [finiteComplexInner, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  rw [abs_le]
  constructor
  · let w := fun x => v x + (Z *ᵥ v) x
    have hw_nn : 0 ≤ (finiteComplexInner w w).re := by
      simp only [finiteComplexInner, Complex.re_sum]
      exact Finset.sum_nonneg fun x _ => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
    have hw_eq : finiteComplexInner w w =
        finiteComplexInner v v + finiteComplexInner (Z *ᵥ v) (Z *ᵥ v) +
          (finiteComplexInner v (Z *ᵥ v) + conj (finiteComplexInner v (Z *ᵥ v))) := by
      rw [hconj_inner]
      simp only [w, finiteComplexInner, map_add, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    rw [hw_eq, hv, hnorm_Zv] at hw_nn
    simp only [Complex.add_re, Complex.one_re, Complex.conj_re] at hw_nn
    linarith only [hw_nn]
  · let w := fun x => v x - (Z *ᵥ v) x
    have hw_nn : 0 ≤ (finiteComplexInner w w).re := by
      simp only [finiteComplexInner, Complex.re_sum]
      exact Finset.sum_nonneg fun x _ => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
    have hw_eq : finiteComplexInner w w =
        finiteComplexInner v v + finiteComplexInner (Z *ᵥ v) (Z *ᵥ v) -
          (finiteComplexInner v (Z *ᵥ v) + conj (finiteComplexInner v (Z *ᵥ v))) := by
      rw [hconj_inner]
      simp only [w, finiteComplexInner, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hw_eq, hv, hnorm_Zv] at hw_nn
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re] at hw_nn
    linarith only [hw_nn]

private theorem quadForm_reindex_eq_conjUnitary_diag {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {H Z : Matrix I I ℂ} (hH : H.IsHermitian)
    (σ : I ≃ J) (x : I) :
    let v : J → ℂ := fun m => hermitianEigenBasis H hH x (σ.symm m)
    finiteComplexInner v (Matrix.reindex σ σ Z *ᵥ v) =
      (((hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * Z *
        (hH.eigenvectorUnitary : Matrix I I ℂ)) x x) := by
  intro v
  have hlhs : finiteComplexInner v (Matrix.reindex σ σ Z *ᵥ v) =
      ∑ b : I, ∑ b' : I,
        conj ((hH.eigenvectorBasis x).ofLp b) * Z b b' * (hH.eigenvectorBasis x).ofLp b' := by
    simp only [finiteComplexInner, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, v, hermitianEigenBasis]
    rw [σ.symm.sum_comp (fun b => conj ((hH.eigenvectorBasis x).ofLp b) *
      ∑ n : J, Z b (σ.symm n) * (hH.eigenvectorBasis x).ofLp (σ.symm n))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [σ.symm.sum_comp (fun b' => Z b b' * (hH.eigenvectorBasis x).ofLp b'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => (mul_assoc _ _ _).symm
  have hrhs : (((hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * Z *
        (hH.eigenvectorUnitary : Matrix I I ℂ)) x x) =
      ∑ b : I, ∑ b' : I,
        conj ((hH.eigenvectorBasis x).ofLp b) * Z b b' * (hH.eigenvectorBasis x).ofLp b' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
  exact hlhs.trans hrhs.symm

private theorem pauliTerminalSlopePolynomial_ne_zero (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ)
    (hbal : SpectralCharacterBalanced c) (hc : c ≠ 0) :
    pauliTerminalSlopePolynomial k c ≠ 0 := by
  classical
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw; infer_instance
  -- Extract one concrete real witness `(ω, z)` from `gaussian_boundary_projective_slopes`.
  obtain ⟨ω, hω⟩ := BoundaryField.gaussian_boundary_projective_slopes.exists
  obtain ⟨B, hB_cnt, hB⟩ := hω k
  have hnot_sub : ¬ (Icc (0 : ℝ) 1 ⊆ B) := fun hsub => by
    have h0 : volume (Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub (hB_cnt.measure_zero volume)
    rw [Real.volume_Icc] at h0
    norm_num at h0
  obtain ⟨z, _, hz⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨hmaxE, _hana, hmaxSlope⟩ := hB z hz
  let K := k + 3
  let D := 2 ^ K
  let q_eqv := qubitConfigFin K
  let ω_z := Function.update ω (terminalCoordinate k) (ω (terminalCoordinate k) + z)
  have hH_eq : BoundaryField.boundaryHamiltonian ω k z =
      pathHamiltonian (pathPauliDisorderShell ω_z (k + 1)) := by
    have hupd := boundary_update ω k (ω (terminalCoordinate k) + z) 0
    simp only [add_sub_cancel_left, add_zero, BoundaryField.boundaryHamiltonian,
      Complex.ofReal_zero, zero_smul] at hupd
    exact hupd.symm
  let x_wit (i : Fin (Fintype.card (ChainLabel K))) : ℝ :=
    pathPauliDisorderShell ω_z (k + 1) (pathCoeffEquiv (k + 1) i)
  have hmat_eq : Matrix.reindex q_eqv q_eqv (BoundaryField.boundaryHamiltonian ω k z) =
      spectralEnsembleMatrix (chainPauliFin K) x_wit := by
    rw [hH_eq]
    exact reindex_pathHamiltonian (pathPauliDisorderShell ω_z (k + 1))
  let hHz := BoundaryField.boundaryHermitian ω k z
  let eqv_fin := Fintype.equivFin (Fin K → Bool)
  let p_sort := (Tuple.sort (hHz.eigenvalues ∘ eqv_fin.symm)).trans eqv_fin.symm
  have hinj_Hz : Function.Injective hHz.eigenvalues := by
    have hord_inj : Function.Injective (BoundaryField.orderedBoundaryEnergy ω k z) := hmaxE.injective
    have hsort_inj : Function.Injective (sortedTuple (hHz.eigenvalues ∘ eqv_fin.symm)) := by
      intro u v huv
      have hbuv : BoundaryField.orderedBoundaryEnergy ω k z (eqv_fin.symm u) =
          BoundaryField.orderedBoundaryEnergy ω k z (eqv_fin.symm v) := by
        dsimp only [BoundaryField.orderedBoundaryEnergy, BoundaryField.sortedFieldLevels]
        rwa [eqv_fin.apply_symm_apply, eqv_fin.apply_symm_apply]
      exact eqv_fin.symm.injective (hord_inj hbuv)
    rw [← injective_iff_injective_sortedTuple] at hsort_inj
    intro a b hab
    have hab' : (hHz.eigenvalues ∘ eqv_fin.symm) (eqv_fin a) =
        (hHz.eigenvalues ∘ eqv_fin.symm) (eqv_fin b) := by
      simp only [Function.comp_apply, eqv_fin.symm_apply_apply, hab]
    exact eqv_fin.injective (hsort_inj hab')
  let e_num (j m : Fin D) : ℂ :=
    hermitianEigenBasis (BoundaryField.boundaryHamiltonian ω k z) hHz
      (p_sort (eqv_fin (q_eqv.symm j))) (q_eqv.symm m)
  let E_num (j : Fin D) : ℝ := hHz.eigenvalues (p_sort (eqv_fin (q_eqv.symm j)))
  have heb_orig := isOrthoEigenBasis_hermitian (BoundaryField.boundaryHamiltonian ω k z) hHz
  have heb_perm := heb_orig.reindex (eqv_fin.trans p_sort)
  have hB_re : Matrix.reindex q_eqv.symm q_eqv.symm
      (spectralEnsembleMatrix (chainPauliFin K) x_wit) =
      BoundaryField.boundaryHamiltonian ω k z := by
    ext b1 b2
    simp [← hmat_eq]
  have heb_re : IsOrthoEigenBasis
      (Matrix.reindex q_eqv.symm q_eqv.symm (spectralEnsembleMatrix (chainPauliFin K) x_wit))
      (fun b => hermitianEigenBasis (BoundaryField.boundaryHamiltonian ω k z) hHz
        (p_sort (eqv_fin b)))
      (fun b => hHz.eigenvalues (p_sort (eqv_fin b))) := by
    rw [hB_re]
    exact heb_perm
  have heb_num : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin K) x_wit) e_num E_num :=
    IsOrthoEigenBasis.ofReindex q_eqv.symm heb_re
  have hinj_num : Function.Injective E_num :=
    hinj_Hz.comp (p_sort.injective.comp (eqv_fin.injective.comp q_eqv.symm.injective))
  -- Identify `deriv (fun u => orderedBoundaryEnergy ω k u b) z` with the diagonal expectations.
  have hZ_herm : (SpinExtension.lastPauli (k + 2) 2).IsHermitian := by
    rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
  have hslope_eq (j : Fin D) :
      (finiteComplexInner (e_num j) (BoundaryField.terminalZ k *ᵥ e_num j)).re =
        deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm j)) z := by
    obtain ⟨_, hd1, _⟩ := affine_sortedFieldLevels_first_and_second_deriv
      (isSelfAdjoint_pathHamiltonian _).isHermitian hZ_herm (BoundaryField.boundaryHermitian ω k)
      hinj_Hz (eqv_fin (q_eqv.symm j))
    refine Eq.trans ?_ hd1.symm
    exact congrArg Complex.re
      (quadForm_reindex_eq_conjUnitary_diag hHz q_eqv (p_sort (eqv_fin (q_eqv.symm j))))
  intro hpoly_zero
  have hev := pauliTerminalSlopePolynomial_eval_ortho k c x_wit heb_num hinj_num
  rw [hpoly_zero, map_zero] at hev
  have hvand_ne : (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, ((E_num a : ℂ) - (E_num b : ℂ))) ^ D.factorial ≠ 0 := by
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr ?_)
    exact fun hEq => (Finset.mem_erase.mp hb).1 (hinj_num (Complex.ofReal_injective hEq)).symm
  have hprod_ne : (∏ σ : Equiv.Perm (Fin D),
      ∑ i : Fin D, (c i : ℂ) *
        finiteComplexInner (e_num (σ i)) (BoundaryField.terminalZ k *ᵥ e_num (σ i))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun σ _ => ?_
    intro hsum0
    have hre0 := congrArg Complex.re hsum0
    simp only [Complex.zero_re, Complex.re_sum] at hre0
    have hre_term (i : Fin D) :
        ((c i : ℂ) * finiteComplexInner (e_num (σ i))
          (BoundaryField.terminalZ k *ᵥ e_num (σ i))).re =
        (c i : ℝ) * deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm (σ i))) z := by
      have him := hermitian_inner_self_im_zero (terminalZ_isHermitian k) (e_num (σ i))
      rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, hslope_eq]
    simp_rw [hre_term] at hre0
    -- Reindex `m (b : Fin K → Bool) := c (σ.symm (q_eqv b))` and apply `hmaxSlope`!
    let m_cfg (b : Fin K → Bool) : ℤ := c (σ.symm (q_eqv b))
    have hm_bal : (∑ b : Fin K → Bool, m_cfg b) = 0 := by
      have h1 : (∑ b : Fin K → Bool, c (σ.symm (q_eqv b))) = ∑ i : Fin D, c i :=
        Equiv.sum_comp (q_eqv.trans σ.symm) c
      exact h1.trans hbal
    have hm_sum : (∑ b : Fin K → Bool,
        (m_cfg b : ℝ) * deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z) = 0 := by
      have h1 : (∑ b : Fin K → Bool,
          (c (σ.symm (q_eqv b)) : ℝ) *
            deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z) =
          ∑ i : Fin D, (c i : ℝ) *
            deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm (σ i))) z := by
        rw [← (q_eqv.trans σ.symm).sum_comp
          (fun j => (c j : ℝ) * deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm (σ j))) z)]
        simp [Equiv.trans_apply]
      exact h1.trans hre0
    have hm0 := hmaxSlope m_cfg hm_bal hm_sum
    apply hc
    funext i
    simpa [m_cfg] using congrFun hm0 (q_eqv.symm (σ i))
  exact mul_ne_zero hvand_ne hprod_ne hev.symm

private theorem pauliTerminalSlopePolynomial_totalDegree (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ)
    (hbal : SpectralCharacterBalanced c) (hc : c ≠ 0) :
    let D : ℕ := 2 ^ (k + 3)
    (pauliTerminalSlopePolynomial k c).totalDegree = D.factorial * (D * (D - 1)) := by
  intro D
  let K := k + 3
  let Idx := Fin (Fintype.card (ChainLabel K))
  let p := pauliTerminalSlopePolynomial k c
  let deg := D.factorial * (D * (D - 1))
  apply MvPolynomial.IsHomogeneous.totalDegree _ (pauliTerminalSlopePolynomial_ne_zero k c hbal hc)
  apply homogeneous_of_doubling
  -- Both sides are continuous on `Idx → ℝ`; prove equality on the dense simple-spectrum locus!
  let lhs (x : Idx → ℝ) : ℂ := MvPolynomial.eval (fun i => (2 : ℂ) * (x i : ℂ)) p
  let rhs (x : Idx → ℝ) : ℂ := (2 : ℂ) ^ deg * MvPolynomial.eval (fun i => (x i : ℂ)) p
  have hlhs_cont : Continuous lhs :=
    p.continuous_eval.comp (continuous_pi fun i =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))
  have hrhs_cont : Continuous rhs :=
    continuous_const.mul (p.continuous_eval.comp (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (continuous_apply i)))
  -- Simple locus has complement of Lebesgue measure zero (`spectralDiscriminantC ≠ 0`), hence is dense!
  have hsimple_ae : ∀ᵐ x : Idx → ℝ ∂(Measure.pi fun _ : Idx => gaussianReal 0 1),
      Function.Injective (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues := by
    -- If not injective, `spectralDiscriminantPoly = 0 < r^d` for arbitrarily small `r`!
    by_contra hnot_ae
    rw [ae_iff] at hnot_ae
    let S_deg := {x : Idx → ℝ | ¬ Function.Injective
      (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues}
    have hpos : 0 < (Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg :=
      pos_iff_ne_zero.mpr hnot_ae
    have hpos_real : 0 < ((Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg).toReal :=
      ENNReal.toReal_pos hnot_ae (measure_ne_top _ _)
    let d_disc := spectralDiscriminantDegree (2 ^ K)
    let r_eps := min 1 (((Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg).toReal /
      (4 * ((d_disc : ℝ) + 1)))
    have hr_pos : 0 < r_eps := lt_min zero_lt_one (div_pos hpos_real (by positivity))
    have hr_le1 : r_eps ≤ 1 := min_le_left _ _
    have htail := gaussian_pauli_discriminant_lower_tail k hr_pos hr_le1
    have hsub : S_deg ⊆ {x | MvPolynomial.eval x (spectralDiscriminantPoly (chainPauliFin K)) <
        r_eps ^ d_disc} := by
      intro x hx
      dsimp only [mem_setOf_eq]
      rw [eval_spectralDiscriminantPoly (chainPauliFin_isHermitian K)]
      have hzero_prod : (∏ a : Fin (2 ^ K), ∏ b ∈ Finset.Ioi a,
          ((isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues b -
            (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues a)) = 0 := by
        have hnot_inj : ¬ Function.Injective
            (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues := hx
        rw [Function.Injective] at hnot_inj
        push Not at hnot_inj
        obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) (sub_eq_zero.mpr hij_eq.symm))
        · exact (hij_ne rfl).elim
        · exact Finset.prod_eq_zero (Finset.mem_univ j)
            (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hji) (sub_eq_zero.mpr hij_eq))
      rw [hzero_prod, zero_pow (by decide)]
      exact pow_pos hr_pos _
    have hle := (measure_mono hsub).trans htail
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at htoR
    have hr_lt : 2 * (d_disc : ℝ) * r_eps ≤
        ((Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg).toReal / 2 := by
      have h1 : r_eps ≤ ((Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg).toReal /
          (4 * ((d_disc : ℝ) + 1)) := min_le_right _ _
      have h2 : 2 * (d_disc : ℝ) * r_eps ≤ 2 * ((d_disc : ℝ) + 1) * r_eps :=
        mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      have hden : 0 < (d_disc : ℝ) + 1 := by positivity
      calc 2 * (d_disc : ℝ) * r_eps ≤ 2 * ((d_disc : ℝ) + 1) * r_eps := h2
        _ ≤ 2 * ((d_disc : ℝ) + 1) *
            (((Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg).toReal /
              (4 * ((d_disc : ℝ) + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((Measure.pi fun _ : Idx => gaussianReal 0 1) S_deg).toReal / 2 := by
            field_simp [hden.ne']; ring
    linarith only [htoR, hr_lt, hpos_real]
  have hdense_simple : Dense {x : Idx → ℝ |
      Function.Injective (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues} := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra h_empty
    have hU_sub : U ⊆ {x : Idx → ℝ |
        ¬ Function.Injective (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues} := by
      intro x hxU hinj
      exact Set.not_nonempty_iff_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr
        fun y hy => h_empty ⟨y, hy⟩) ⟨x, hxU, hinj⟩
    -- Standard Gaussian measure on `Idx → ℝ` gives strictly positive measure to every nonempty open set!
    obtain ⟨x₀, hx₀⟩ := hUne
    obtain ⟨ε_r, hε_r, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let Q_open : Set (Idx → ℝ) := Set.univ.pi fun i => Ioo (x₀ i - ε_r / 2) (x₀ i + ε_r / 2)
    have hQ_sub_U : Q_open ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε_r]
      intro i
      obtain ⟨hlo, hhi⟩ := hy i (Set.mem_univ i)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hQ_pos : 0 < (Measure.pi fun _ : Idx => gaussianReal 0 1) Q_open := by
      rw [Measure.pi_pi]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pos_iff_ne_zero.mp ?_)
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
      have hvol_pos : 0 < volume (Ioo (x₀ i - ε_r / 2) (x₀ i + ε_r / 2)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      refine pos_iff_ne_zero.mpr fun h0 => hvol_pos.ne' ?_
      rw [withDensity_apply _ measurableSet_Ioo, lintegral_eq_zero_iff
        (ProbabilityTheory.measurable_gaussianPDF 0 1)] at h0
      have hae := (ae_restrict_iff' measurableSet_Ioo).mp h0
      exact measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun z hz hmem => by
        have hz0 : ProbabilityTheory.gaussianPDF 0 1 z = 0 := hz hmem
        have hpos : 0 < ProbabilityTheory.gaussianPDF 0 1 z :=
          ENNReal.ofReal_pos.mpr (ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero)
        exact hpos.ne' hz0)
    have hnull : (Measure.pi fun _ : Idx => gaussianReal 0 1)
        {x : Idx → ℝ | ¬ Function.Injective
          (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues} = 0 :=
      ae_iff.mp hsimple_ae
    exact hQ_pos.ne' (measure_mono_null (hQ_sub_U.trans hU_sub) hnull)
  have heq_on_simple : ∀ x ∈ {x : Idx → ℝ |
      Function.Injective (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x).eigenvalues},
      lhs x = rhs x := by
    intro x hinj
    let hHx := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x
    let heb_x := isOrthoEigenBasis_hermitian (spectralEnsembleMatrix (chainPauliFin K) x) hHx
    let e_x := hermitianEigenBasis (spectralEnsembleMatrix (chainPauliFin K) x) hHx
    have heb_2x : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin K) (fun i => 2 * x i))
        e_x (fun j => 2 * hHx.eigenvalues j) := by
      have hsmul : spectralEnsembleMatrix (chainPauliFin K) (fun i => 2 * x i) =
          ((2 : ℝ) : ℂ) • spectralEnsembleMatrix (chainPauliFin K) x :=
        spectralEnsembleMatrix_smul (chainPauliFin K) 2 x
      refine ⟨heb_x.orth, fun j => ?_, heb_x.complete⟩
      dsimp only [e_x]
      rw [hsmul, Matrix.smul_mulVec, heb_x.eigen j, smul_smul]
      congr 1; push_cast; ring
    have hinj_2x : Function.Injective (fun j => 2 * hHx.eigenvalues j) :=
      fun a b h => hinj (mul_left_cancel₀ two_ne_zero h)
    have hev1 := pauliTerminalSlopePolynomial_eval_ortho k c x heb_x hinj
    have hev2 := pauliTerminalSlopePolynomial_eval_ortho k c (fun i => 2 * x i) heb_2x hinj_2x
    dsimp only [lhs, rhs, p]
    have hx2_cast : (fun i : Idx => (2 : ℂ) * (x i : ℂ)) = fun i : Idx => ((2 * x i : ℝ) : ℂ) := by
      funext i; push_cast; rfl
    rw [hx2_cast, hev2, hev1, ← mul_assoc]
    congr 1
    have hvand_scale : (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a,
        (((2 * hHx.eigenvalues a : ℝ) : ℂ) - ((2 * hHx.eigenvalues b : ℝ) : ℂ))) =
        (2 : ℂ) ^ (D * (D - 1)) *
          ∏ a : Fin D, ∏ b ∈ Finset.univ.erase a,
            ((hHx.eigenvalues a : ℂ) - (hHx.eigenvalues b : ℂ)) := by
      have hinner (a : Fin D) : (∏ b ∈ Finset.univ.erase a,
          (((2 * hHx.eigenvalues a : ℝ) : ℂ) - ((2 * hHx.eigenvalues b : ℝ) : ℂ))) =
          (2 : ℂ) ^ (D - 1) * ∏ b ∈ Finset.univ.erase a,
            ((hHx.eigenvalues a : ℂ) - (hHx.eigenvalues b : ℂ)) := by
        have hsub (b : Fin D) : ((2 * hHx.eigenvalues a : ℝ) : ℂ) - ((2 * hHx.eigenvalues b : ℝ) : ℂ) =
            (2 : ℂ) * ((hHx.eigenvalues a : ℂ) - (hHx.eigenvalues b : ℂ)) := by push_cast; ring
        simp_rw [hsub]
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        congr 2
        simp [D]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm (D - 1) D]
    rw [hvand_scale, mul_pow, ← pow_mul, mul_comm (D * (D - 1)) D.factorial]
  exact fun x => (isClosed_eq hlhs_cont hrhs_cont).closure_subset_iff.mpr heq_on_simple (hdense_simple x)

private theorem one_le_pauliTerminalSlopePolynomial_lexHead (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ)
    (hbal : SpectralCharacterBalanced c) (hc : c ≠ 0) :
    1 ≤ ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c)‖ := by
  obtain ⟨g, hg⟩ := pauliTerminalSlopePolynomial_integral k c
  obtain ⟨a, ha⟩ := lexHeadCoefficient_is_coeff (pauliTerminalSlopePolynomial k c)
  have he : GaussianInt.toComplex (g.coeff a) =
      lexHeadCoefficient (pauliTerminalSlopePolynomial k c) := by
    rw [← ha, ← hg, MvPolynomial.coeff_map]
  have hn := lexHeadCoefficient_ne_zero _ (pauliTerminalSlopePolynomial_ne_zero k c hbal hc)
  rw [← he] at hn ⊢
  exact one_le_gaussianInt_norm _ hn

/-- Gaussian-integer terminal-slope symmetric-orbit polynomial and sublevel law:
1. For every `k : ℕ` (`K = k + 3`, `D = 2 ^ K`) and balanced nonzero `c : Fin D → ℤ`,
   `pauliTerminalSlopePolynomial k c` has Gaussian-integer coefficients, is nonzero, has exact total
   degree `D! * (D * (D - 1))`, and satisfies `1 ≤ ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c)‖`.
2. At every `x` where `spectralEnsembleMatrix (chainPauliFin K) x` has orthonormal eigenbasis
   `(e, E)` with injective `E`,
   `‖eval x (pauliTerminalSlopePolynomial k c)‖ = (∏_a ∏_{b ≠ a} |E a - E b|) ^ D! * ∏_{σ ∈ S_D} |∑_i c_i * Re⟨e (σ i), terminalZ k *ᵥ e (σ i)⟩|`.
3. For every finite set `S` of balanced nonzero modes `c : Fin D → ℤ`, `r ∈ (0, 1]`, and `R ≥ 0`,
   the standard Gaussian probability that all `|E_i(x)| ≤ R`, `E(x)` is simple, and some `c ∈ S` and
   `σ ∈ S_D` satisfy
   `|∑_i c_i s_{σ(i)}(x)| * (2 * R) ^ (D! * (D * (D - 1))) * (∑_i |c_i|) ^ (D! - 1) < r ^ (D! * (D * (D - 1)))`
   is at most `S.card * ENNReal.ofReal (2 * (D! * (D * (D - 1))) * r)`. -/
theorem gaussian_pauli_terminal_slope_resultant_sublevel :
    (∀ (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ),
      SpectralCharacterBalanced c → c ≠ 0 →
        let D : ℕ := 2 ^ (k + 3)
        pauliTerminalSlopePolynomial k c ∈ (MvPolynomial.map GaussianInt.toComplex).range ∧
        pauliTerminalSlopePolynomial k c ≠ 0 ∧
        (pauliTerminalSlopePolynomial k c).totalDegree = D.factorial * (D * (D - 1)) ∧
        1 ≤ ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c)‖) ∧
    (∀ (k : ℕ) (c : Fin (2 ^ (k + 3)) → ℤ)
      (x : Fin (Fintype.card (ChainLabel (k + 3))) → ℝ)
      {e : Fin (2 ^ (k + 3)) → Fin (2 ^ (k + 3)) → ℂ}
      {E : Fin (2 ^ (k + 3)) → ℝ},
      IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin (k + 3)) x) e E →
      Function.Injective E →
      let D : ℕ := 2 ^ (k + 3)
      let s_diag := fun j : Fin D =>
        (finiteComplexInner (e j) (BoundaryField.terminalZ k *ᵥ e j)).re
      ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTerminalSlopePolynomial k c)‖ =
        (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, |E a - E b|) ^ D.factorial *
          ∏ σ : Equiv.Perm (Fin D), |∑ i : Fin D, (c i : ℝ) * s_diag (σ i)|) ∧
    (∀ (k : ℕ) (S : Finset (Fin (2 ^ (k + 3)) → ℤ)),
      (∀ c ∈ S, SpectralCharacterBalanced c ∧ c ≠ 0) →
      ∀ {r R : ℝ}, 0 < r → r ≤ 1 → 0 ≤ R →
      let D : ℕ := 2 ^ (k + 3)
      let deg : ℕ := D.factorial * (D * (D - 1))
      let μ := Measure.pi fun _ : Fin (Fintype.card (ChainLabel (k + 3))) => gaussianReal 0 1
      μ {x |
          let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian (k + 3)) x
          let E := hH.eigenvalues
          let e := fun j m => (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) m j
          let s_diag := fun j : Fin D =>
            (finiteComplexInner (e j) (BoundaryField.terminalZ k *ᵥ e j)).re
          (∀ i, |E i| ≤ R) ∧ Function.Injective E ∧
          ∃ c ∈ S, ∃ σ : Equiv.Perm (Fin D),
            |∑ i : Fin D, (c i : ℝ) * s_diag (σ i)| *
              ((2 * R) ^ deg * (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1)) < r ^ deg} ≤
        S.card * ENNReal.ofReal (2 * ((deg : ℕ) : ℝ) * r)) := by
  refine ⟨fun k c hbal hc => ⟨pauliTerminalSlopePolynomial_integral k c,
    pauliTerminalSlopePolynomial_ne_zero k c hbal hc,
    pauliTerminalSlopePolynomial_totalDegree k c hbal hc,
    one_le_pauliTerminalSlopePolynomial_lexHead k c hbal hc⟩, ?_, ?_⟩
  · intro k c x e E heb hinj D s_diag
    rw [pauliTerminalSlopePolynomial_eval_ortho k c x heb hinj, norm_mul, norm_pow]
    congr 1
    · congr 1
      rw [norm_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [norm_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_prod]
      refine Finset.prod_congr rfl fun σ _ => ?_
      have hterm_real : (∑ i : Fin D, (c i : ℂ) *
          finiteComplexInner (e (σ i)) (BoundaryField.terminalZ k *ᵥ e (σ i))) =
          ((∑ i : Fin D, (c i : ℝ) * s_diag (σ i) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have him := hermitian_inner_self_im_zero (terminalZ_isHermitian k) (e (σ i))
        exact Complex.ext rfl him
      rw [hterm_real, Complex.norm_real, Real.norm_eq_abs]
  · intro k S hS r R hr hr1 hR D deg μ
    let bad_c (c : Fin D → ℤ) : Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
      {x | ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTerminalSlopePolynomial k c)‖ <
        ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c)‖ *
          r ^ (pauliTerminalSlopePolynomial k c).totalDegree}
    have hsub : {x |
        let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian (k + 3)) x
        let E := hH.eigenvalues
        let e := fun j m => (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) m j
        let s_diag := fun j : Fin D =>
          (finiteComplexInner (e j) (BoundaryField.terminalZ k *ᵥ e j)).re
        (∀ i, |E i| ≤ R) ∧ Function.Injective E ∧
        ∃ c ∈ S, ∃ σ : Equiv.Perm (Fin D),
          |∑ i : Fin D, (c i : ℝ) * s_diag (σ i)| *
            ((2 * R) ^ deg * (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1)) < r ^ deg} ⊆
        ⋃ c ∈ S, bad_c c := by
      rintro x ⟨hE_le, hinj, c, hcS, σ, hsmall⟩
      obtain ⟨hbal, hc_ne⟩ := hS c hcS
      refine mem_iUnion₂.mpr ⟨c, hcS, ?_⟩
      dsimp only [bad_c, mem_setOf_eq]
      let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian (k + 3)) x
      let e := fun j m => (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) m j
      have heb : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin (k + 3)) x)
          e hH.eigenvalues :=
        isOrthoEigenBasis_hermitian (spectralEnsembleMatrix (chainPauliFin (k + 3)) x) hH
      let s_diag := fun j : Fin D =>
        (finiteComplexInner (e j) (BoundaryField.terminalZ k *ᵥ e j)).re
      have hs_bound (j : Fin D) : |s_diag j| ≤ 1 := by
        have hv1 : finiteComplexInner (e j) (e j) = 1 := by
          simpa using heb.orth j j
        exact abs_terminalZ_expectation_le_one k hv1
      have hvand_le : (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, |hH.eigenvalues a - hH.eigenvalues b|) ^
          D.factorial ≤ (2 * R) ^ deg := by
        have hinner (a : Fin D) :
            (∏ b ∈ Finset.univ.erase a, |hH.eigenvalues a - hH.eigenvalues b|) ≤
              (2 * R) ^ (D - 1) := by
          calc (∏ b ∈ Finset.univ.erase a, |hH.eigenvalues a - hH.eigenvalues b|)
              ≤ ∏ _b ∈ Finset.univ.erase a, (2 * R) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun b _ =>
                  (abs_sub _ _).trans (by linarith only [hE_le a, hE_le b])
            _ = (2 * R) ^ (D - 1) := by simp [D]
        have houter : (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a,
            |hH.eigenvalues a - hH.eigenvalues b|) ≤ (2 * R) ^ (D * (D - 1)) := by
          refine (Finset.prod_le_prod (fun a _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
            fun a _ => hinner a).trans_eq ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (D - 1) D]
        refine (pow_le_pow_left₀ (Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          houter D.factorial).trans_eq ?_
        rw [← pow_mul, mul_comm (D * (D - 1)) D.factorial]
      have hperm_le : (∏ τ : Equiv.Perm (Fin D), |∑ i : Fin D, (c i : ℝ) * s_diag (τ i)|) ≤
          |∑ i : Fin D, (c i : ℝ) * s_diag (σ i)| *
            (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1) := by
        let F_perm (τ : Equiv.Perm (Fin D)) := |∑ i : Fin D, (c i : ℝ) * s_diag (τ i)|
        have hF_le (τ : Equiv.Perm (Fin D)) : F_perm τ ≤ ∑ i : Fin D, |(c i : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hs_bound (τ i))
        have herase : (∏ τ ∈ Finset.univ.erase σ, F_perm τ) ≤
            (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1) := by
          refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun τ _ => hF_le τ).trans_eq ?_
          simp [Fintype.card_perm, D]
        rw [← Finset.mul_prod_erase Finset.univ F_perm (Finset.mem_univ σ)]
        exact mul_le_mul_of_nonneg_left herase (abs_nonneg _)
      have hdeg_eq := pauliTerminalSlopePolynomial_totalDegree k c hbal hc_ne
      have hlex_ge := one_le_pauliTerminalSlopePolynomial_lexHead k c hbal hc_ne
      have heval_norm : ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTerminalSlopePolynomial k c)‖ =
          (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, |hH.eigenvalues a - hH.eigenvalues b|) ^ D.factorial *
            ∏ τ : Equiv.Perm (Fin D), |∑ i : Fin D, (c i : ℝ) * s_diag (τ i)| := by
        rw [pauliTerminalSlopePolynomial_eval_ortho k c x heb hinj, norm_mul, norm_pow]
        congr 1
        · congr 1
          rw [norm_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun b _ => ?_
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_prod]
          refine Finset.prod_congr rfl fun τ _ => ?_
          have htr_eq : (∑ i : Fin D, (c i : ℂ) *
              finiteComplexInner (e (τ i)) (BoundaryField.terminalZ k *ᵥ e (τ i))) =
              ((∑ i : Fin D, (c i : ℝ) * s_diag (τ i) : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            exact Complex.ext rfl (hermitian_inner_self_im_zero (terminalZ_isHermitian k) (e (τ i)))
          rw [htr_eq, Complex.norm_real, Real.norm_eq_abs]
      rw [heval_norm, hdeg_eq]
      have hprod_bound :
          (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, |hH.eigenvalues a - hH.eigenvalues b|) ^ D.factorial *
            (∏ τ : Equiv.Perm (Fin D), |∑ i : Fin D, (c i : ℝ) * s_diag (τ i)|) ≤
          |∑ i : Fin D, (c i : ℝ) * s_diag (σ i)| *
            ((2 * R) ^ deg * (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1)) := by
        have hm := mul_le_mul hvand_le hperm_le
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        linarith only [hm, show (2 * R) ^ deg * (|∑ i : Fin D, (c i : ℝ) * s_diag (σ i)| *
          (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1)) =
          |∑ i : Fin D, (c i : ℝ) * s_diag (σ i)| *
            ((2 * R) ^ deg * (∑ i : Fin D, |(c i : ℝ)|) ^ (D.factorial - 1)) by ring]
      exact (hprod_bound.trans_lt hsmall).trans_le
        (le_mul_of_one_le_left (pow_nonneg hr.le _) hlex_ge)
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le S bad_c).trans ?_)
    have hterm (c : Fin D → ℤ) (hcS : c ∈ S) :
        μ (bad_c c) ≤ ENNReal.ofReal (2 * ((deg : ℕ) : ℝ) * r) := by
      obtain ⟨hbal, hc_ne⟩ := hS c hcS
      have hmv := gaussian_mvPolynomial_sublevel (pauliTerminalSlopePolynomial k c)
        (pauliTerminalSlopePolynomial_ne_zero k c hbal hc_ne) hr hr1
      have hdeg := pauliTerminalSlopePolynomial_totalDegree k c hbal hc_ne
      dsimp only at hdeg
      exact hmv.trans_eq (by dsimp only [deg, D]; rw [hdeg])
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp

/-! ## Section 5: Closed-Form `Nat.find`-Free Exterior Threshold and Doubly-Exponential First Wait -/

/-- Closed-form disorder box radius `R_0(k) = 2 ^ (k + 3)`. -/
def extBoxRadius (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 3)

/-- Closed-form Hamiltonian operator-norm cap on the `R_0(k)` Pauli cube. -/
def extSpecCap (k : ℕ) : ℝ := ((12 * (k + 3) - 9 : ℕ) : ℝ) * extBoxRadius k

/-- Degree `D * (D - 1)` of the ordered Vandermonde discriminant for `D = 2 ^ (k + 3)`. -/
def extGapDeg (k : ℕ) : ℕ := 2 ^ (k + 3) * (2 ^ (k + 3) - 1)

/-- Discriminant sublevel parameter `r_gap(k)` allocating `(1 / 3) * (1 / 2) ^ D` tail budget. -/
def extGapParam (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) / (6 * (extGapDeg k : ℝ))

/-- Half-minimum eigenvalue gap floor `γ_min(k)` certified outside the discriminant sublevel. -/
def extMinGap (k : ℕ) : ℝ :=
  extGapParam k ^ (extGapDeg k / 2) /
    (2 * (2 * extSpecCap k) ^ (2 ^ (k + 3) * 2 ^ (k + 3)))

/-- Per-coordinate Fejér frequency cutoff `M(k) = 204800 * 2 ^ (k + 3)`. -/
def extFejerCutoff (k : ℕ) : ℕ := 204800 * 2 ^ (k + 3)

/-- Upper bound `(2M + 1) ^ (D - 1)` on the number of nonzero Fejér torus modes. -/
def extModeBound (k : ℕ) : ℕ := (2 * extFejerCutoff k + 1) ^ (2 ^ (k + 3) - 1)

/-- Degree `D! * D * (D - 1)` of `pauliTerminalSlopePolynomial k c`. -/
def extSlopeDeg (k : ℕ) : ℕ := (2 ^ (k + 3)).factorial * extGapDeg k

/-- Terminal-slope sublevel parameter `r_slp(k)` allocating `(1 / 3) * (1 / 2) ^ D` tail budget. -/
def extSlopeParam (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) / (6 * (extModeBound k : ℝ) * (extSlopeDeg k : ℝ))

/-- Terminal phase-slope lower floor `m_min(k)` certified on every good micro-interval. -/
def extMinSlope (k : ℕ) : ℝ :=
  extSlopeParam k ^ extSlopeDeg k /
    (2 * (2 * extSpecCap k) ^ extSlopeDeg k *
      (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ ((2 ^ (k + 3)).factorial - 1))

/-- Terminal phase-curvature cap `κ_cap(k) = 4 * D * M / γ_min(k)`. -/
def extCurvCap (k : ℕ) : ℝ :=
  4 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) / extMinGap k

/-- Per-factor operator-norm cap `(2 * R_spec(k) + 1) / γ_min(k)` for Lagrange projectors. -/
def extLagrangeFac (k : ℕ) : ℝ := (2 * extSpecCap k + 1) / extMinGap k

/-- Number of uniform micro-intervals partitioning `[-R_0(k), R_0(k)]`. -/
def extMicroGridCount (k : ℕ) : ℕ :=
  Nat.ceil (extBoxRadius k * max (6 / extMinGap k)
    (max (2 * extCurvCap k / extMinSlope k)
      (3840 * ((2 ^ (k + 3) : ℕ) : ℝ) ^ 2 * extSpecCap k *
        extLagrangeFac k ^ (2 ^ (k + 3)) / extMinGap k ^ 2))) + 1

/-- Nonstationary-phase oscillatory error budget `(1 / 2) * (1 / 4) ^ D`. -/
def extOscBudget (k : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (k + 3) : ℕ)

/-- Explicit closed-form `Nat.find`-free exterior observation threshold `T_eff(k)` built purely from
elementary arithmetic operations on `k : ℕ` (powers, factorials, `Nat.ceil`, and `√2`). -/
def explicitExteriorThreshold (k : ℕ) : ℝ :=
  max 1 (((extMicroGridCount k : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (k + 3) : ℕ) *
    (2 + Real.sqrt 2 * extCurvCap k / extMinSlope k)) / (extMinSlope k * extOscBudget k))

private theorem norm_listProd_sub_le {α : Type*} {R_mat : Type*} [NormedRing R_mat] [NormOneClass R_mat]
    (A B : α → R_mat) {M δ : ℝ} (hM1 : 1 ≤ M) (hδ0 : 0 ≤ δ) (l : List α)
    (hA : ∀ k ∈ l, ‖A k‖ ≤ M) (hB : ∀ k ∈ l, ‖B k‖ ≤ M)
    (hdiff : ∀ k ∈ l, ‖A k - B k‖ ≤ δ) :
    ‖(l.map A).prod‖ ≤ M ^ l.length ∧
      ‖(l.map A).prod - (l.map B).prod‖ ≤ (l.length : ℝ) * M ^ l.length * δ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, norm_one, le_rfl,
      sub_self, norm_zero, Nat.cast_zero, zero_mul, and_self]
  | cons k t ih =>
    have hk_mem : k ∈ k :: t := List.mem_cons_self
    obtain ⟨hPA, hPdiff⟩ := ih (fun m hm => hA m (List.mem_cons_of_mem k hm))
      (fun m hm => hB m (List.mem_cons_of_mem k hm))
      (fun m hm => hdiff m (List.mem_cons_of_mem k hm))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hA k hk_mem) hPA (norm_nonneg _) (zero_le_one.trans hM1))
    · have hsplit : A k * (t.map A).prod - B k * (t.map B).prod =
          (A k - B k) * (t.map A).prod + B k * ((t.map A).prod - (t.map B).prod) := by noncomm_ring
      rw [hsplit]
      have h1 : ‖(A k - B k) * (t.map A).prod‖ ≤ M ^ (t.length + 1) * δ := by
        calc ‖(A k - B k) * (t.map A).prod‖
            ≤ ‖A k - B k‖ * ‖(t.map A).prod‖ := norm_mul_le _ _
          _ ≤ δ * M ^ t.length := mul_le_mul (hdiff k hk_mem) hPA (norm_nonneg _) hδ0
          _ = 1 * (M ^ t.length * δ) := by ring
          _ ≤ M * (M ^ t.length * δ) :=
              mul_le_mul_of_nonneg_right hM1 (mul_nonneg (pow_nonneg (zero_le_one.trans hM1) _) hδ0)
          _ = M ^ (t.length + 1) * δ := by rw [pow_succ']; ring
      have h2 : ‖B k * ((t.map A).prod - (t.map B).prod)‖ ≤
          (t.length : ℝ) * M ^ (t.length + 1) * δ := by
        calc ‖B k * ((t.map A).prod - (t.map B).prod)‖
            ≤ ‖B k‖ * ‖(t.map A).prod - (t.map B).prod‖ := norm_mul_le _ _
          _ ≤ M * ((t.length : ℝ) * M ^ t.length * δ) :=
              mul_le_mul (hB k hk_mem) hPdiff (norm_nonneg _) (zero_le_one.trans hM1)
          _ = (t.length : ℝ) * M ^ (t.length + 1) * δ := by rw [pow_succ']; ring
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      push_cast; ring

private theorem norm_physicalPacket_lipschitz_affine {K : ℕ}
    (H₀ Z : Reg K) (hZ_norm : ‖Z‖ ≤ 1)
    {y c R_spec γ : ℝ} (hR1 : 1 ≤ R_spec) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hHy : ‖H₀ + (y : ℂ) • Z‖ ≤ R_spec) (hHc : ‖H₀ + (c : ℂ) • Z‖ ≤ R_spec)
    {Ey Ec : (Fin K → Bool) → ℝ}
    (hEy_le : ∀ i, |Ey i| ≤ R_spec) (hEc_le : ∀ i, |Ec i| ≤ R_spec)
    (hgap_y : ∀ i j, i ≠ j → γ ≤ |Ey i - Ey j|)
    (hgap_c : ∀ i j, i ≠ j → γ ≤ |Ec i - Ec j|)
    (hE_lip : ∀ i, |Ey i - Ec i| ≤ |y - c|)
    (r : Fin K → Bool) (u : UnitAddTorus {i : Fin K → Bool // i ≠ r}) :
    let D : ℕ := 2 ^ K
    let M_fac := (2 * R_spec + 1) / γ
    ‖physicalPacket (H₀ + (y : ℂ) • Z) Ey r u - physicalPacket (H₀ + (c : ℂ) • Z) Ec r u‖ ≤
      (D : ℝ) * ((D : ℝ) * M_fac ^ D * ((6 * R_spec / γ ^ 2) * |y - c|)) := by
  classical
  intro D M_fac
  let Hy := H₀ + (y : ℂ) • Z
  let Hc := H₀ + (c : ℂ) • Z
  have hM1 : 1 ≤ M_fac := by
    dsimp only [M_fac]
    rw [one_le_div hγ0]
    linarith only [hR1, hγ1]
  let δ := (6 * R_spec / γ ^ 2) * |y - c|
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hproj_diff (j : Fin K → Bool) :
      ‖lagrangeSpectralProjector Ey j Hy - lagrangeSpectralProjector Ec j Hc‖ ≤
        (D : ℝ) * M_fac ^ D * δ := by
    let l := (Finset.univ.erase j).toList
    have hl_mem {k_idx : Fin K → Bool} (hk : k_idx ∈ l) : k_idx ≠ j :=
      mem_erase_toList.mp hk
    have hfac_norm (H_m : Reg K) (hHm : ‖H_m‖ ≤ R_spec) (Em : (Fin K → Bool) → ℝ)
        (hEm : ∀ i, |Em i| ≤ R_spec) (hgap : ∀ a b, a ≠ b → γ ≤ |Em a - Em b|)
        (k_idx : Fin K → Bool) (hk : k_idx ∈ l) :
        ‖lagrangeFactor Em j H_m k_idx‖ ≤ M_fac := by
      unfold lagrangeFactor
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hnum : ‖H_m - (Em k_idx : ℂ) • (1 : Reg K)‖ ≤ 2 * R_spec + 1 := by
        have h1 : ‖(1 : Reg K)‖ ≤ 1 := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]
          simp
        have h2 : ‖(Em k_idx : ℂ) • (1 : Reg K)‖ ≤ R_spec := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hEm k_idx)
        exact (norm_sub_le _ _).trans (by linarith only [hHm, h2])
      have hden : γ ≤ |Em j - Em k_idx| := hgap j k_idx (hl_mem hk).symm
      dsimp only [M_fac]
      calc (|Em j - Em k_idx|)⁻¹ * ‖H_m - (Em k_idx : ℂ) • (1 : Reg K)‖
          ≤ (|Em j - Em k_idx|)⁻¹ * (2 * R_spec + 1) :=
            mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (abs_nonneg _))
        _ = (2 * R_spec + 1) / |Em j - Em k_idx| := by ring
        _ ≤ (2 * R_spec + 1) / γ :=
            div_le_div_of_nonneg_left (by positivity) hγ0 hden
    have hfac_diff (k_idx : Fin K → Bool) (hk : k_idx ∈ l) :
        ‖lagrangeFactor Ey j Hy k_idx - lagrangeFactor Ec j Hc k_idx‖ ≤ δ := by
      have hj_ne : j ≠ k_idx := (hl_mem hk).symm
      let uy : ℂ := (Ey j - Ey k_idx : ℝ)
      let uc : ℂ := (Ec j - Ec k_idx : ℝ)
      let Ny : Reg K := Hy - (Ey k_idx : ℂ) • (1 : Reg K)
      let Nc : Reg K := Hc - (Ec k_idx : ℂ) • (1 : Reg K)
      have huy : γ ≤ ‖uy‖ := by
        dsimp only [uy]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hgap_y j k_idx hj_ne
      have huc : γ ≤ ‖uc‖ := by
        dsimp only [uc]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hgap_c j k_idx hj_ne
      have huy_ne : uy ≠ 0 := norm_pos_iff.mp (hγ0.trans_le huy)
      have huc_ne : uc ≠ 0 := norm_pos_iff.mp (hγ0.trans_le huc)
      have hident : uy⁻¹ • Ny - uc⁻¹ • Nc =
          uy⁻¹ • (Ny - Nc) + ((uc - uy) / (uy * uc)) • Nc := by
        have hsc : (uc - uy) / (uy * uc) = uy⁻¹ - uc⁻¹ := by field_simp [huy_ne, huc_ne]
        rw [hsc, sub_smul uy⁻¹ uc⁻¹ Nc, smul_sub uy⁻¹ Ny Nc]
        abel
      have h1_norm : ‖(1 : Reg K)‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        simp
      have hNdiff : ‖Ny - Nc‖ ≤ 2 * |y - c| := by
        have hsub : Ny - Nc = ((y - c : ℝ) : ℂ) • Z - ((Ey k_idx - Ec k_idx : ℝ) : ℂ) • (1 : Reg K) := by
          dsimp only [Ny, Nc, Hy, Hc]
          push_cast; rw [sub_smul, sub_smul]; abel
        rw [hsub]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have hz1 : |y - c| * ‖Z‖ ≤ |y - c| := mul_le_of_le_one_right (abs_nonneg _) hZ_norm
        have he1 : |Ey k_idx - Ec k_idx| * ‖(1 : Reg K)‖ ≤ |y - c| :=
          (mul_le_of_le_one_right (abs_nonneg _) h1_norm).trans (hE_lip k_idx)
        linarith only [hz1, he1]
      have hNc_le : ‖Nc‖ ≤ 2 * R_spec := by
        dsimp only [Nc]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have he1 : |Ec k_idx| * ‖(1 : Reg K)‖ ≤ R_spec :=
          (mul_le_of_le_one_right (abs_nonneg _) h1_norm).trans (hEc_le k_idx)
        linarith only [hHc, he1]
      have hudiff : ‖uc - uy‖ ≤ 2 * |y - c| := by
        have hucy : uc - uy = (((Ec j - Ey j) - (Ec k_idx - Ey k_idx) : ℝ) : ℂ) := by
          dsimp only [uc, uy]; push_cast; ring
        rw [hucy, Complex.norm_real, Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_sub_comm (Ec j), abs_sub_comm (Ec k_idx)]
        linarith only [hE_lip j, hE_lip k_idx]
      change ‖uy⁻¹ • Ny - uc⁻¹ • Nc‖ ≤ δ
      rw [hident]
      have ht1' : ‖uy⁻¹ • (Ny - Nc)‖ ≤ (2 * R_spec / γ ^ 2) * |y - c| := by
        rw [norm_smul, norm_inv]
        have hi1 : ‖uy‖⁻¹ ≤ R_spec / γ ^ 2 := by
          calc ‖uy‖⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ0 huy
            _ = 1 / γ := (one_div γ).symm
            _ ≤ R_spec / γ ^ 2 := by
                rw [div_le_div_iff₀ hγ0 (sq_pos_of_pos hγ0)]
                nlinarith only [hR1, hγ0, hγ1]
        calc ‖uy‖⁻¹ * ‖Ny - Nc‖ ≤ (R_spec / γ ^ 2) * (2 * |y - c|) :=
              mul_le_mul hi1 hNdiff (norm_nonneg _) (by positivity)
          _ = (2 * R_spec / γ ^ 2) * |y - c| := by ring
      have ht2' : ‖((uc - uy) / (uy * uc)) • Nc‖ ≤ (4 * R_spec / γ ^ 2) * |y - c| := by
        rw [norm_smul, norm_div, norm_mul]
        have hden2 : γ ^ 2 ≤ ‖uy‖ * ‖uc‖ := by
          calc γ ^ 2 = γ * γ := sq γ
            _ ≤ ‖uy‖ * ‖uc‖ := mul_le_mul huy huc hγ0.le (hγ0.le.trans huy)
        have hdiv : ‖uc - uy‖ / (‖uy‖ * ‖uc‖) ≤ (2 * |y - c|) / γ ^ 2 :=
          (div_le_div_of_nonneg_right hudiff (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hγ0) hden2)
        calc (‖uc - uy‖ / (‖uy‖ * ‖uc‖)) * ‖Nc‖
            ≤ ((2 * |y - c|) / γ ^ 2) * (2 * R_spec) :=
              mul_le_mul hdiv hNc_le (norm_nonneg _) (by positivity)
          _ = (4 * R_spec / γ ^ 2) * |y - c| := by ring
      exact (norm_add_le _ _).trans ((add_le_add ht1' ht2').trans_eq (by dsimp only [δ]; ring))
    obtain ⟨_, hlist_diff⟩ := norm_listProd_sub_le
      (lagrangeFactor Ey j Hy) (lagrangeFactor Ec j Hc) hM1 hδ0 l
      (hfac_norm Hy hHy Ey hEy_le hgap_y) (hfac_norm Hc hHc Ec hEc_le hgap_c) hfac_diff
    have hl_len : l.length ≤ D := by
      dsimp only [l]
      rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact Nat.sub_le D 1
    unfold lagrangeSpectralProjector
    refine hlist_diff.trans ?_
    have hl_cast : (l.length : ℝ) ≤ (D : ℝ) := by exact_mod_cast hl_len
    have hpow_le : M_fac ^ l.length ≤ M_fac ^ D := pow_le_pow_right₀ hM1 hl_len
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hl_cast hpow_le (pow_nonneg (zero_le_one.trans hM1) _) (Nat.cast_nonneg D)) hδ0
  refine (norm_physicalPacket_sub Hy Hc Ey Ec r u).trans ?_
  refine (Finset.sum_le_sum fun j _ => hproj_diff j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]

/-- Bootstrap gap stability and eigenvalue `1`-Lipschitz continuity across a compact interval `[a, b]`
from a single point `c ∈ [a, b]` with minimum gap `≥ 2 * γ` whenever `b - a ≤ γ / 3`. -/
private theorem bootstrap_gap_and_lipschitz_on_Icc {K : ℕ}
    (H₀ Z : Reg K) (hH₀ : H₀.IsHermitian) (hZ : Z.IsHermitian) (hZ_sq : Z * Z = 1)
    (hH : ∀ y : ℝ, (H₀ + (y : ℂ) • Z).IsHermitian)
    {a b c γ : ℝ} (hc_mem : c ∈ Icc a b) (hγ : 0 < γ) (hlen : b - a ≤ γ / 3)
    (hgap_c : ∀ i j : Fin (Fintype.card (Fin K → Bool)), i ≠ j →
      2 * γ ≤ |BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) c i -
        BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) c j|) :
    let F := fun y => BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y
    ∀ y ∈ Icc a b,
      Function.Injective (hH y).eigenvalues ∧
      (∀ i j, i ≠ j → γ ≤ |F y i - F y j|) ∧
      (∀ i, |F y i - F c i| ≤ |y - c|) := by
  classical
  intro F
  let eqv := Fintype.equivFin (Fin K → Bool)
  have hF_cont (i : Fin (Fintype.card (Fin K → Bool))) : Continuous (fun y => F y i) := by
    have hcH : Continuous (fun s : ℝ => H₀ + (s : ℂ) • Z) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hcG : Continuous (fun s : ℝ => Matrix.reindex eqv eqv (H₀ + (s : ℂ) • Z)) :=
      continuous_pi fun u => continuous_pi fun v =>
        (continuous_apply (eqv.symm v)).comp ((continuous_apply (eqv.symm u)).comp hcH)
    have hh := continuous_sortedTuple_eigenvalues hcG (fun s => (hH s).reindex eqv)
    exact ((continuous_apply i).comp hh).congr fun s =>
      congrFun (sortedTuple_eigenvalues_reindex eqv (hH s)) i
  -- Whenever all gaps exceed `0` on a closed interval `[u, v]`, `|F'_i| ≤ 1` and MVT gives `1`-Lipschitz.
  have hderiv_le_one {z : ℝ} (hinj_z : Function.Injective (hH z).eigenvalues)
      (i : Fin (Fintype.card (Fin K → Bool))) :
      HasDerivAt (fun s => F s i) (deriv (fun s => F s i) z) z ∧
        |deriv (fun s => F s i) z| ≤ 1 := by
    obtain ⟨hana, hd1, _⟩ := affine_sortedFieldLevels_first_and_second_deriv hH₀ hZ hH hinj_z i
    refine ⟨hana.differentiableAt.hasDerivAt, ?_⟩
    rw [hd1]
    let U := (hH z).eigenvectorUnitary
    let V : Reg K := (U : Reg K)ᴴ * Z * (U : Reg K)
    let x := ((Tuple.sort ((hH z).eigenvalues ∘ eqv.symm)).trans eqv.symm) i
    have hU1 : (U : Reg K)ᴴ * (U : Reg K) = 1 := by
      have h := Unitary.coe_star_mul_self U; rwa [Matrix.star_eq_conjTranspose] at h
    have hU2 : (U : Reg K) * (U : Reg K)ᴴ = 1 := mul_eq_one_comm.mp hU1
    have hV_sq : V * V = 1 := by
      dsimp only [V]
      calc (U : Reg K)ᴴ * Z * (U : Reg K) * ((U : Reg K)ᴴ * Z * (U : Reg K))
          = (U : Reg K)ᴴ * Z * ((U : Reg K) * (U : Reg K)ᴴ) * Z * (U : Reg K) := by
            simp only [mul_assoc]
        _ = (U : Reg K)ᴴ * (Z * Z) * (U : Reg K) := by rw [hU2, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hZ_sq, mul_one, hU1]
    have hV_herm : V.IsHermitian := by
      dsimp only [V]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hZ.eq]
      simp only [mul_assoc]
    have hxx_sq : (V x x).re ^ 2 ≤ 1 := by
      have hdiag := congrFun (congrFun hV_sq x) x
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
      have hre := congrArg Complex.re hdiag
      simp only [Complex.one_re, Complex.re_sum] at hre
      have hterm_nn (m : Fin K → Bool) : 0 ≤ (V x m * V m x).re := by
        have hmx : V m x = conj (V x m) := (congrFun (congrFun hV_herm m) x).symm
        rw [hmx, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hsingle := Finset.single_le_sum (fun m _ => hterm_nn m) (Finset.mem_univ x)
      have hxx_im : (V x x).im = 0 := by
        have hxx := congrFun (congrFun hV_herm x) x
        exact Complex.conj_eq_iff_im.mp hxx
      have hxx_re : (V x x * V x x).re = (V x x).re ^ 2 := by
        simp [Complex.mul_re, hxx_im, sq]
      linarith only [hre, hsingle, hxx_re]
    exact abs_le_one_iff_mul_self_le_one.mpr (by linarith only [hxx_sq, sq (V x x).re])
  have hinj_of_gap {z : ℝ} (hg : ∀ i j, i ≠ j → 0 < |F z i - F z j|) :
      Function.Injective (hH z).eigenvalues := by
    have hFinj : Function.Injective (F z) := fun i j hij => by
      by_contra hne
      exact (hg i j hne).ne' (by rw [hij, sub_self, abs_zero])
    rw [← injective_eigenvalues_reindex_iff eqv (hH z), injective_iff_injective_sortedTuple,
      sortedTuple_eigenvalues_reindex eqv (hH z)]
    exact hFinj
  have hmvt_on_simple {u v : ℝ} (huv : u ≤ v)
      (hsim : ∀ z ∈ Icc u v, ∀ i j, i ≠ j → 0 < |F z i - F z j|)
      (i : Fin (Fintype.card (Fin K → Bool))) :
      |F v i - F u i| ≤ v - u := by
    have hdiff : ∀ z ∈ Icc u v,
        HasDerivWithinAt (fun s => F s i) (deriv (fun s => F s i) z) (Icc u v) z :=
      fun z hz => (hderiv_le_one (hinj_of_gap (hsim z hz)) i).1.hasDerivWithinAt
    have hbnd : ∀ z ∈ Icc u v, ‖deriv (fun s => F s i) z‖ ≤ (1 : ℝ) := fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hderiv_le_one (hinj_of_gap (hsim z hz)) i).2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff hbnd (convex_Icc u v) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr huv)] using hmvt
  -- Prove all `y ∈ Icc a b` have gaps `≥ γ`:
  have hgap_all : ∀ y ∈ Icc a b, ∀ i j, i ≠ j → γ ≤ |F y i - F y j| := by
    intro y hy
    by_contra! hbad
    obtain ⟨i₀, j₀, hij₀, hlt_y⟩ := hbad
    let pairs := (Finset.univ : Finset (Fin (Fintype.card (Fin K → Bool)) ×
      Fin (Fintype.card (Fin K → Bool)))).filter fun p => p.1 ≠ p.2
    have hp_mem : (i₀, j₀) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩
    rcases le_total c y with hcy | hyc
    · let BadR : Set ℝ := Icc c y ∩ ⋃ p ∈ pairs, {z | |F z p.1 - F z p.2| ≤ γ}
      have hBadR_closed : IsClosed BadR :=
        isClosed_Icc.inter ( pairs.finite_toSet.isClosed_biUnion fun p _ =>
          isClosed_le (((hF_cont p.1).sub (hF_cont p.2)).abs) continuous_const )
      have hBadR_ne : BadR.Nonempty :=
        ⟨y, ⟨hcy, le_rfl⟩, mem_iUnion₂.mpr ⟨(i₀, j₀), hp_mem, hlt_y.le⟩⟩
      let y₁ := sInf BadR
      have hy₁_mem : y₁ ∈ BadR :=
        hBadR_closed.csInf_mem hBadR_ne (bddBelow_Icc.mono inter_subset_left)
      obtain ⟨p₁, hp₁, hy₁_le⟩ := mem_iUnion₂.mp hy₁_mem.2
      dsimp only [mem_setOf_eq] at hy₁_le
      have hp₁_ne : p₁.1 ≠ p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hc_not : c ∉ BadR := by
        rintro ⟨_, huni⟩
        obtain ⟨p, hp, hle_c⟩ := mem_iUnion₂.mp huni
        dsimp only [mem_setOf_eq] at hle_c
        have h2γ : 2 * γ ≤ |F c p.1 - F c p.2| := hgap_c p.1 p.2 (Finset.mem_filter.mp hp).2
        linarith only [hle_c, h2γ, hγ]
      have hcy₁ : c < y₁ := lt_of_le_of_ne hy₁_mem.1.1 fun heq => hc_not (heq ▸ hy₁_mem)
      have hsim_seg : ∀ z ∈ Icc c y₁, ∀ i j, i ≠ j → 0 < |F z i - F z j| := by
        intro z hz i j hij
        rcases eq_or_lt_of_le hz.2 with hzy₁ | hz_lt
        · rw [hzy₁]
          have hge_γ : γ ≤ |F y₁ i - F y₁ j| := by
            by_contra! hlt1
            have hcont_at : ContinuousAt (fun s => |F s i - F s j|) y₁ :=
              (((hF_cont i).sub (hF_cont j)).abs).continuousAt
            obtain ⟨δ_o, hδ_o, hball⟩ := Metric.mem_nhds_iff.mp
              (hcont_at (gt_mem_nhds hlt1))
            let z_mid := max c (y₁ - δ_o / 2)
            have hz_lt_y₁ : z_mid < y₁ := max_lt hcy₁ (by linarith)
            have hz_in_ball : z_mid ∈ Metric.ball y₁ δ_o := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
              have : y₁ - δ_o / 2 ≤ z_mid := le_max_right _ _
              linarith
            have hlt_mid : |F z_mid i - F z_mid j| < γ := hball hz_in_ball
            have hz_bad : z_mid ∈ BadR := ⟨⟨le_max_left _ _, hz_lt_y₁.le.trans hy₁_mem.1.2⟩,
              mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
                show z_mid ∈ {w | |F w (i, j).1 - F w (i, j).2| ≤ γ} from hlt_mid.le⟩⟩
            exact hz_lt_y₁.not_ge (csInf_le (bddBelow_Icc.mono inter_subset_left) hz_bad)
          exact hγ.trans_le hge_γ
        · have hz_not : z ∉ BadR :=
            fun hzb => hz_lt.not_ge (csInf_le (bddBelow_Icc.mono inter_subset_left) hzb)
          have hgt_γ : γ < |F z i - F z j| := by
            by_contra! hle_z
            exact hz_not ⟨⟨hz.1, hz_lt.le.trans hy₁_mem.1.2⟩,
              mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
                show z ∈ {w | |F w (i, j).1 - F w (i, j).2| ≤ γ} from hle_z⟩⟩
          exact hγ.trans hgt_γ
      have hd1 := hmvt_on_simple hcy₁.le hsim_seg p₁.1
      have hd2 := hmvt_on_simple hcy₁.le hsim_seg p₁.2
      have h2γ : 2 * γ ≤ |F c p₁.1 - F c p₁.2| := hgap_c p₁.1 p₁.2 hp₁_ne
      have htri : |F c p₁.1 - F c p₁.2| ≤
          |F c p₁.1 - F y₁ p₁.1| + (|F y₁ p₁.1 - F y₁ p₁.2| + |F y₁ p₁.2 - F c p₁.2|) :=
        (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
      rw [abs_sub_comm (F c p₁.1) (F y₁ p₁.1)] at htri
      have hy₁_len : y₁ - c ≤ γ / 3 := by
        linarith only [hc_mem.1, hy.2, hy₁_mem.1.2, hlen]
      linarith only [h2γ, htri, hd1, hd2, hy₁_le, hy₁_len, hγ]
    · let BadL : Set ℝ := Icc y c ∩ ⋃ p ∈ pairs, {z | |F z p.1 - F z p.2| ≤ γ}
      have hBadL_closed : IsClosed BadL :=
        isClosed_Icc.inter ( pairs.finite_toSet.isClosed_biUnion fun p _ =>
          isClosed_le (((hF_cont p.1).sub (hF_cont p.2)).abs) continuous_const )
      have hBadL_ne : BadL.Nonempty :=
        ⟨y, ⟨le_rfl, hyc⟩, mem_iUnion₂.mpr ⟨(i₀, j₀), hp_mem, hlt_y.le⟩⟩
      let y₁ := sSup BadL
      have hy₁_mem : y₁ ∈ BadL := hBadL_closed.csSup_mem hBadL_ne (bddAbove_Icc.mono inter_subset_left)
      obtain ⟨p₁, hp₁, hy₁_le⟩ := mem_iUnion₂.mp hy₁_mem.2
      dsimp only [mem_setOf_eq] at hy₁_le
      have hp₁_ne : p₁.1 ≠ p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hc_not : c ∉ BadL := by
        rintro ⟨_, huni⟩
        obtain ⟨p, hp, hle_c⟩ := mem_iUnion₂.mp huni
        dsimp only [mem_setOf_eq] at hle_c
        have h2γ : 2 * γ ≤ |F c p.1 - F c p.2| := hgap_c p.1 p.2 (Finset.mem_filter.mp hp).2
        linarith only [hle_c, h2γ, hγ]
      have hy₁c : y₁ < c := lt_of_le_of_ne hy₁_mem.1.2 fun heq => hc_not (heq ▸ hy₁_mem)
      have hsim_seg : ∀ z ∈ Icc y₁ c, ∀ i j, i ≠ j → 0 < |F z i - F z j| := by
        intro z hz i j hij
        rcases eq_or_lt_of_le hz.1 with hy₁z | hz_gt
        · rw [← hy₁z]
          have hge_γ : γ ≤ |F y₁ i - F y₁ j| := by
            by_contra! hlt1
            have hcont_at : ContinuousAt (fun s => |F s i - F s j|) y₁ :=
              (((hF_cont i).sub (hF_cont j)).abs).continuousAt
            obtain ⟨δ_o, hδ_o, hball⟩ := Metric.mem_nhds_iff.mp
              (hcont_at (gt_mem_nhds hlt1))
            let z_mid := min c (y₁ + δ_o / 2)
            have hz_gt_z : y₁ < z_mid := lt_min hy₁c (by linarith)
            have hz_in_ball : z_mid ∈ Metric.ball y₁ δ_o := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
              have : z_mid ≤ y₁ + δ_o / 2 := min_le_right _ _
              linarith
            have hlt_mid : |F z_mid i - F z_mid j| < γ := hball hz_in_ball
            have hz_bad : z_mid ∈ BadL := ⟨⟨hy₁_mem.1.1.trans hz_gt_z.le, min_le_left _ _⟩,
              mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
                show z_mid ∈ {w | |F w (i, j).1 - F w (i, j).2| ≤ γ} from hlt_mid.le⟩⟩
            exact hz_gt_z.not_ge (le_csSup (bddAbove_Icc.mono inter_subset_left) hz_bad)
          exact hγ.trans_le hge_γ
        · have hz_not : z ∉ BadL := fun hzb =>
            hz_gt.not_ge (le_csSup (bddAbove_Icc.mono inter_subset_left) hzb)
          have hgt_γ : γ < |F z i - F z j| := by
            by_contra! hle_z
            exact hz_not ⟨⟨hy₁_mem.1.1.trans hz_gt.le, hz.2⟩,
              mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
                show z ∈ {w | |F w (i, j).1 - F w (i, j).2| ≤ γ} from hle_z⟩⟩
          exact hγ.trans hgt_γ
      have hd1 := hmvt_on_simple hy₁c.le hsim_seg p₁.1
      have hd2 := hmvt_on_simple hy₁c.le hsim_seg p₁.2
      have h2γ : 2 * γ ≤ |F c p₁.1 - F c p₁.2| := hgap_c p₁.1 p₁.2 hp₁_ne
      have htri : |F c p₁.1 - F c p₁.2| ≤
          |F c p₁.1 - F y₁ p₁.1| + (|F y₁ p₁.1 - F y₁ p₁.2| + |F y₁ p₁.2 - F c p₁.2|) :=
        (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
      rw [abs_sub_comm (F y₁ p₁.2) (F c p₁.2)] at htri
      have hy₁_len : c - y₁ ≤ γ / 3 := by
        linarith only [hy.1, hc_mem.2, hy₁_mem.1.1, hlen]
      linarith only [h2γ, htri, hd1, hd2, hy₁_le, hy₁_len, hγ]
  intro y hy
  refine ⟨hinj_of_gap fun i j hij => hγ.trans_le (hgap_all y hy i j hij), hgap_all y hy, fun i => ?_⟩
  rcases le_total c y with hcy | hyc
  · rw [abs_of_nonneg (sub_nonneg.mpr hcy)]
    exact hmvt_on_simple hcy (fun z hz u v huv =>
      hγ.trans_le (hgap_all z ⟨hc_mem.1.trans hz.1, hz.2.trans hy.2⟩ u v huv)) i
  · rw [abs_sub_comm (F y i), abs_sub_comm y c, abs_of_nonneg (sub_nonneg.mpr hyc)]
    exact hmvt_on_simple hyc (fun z hz u v huv =>
      hγ.trans_le (hgap_all z ⟨hy.1.trans hz.1, hz.2.trans hc_mem.2⟩ u v huv)) i

private theorem abs_second_deriv_ordered_le {K : ℕ}
    (H₀ Z : Reg K) (hH₀ : H₀.IsHermitian) (hZ : Z.IsHermitian) (hZ_sq : Z * Z = 1)
    (hH : ∀ y : ℝ, (H₀ + (y : ℂ) • Z).IsHermitian)
    {y γ : ℝ} (hγ : 0 < γ) (hinj : Function.Injective (hH y).eigenvalues)
    (hgap : ∀ i j, i ≠ j →
      γ ≤ |BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y i -
        BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y j|)
    (j : Fin (Fintype.card (Fin K → Bool))) :
    |deriv (deriv (fun s => BoundaryField.sortedFieldLevels (fun u => (hH u).eigenvalues) s j)) y| ≤
      2 / γ := by
  classical
  obtain ⟨_, _, hd2⟩ := affine_sortedFieldLevels_first_and_second_deriv hH₀ hZ hH hinj j
  rw [hd2, abs_mul, abs_of_pos two_pos]
  let eqv := Fintype.equivFin (Fin K → Bool)
  let p := (Tuple.sort ((hH y).eigenvalues ∘ eqv.symm)).trans eqv.symm
  let U := (hH y).eigenvectorUnitary
  let V : Reg K := (U : Reg K)ᴴ * Z * (U : Reg K)
  let x := p j
  have hU1 : (U : Reg K)ᴴ * (U : Reg K) = 1 := by
    have h := Unitary.coe_star_mul_self U; rwa [Matrix.star_eq_conjTranspose] at h
  have hU2 : (U : Reg K) * (U : Reg K)ᴴ = 1 := mul_eq_one_comm.mp hU1
  have hV_sq : V * V = 1 := by
    dsimp only [V]
    calc (U : Reg K)ᴴ * Z * (U : Reg K) * ((U : Reg K)ᴴ * Z * (U : Reg K))
        = (U : Reg K)ᴴ * Z * ((U : Reg K) * (U : Reg K)ᴴ) * Z * (U : Reg K) := by
          simp only [mul_assoc]
      _ = (U : Reg K)ᴴ * (Z * Z) * (U : Reg K) := by rw [hU2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hZ_sq, mul_one, hU1]
  have hV_herm : V.IsHermitian := by
    dsimp only [V]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hZ.eq]
    simp only [mul_assoc]
  have hsum_V : (∑ m ∈ Finset.univ.erase x, ‖V x m‖ ^ 2) ≤ 1 := by
    have hfull : (∑ m : Fin K → Bool, ‖V x m‖ ^ 2) = 1 := by
      have hdiag := congrFun (congrFun hV_sq x) x
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
      have hre := congrArg Complex.re hdiag
      simp only [Complex.one_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmx : V m x = conj (V x m) := (congrFun (congrFun hV_herm m) x).symm
      rw [hmx, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hfull]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
      fun _ _ _ => sq_nonneg _
  have hgap_raw (m : Fin K → Bool) (hm : m ∈ Finset.univ.erase x) :
      γ ≤ |(hH y).eigenvalues x - (hH y).eigenvalues m| := by
    have hmx : m ≠ x := (Finset.mem_erase.mp hm).1
    have hij_ne : j ≠ p.symm m := fun heq => hmx (by rw [← p.apply_symm_apply m, ← heq])
    have hg := hgap j (p.symm m) hij_ne
    have hFx : BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y j =
        (hH y).eigenvalues x := rfl
    have hFm : BoundaryField.sortedFieldLevels (fun s => (hH s).eigenvalues) y (p.symm m) =
        (hH y).eigenvalues m := by
      dsimp only [BoundaryField.sortedFieldLevels, sortedTuple, p, eqv]
      simp
    rwa [hFx, hFm] at hg
  have hsum_le : |∑ m ∈ Finset.univ.erase x,
      ‖V x m‖ ^ 2 / ((hH y).eigenvalues x - (hH y).eigenvalues m)| ≤ 1 / γ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (m : Fin K → Bool) (hm : m ∈ Finset.univ.erase x) :
        |‖V x m‖ ^ 2 / ((hH y).eigenvalues x - (hH y).eigenvalues m)| ≤ ‖V x m‖ ^ 2 / γ := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hγ (hgap_raw m hm)
    calc (∑ m ∈ Finset.univ.erase x,
          |‖V x m‖ ^ 2 / ((hH y).eigenvalues x - (hH y).eigenvalues m)|)
        ≤ ∑ m ∈ Finset.univ.erase x, ‖V x m‖ ^ 2 / γ := Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.univ.erase x, ‖V x m‖ ^ 2) / γ := (Finset.sum_div _ _ _).symm
      _ ≤ 1 / γ := div_le_div_of_nonneg_right hsum_V hγ.le
  linarith only [mul_le_mul_of_nonneg_left hsum_le two_pos.le,
    show 2 * (1 / γ) = 2 / γ by ring]

/-- Hermitian eigenvalue bound via operator norm on `Reg K`. -/
private theorem abs_hermitian_eigenvalues_le_opNorm {K : ℕ} {H : Reg K} (hH : H.IsHermitian)
    (i : Fin K → Bool) : |hH.eigenvalues i| ≤ ‖H‖ := by
  let e_i : EuclideanSpace ℂ (Fin K → Bool) := hH.eigenvectorBasis i
  have he_norm : ‖e_i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have heig : Matrix.toEuclideanCLM (n := Fin K → Bool) (𝕜 := ℂ) H e_i =
      (hH.eigenvalues i : ℂ) • e_i := by
    have hm := hH.mulVec_eigenvectorBasis i
    have hlp : e_i = WithLp.toLp 2 e_i.ofLp := rfl
    rw [hlp, Matrix.toEuclideanCLM_toLp, hm]
    ext x
    simp [Complex.real_smul, e_i]
  have hle := (Matrix.toEuclideanCLM (n := Fin K → Bool) (𝕜 := ℂ) H).le_opNorm e_i
  rw [Matrix.l2_opNorm_toEuclideanCLM, heig, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    he_norm] at hle
  linarith only [hle]

/-- Gaussian integral bound on a micro-interval `[a, b]` for the `{1 ≤ Ψ}` sublevel of a
nonnegative finite trigonometric majorant `Ψ(y) = c₀ + ∑_{ν ∈ Λ} Re(d_ν exp(i t ξ_ν(y)))` whose
nonconstant phase branches satisfy `m_min ≤ |ξ'_ν|` and `|ξ''_ν| ≤ κ_cap`. -/
private theorem gaussianReal_fejerCell_le {ι : Type*} [DecidableEq ι]
    (Λ : Finset ι) {D N_modes : ℕ} (hcard_Λ : Λ.card ≤ N_modes)
    {a b t_obs T_eff c0 m_min κ_cap : ℝ} (hab : a ≤ b)
    (hT_one : 1 ≤ T_eff) (ht_obs_ge : T_eff ≤ t_obs)
    (hm_min_pos : 0 < m_min) (hκ_nonneg : 0 ≤ κ_cap)
    (hc0_fourth : c0 ≤ (1 / 4 : ℝ) ^ D)
    (d_coef : ι → ℂ) (hd_norm : ∀ ν ∈ Λ, ‖d_coef ν‖ ≤ c0)
    (ξ_phase : ι → ℝ → ℝ)
    (hphase_reg : ∀ ν ∈ Λ, ∃ ξ' ξ'' : ℝ → ℝ,
      (∀ y ∈ Icc a b, HasDerivAt (ξ_phase ν) (ξ' y) y) ∧
      ContinuousOn ξ' (Icc a b) ∧
      (∀ y ∈ Icc a b, HasDerivAt ξ' (ξ'' y) y) ∧
      ContinuousOn ξ'' (Icc a b) ∧
      (∀ y ∈ Icc a b, m_min ≤ |ξ' y|) ∧
      (∀ y ∈ Icc a b, |ξ'' y| ≤ κ_cap))
    (hΨ_nn : ∀ y : ℝ,
      0 ≤ c0 + ∑ ν ∈ Λ, (d_coef ν * Complex.exp (((t_obs * ξ_phase ν y : ℝ) : ℂ) * Complex.I)).re) :
    let Ψ (y : ℝ) : ℝ :=
      c0 + ∑ ν ∈ Λ, (d_coef ν * Complex.exp (((t_obs * ξ_phase ν y : ℝ) : ℂ) * Complex.I)).re
    (gaussianReal 0 1).real (Icc a b ∩ {y | 1 ≤ Ψ y}) ≤
      (1 / 4 : ℝ) ^ D * (gaussianReal 0 1).real (Icc a b) +
        (N_modes : ℝ) * (1 / 4 : ℝ) ^ D *
          ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min)) := by
  classical
  intro Ψ
  let Bcell : Set ℝ := Icc a b ∩ {y | 1 ≤ Ψ y}
  let g_pdf := ProbabilityTheory.gaussianPDFReal 0 1
  have hg_cont : Continuous g_pdf := by
    have hfun : g_pdf = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x; dsimp only [g_pdf]; unfold ProbabilityTheory.gaussianPDFReal; norm_num
    rw [hfun]; fun_prop
  have ht_obs_pos : 0 < t_obs := (zero_lt_one.trans_le hT_one).trans_le ht_obs_ge
  choose ξ'_f ξ''_f hreg_f using fun ν : {ν // ν ∈ Λ} => hphase_reg ν.1 ν.2
  have hξ_cont (ν : ι) (hν : ν ∈ Λ) : ContinuousOn (ξ_phase ν) (Icc a b) :=
    fun y hy => ((hreg_f ⟨ν, hν⟩).1 y hy).continuousAt.continuousWithinAt
  have hΨ_cont : ContinuousOn Ψ (Icc a b) := by
    refine continuousOn_const.add (continuousOn_finsetSum Λ fun ν hν => ?_)
    exact Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          ((hξ_cont ν hν).const_smul t_obs)).mul continuousOn_const)))
  have hB_meas : MeasurableSet Bcell := by
    have hEq : Bcell = (Subtype.val : Icc a b → ℝ) '' {z : Icc a b | 1 ≤ Ψ z.val} := by
      ext y
      simp only [Bcell, mem_inter_iff, mem_setOf_eq, mem_image, Subtype.exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨y, h1, h2, rfl⟩,
        fun ⟨z, hz1, hz2, hzy⟩ => hzy ▸ ⟨hz1, hz2⟩⟩
    have hcl : IsClosed {z : Icc a b | 1 ≤ Ψ z.val} :=
      isClosed_le continuous_const (hΨ_cont.comp_continuous continuous_subtype_val Subtype.prop)
    rw [hEq]
    exact (hcl.isCompact.image continuous_subtype_val).isClosed.measurableSet
  have hB_eq_int : (gaussianReal 0 1).real Bcell = ∫ y in Bcell, g_pdf y := by
    rw [Measure.real, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ hB_meas]
    have hint : IntegrableOn g_pdf Bcell volume :=
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left
    rw [show (ProbabilityTheory.gaussianPDF 0 1 : ℝ → ℝ≥0∞) =
        fun x => ENNReal.ofReal (g_pdf x) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y),
      ENNReal.toReal_ofReal
        (integral_nonneg fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)]
  have hB_le_int : (gaussianReal 0 1).real Bcell ≤ ∫ y in a..b, g_pdf y * Ψ y := by
    rw [hB_eq_int, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    have hgΨ_int : IntegrableOn (fun y => g_pdf y * Ψ y) (Icc a b) volume :=
      (hg_cont.continuousOn.mul hΨ_cont).integrableOn_compact isCompact_Icc
    have h_ind_eq : ∫ y in Bcell, g_pdf y = ∫ y in Icc a b, Bcell.indicator g_pdf y := by
      rw [← MeasureTheory.integral_indicator hB_meas]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        indicator_of_notMem (fun hB : y ∈ Bcell => hy hB.1) g_pdf
    rw [h_ind_eq]
    refine setIntegral_mono_on
      ((hg_cont.continuousOn.integrableOn_compact isCompact_Icc).indicator hB_meas)
      hgΨ_int measurableSet_Icc fun y _hy => ?_
    have hgnn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
    by_cases hyB : y ∈ Bcell
    · rw [indicator_of_mem hyB]; exact le_mul_of_one_le_right hgnn hyB.2
    · rw [indicator_of_notMem hyB]; exact mul_nonneg hgnn (hΨ_nn y)
  let term_ν (ν : ι) (y : ℝ) : ℝ :=
    (d_coef ν * ((g_pdf y : ℂ) * Complex.exp (((t_obs * ξ_phase ν y : ℝ) : ℂ) * Complex.I))).re
  have hterm_cont (ν : ι) (hν : ν ∈ Λ) : ContinuousOn (term_ν ν) (Icc a b) :=
    Complex.reCLM.continuous.comp_continuousOn
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hg_cont.continuousOn).mul
        (Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn
            ((hξ_cont ν hν).const_smul t_obs)).mul continuousOn_const))))
  have hexpand : (∫ y in a..b, g_pdf y * Ψ y) =
      c0 * (gaussianReal 0 1).real (Icc a b) + ∑ ν ∈ Λ, ∫ y in a..b, term_ν ν y := by
    have hcongr (y : ℝ) : g_pdf y * Ψ y = c0 * g_pdf y + ∑ ν ∈ Λ, term_ν ν y := by
      dsimp only [Ψ, term_ν]
      rw [mul_add, mul_comm (g_pdf y) c0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hre : g_pdf y * (d_coef ν * Complex.exp (((t_obs * ξ_phase ν y : ℝ) : ℂ) * Complex.I)).re =
          ((g_pdf y : ℂ) * (d_coef ν * Complex.exp (((t_obs * ξ_phase ν y : ℝ) : ℂ) * Complex.I))).re := by
        simp [Complex.mul_re]
      rw [hre, ← mul_assoc, mul_comm (g_pdf y : ℂ) (d_coef ν), mul_assoc]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add
      ((hg_cont.const_mul c0).intervalIntegrable _ _)
      ((continuousOn_finsetSum Λ hterm_cont).intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const_mul, gaussianPDFReal_intervalIntegral_eq_real hab,
      intervalIntegral.integral_finsetSum fun ν hν =>
        (hterm_cont ν hν).intervalIntegrable_of_Icc hab]
  have hmode_le (ν : ι) (hν : ν ∈ Λ) :
      (∫ y in a..b, term_ν ν y) ≤
        (1 / 4 : ℝ) ^ D * ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min)) := by
    let cfun (y : ℝ) : ℂ :=
      (g_pdf y : ℂ) * Complex.exp (((t_obs * ξ_phase ν y + 0 : ℝ) : ℂ) * Complex.I)
    have hcfun_int : IntervalIntegrable cfun volume a b :=
      (((Complex.continuous_ofReal.comp_continuousOn hg_cont.continuousOn).mul
        (Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn
            (((hξ_cont ν hν).const_smul t_obs).add continuousOn_const)).mul
            continuousOn_const)))).intervalIntegrable_of_Icc hab
    have hre_pull : (∫ y in a..b, term_ν ν y) =
        (d_coef ν * ∫ y in a..b, cfun y).re := by
      have hd_int := hcfun_int.const_mul (d_coef ν)
      have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hd_int
      simp only [Complex.reCLM_apply] at hre_comm
      rw [← intervalIntegral.integral_const_mul, ← hre_comm]
      exact intervalIntegral.integral_congr fun y _ => by simp [term_ν, cfun]
    obtain ⟨hd1, hc1, hd2, hc2, hlo_m, hcu_κ⟩ := hreg_f ⟨ν, hν⟩
    have hosc := norm_gaussianPDF_nonstationary_phase_le_aux (φ := 0) hab
      ht_obs_pos hm_min_pos hκ_nonneg hd1 hc1 hd2 hc2 hlo_m hcu_κ
    have hmono_T : (2 + Real.sqrt 2 * κ_cap / m_min) / (t_obs * m_min) ≤
        (2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (zero_lt_one.trans_le hT_one) hm_min_pos)
        (mul_le_mul_of_nonneg_right ht_obs_ge hm_min_pos.le)
    have hd_le_fourth : ‖d_coef ν‖ ≤ (1 / 4 : ℝ) ^ D :=
      (hd_norm ν hν).trans hc0_fourth
    rw [hre_pull]
    calc (d_coef ν * ∫ y in a..b, cfun y).re
        ≤ ‖d_coef ν * ∫ y in a..b, cfun y‖ := Complex.re_le_norm _
      _ = ‖d_coef ν‖ * ‖∫ y in a..b, cfun y‖ := norm_mul _ _
      _ ≤ (1 / 4 : ℝ) ^ D * ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min)) :=
          mul_le_mul hd_le_fourth (hosc.trans hmono_T) (norm_nonneg _) (by positivity)
  have hsum_modes_le : (∑ ν ∈ Λ, ∫ y in a..b, term_ν ν y) ≤
      (N_modes : ℝ) * (1 / 4 : ℝ) ^ D *
        ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min)) := by
    have hcard_r : (Λ.card : ℝ) ≤ (N_modes : ℝ) := by exact_mod_cast hcard_Λ
    calc (∑ ν ∈ Λ, ∫ y in a..b, term_ν ν y)
        ≤ ∑ _ν ∈ Λ, (1 / 4 : ℝ) ^ D * ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min)) :=
          Finset.sum_le_sum hmode_le
      _ = (Λ.card : ℝ) *
            ((1 / 4 : ℝ) ^ D * ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min))) := by
          simp [nsmul_eq_mul]
      _ ≤ (N_modes : ℝ) * (1 / 4 : ℝ) ^ D *
            ((2 + Real.sqrt 2 * κ_cap / m_min) / (T_eff * m_min)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
  have hc0_part : c0 * (gaussianReal 0 1).real (Icc a b) ≤
      (1 / 4 : ℝ) ^ D * (gaussianReal 0 1).real (Icc a b) :=
    mul_le_mul_of_nonneg_right hc0_fourth measureReal_nonneg
  exact hB_le_int.trans (hexpand.trans_le (add_le_add hc0_part hsum_modes_le))

/-- Lower bound on sorted eigenvalue gaps of `H_herm cq` from a spectral discriminant lower bound
`r_gap ^ (D * (D - 1)) ≤ eval x_cq spectralDiscriminantPoly`. -/
private theorem sortedFieldLevels_gap_of_discriminant_ge {K : ℕ} (hK1 : 1 ≤ K)
    (H_herm : ℝ → Reg K) (hH_herm : ∀ s, (H_herm s).IsHermitian)
    {cq R_spec r_gap : ℝ} (hR1 : 1 ≤ R_spec) (hr_pos : 0 < r_gap)
    (hnorm_cq : ‖H_herm cq‖ ≤ R_spec)
    {x_cq : Fin (Fintype.card (ChainLabel K)) → ℝ}
    (hmat_cq : Matrix.reindex (qubitConfigFin K) (qubitConfigFin K) (H_herm cq) =
      spectralEnsembleMatrix (chainPauliFin K) x_cq)
    (hge_disc : r_gap ^ (2 ^ K * (2 ^ K - 1)) ≤
      MvPolynomial.eval x_cq (spectralDiscriminantPoly (chainPauliFin K))) :
    let D : ℕ := 2 ^ K
    let γ_min := r_gap ^ ((D * (D - 1)) / 2) / (2 * (2 * R_spec) ^ (D * D))
    ∀ i_f j_f : Fin (Fintype.card (Fin K → Bool)), i_f ≠ j_f →
      2 * γ_min ≤ |BoundaryField.sortedFieldLevels (fun s => (hH_herm s).eigenvalues) cq i_f -
        BoundaryField.sortedFieldLevels (fun s => (hH_herm s).eigenvalues) cq j_f| := by
  classical
  intro D γ_min i_f j_f hij
  let q_eqv := qubitConfigFin K
  let eqv_fin := Fintype.equivFin (Fin K → Bool)
  let B_diam := 2 * R_spec
  have hBdiam_ge1 : 1 ≤ B_diam := by dsimp only [B_diam]; linarith only [hR1]
  let hH_num_cq := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x_cq
  have hE_cq_le (j : Fin D) : |hH_num_cq.eigenvalues j| ≤ R_spec := by
    obtain ⟨j_sort, hj_sort⟩ := exists_sortedTuple_eq hH_num_cq.eigenvalues j
    rw [hj_sort]
    have hreindex_sort : sortedTuple hH_num_cq.eigenvalues =
        sortedTuple ((hH_herm cq).eigenvalues ∘ q_eqv.symm) := by
      refine eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple _) (monotone_sortedTuple _) fun p => ?_
      rw [sum_pow_sortedTuple, sum_pow_sortedTuple,
        sum_pow_eigenvalues_eq_trace_pow_re' hH_num_cq p, ← hmat_cq,
        trace_pow_reindex, ← sum_pow_eigenvalues_eq_trace_pow_re' (hH_herm cq) p]
      exact (Equiv.sum_comp q_eqv.symm fun j => ((hH_herm cq).eigenvalues j) ^ p).symm
    rw [hreindex_sort]
    exact abs_sortedTuple_le
      (fun b => (abs_hermitian_eigenvalues_le_opNorm (hH_herm cq) _).trans hnorm_cq) j_sort
  have hgap_num_cq {a b : Fin D} (hab : a ≠ b) :
      2 * γ_min ≤ |hH_num_cq.eigenvalues b - hH_num_cq.eigenvalues a| := by
    have hge' := hge_disc
    rw [eval_spectralDiscriminantPoly (chainPauliFin_isHermitian K)] at hge'
    have hE_diff_B (u v : Fin D) : |hH_num_cq.eigenvalues v - hH_num_cq.eigenvalues u| ≤ B_diam :=
      (abs_sub _ _).trans (by dsimp only [B_diam]; linarith [hE_cq_le v, hE_cq_le u])
    wlog hlt_ab : a < b generalizing a b
    · rw [abs_sub_comm]
      exact this hab.symm (lt_of_le_of_ne (le_of_not_gt hlt_ab) hab.symm)
    let s_pairs := (Finset.univ : Finset (Fin D)).sigma fun u => Finset.Ioi u
    let pair_ab : (u : Fin D) × Fin D := ⟨a, b⟩
    have hp_in : pair_ab ∈ s_pairs :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ a, Finset.mem_Ioi.mpr hlt_ab⟩
    have hcard_s : s_pairs.card ≤ D * D := by
      dsimp only [s_pairs]; rw [Finset.card_sigma]
      calc (∑ u : Fin D, (Finset.Ioi u).card) ≤ ∑ _u : Fin D, D :=
            Finset.sum_le_sum fun u _ => (Finset.card_le_univ _).trans_eq (Fintype.card_fin D)
        _ = D * D := by simp
    have hrem : (∏ p ∈ s_pairs.erase pair_ab, |hH_num_cq.eigenvalues p.2 - hH_num_cq.eigenvalues p.1|) ≤
        B_diam ^ (D * D) := by
      refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hE_diff_B p.1 p.2).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ hBdiam_ge1 ((Finset.card_le_card (Finset.erase_subset _ _)).trans hcard_s)
    have hprod_le : |∏ u : Fin D, ∏ v ∈ Finset.Ioi u,
        (hH_num_cq.eigenvalues v - hH_num_cq.eigenvalues u)| ≤
        |hH_num_cq.eigenvalues b - hH_num_cq.eigenvalues a| * B_diam ^ (D * D) := by
      calc |∏ u : Fin D, ∏ v ∈ Finset.Ioi u, (hH_num_cq.eigenvalues v - hH_num_cq.eigenvalues u)|
          = ∏ p ∈ s_pairs, |hH_num_cq.eigenvalues p.2 - hH_num_cq.eigenvalues p.1| := by
            simp only [s_pairs, Finset.abs_prod, Finset.prod_sigma]
        _ = (∏ p ∈ s_pairs.erase pair_ab, |hH_num_cq.eigenvalues p.2 - hH_num_cq.eigenvalues p.1|) *
              |hH_num_cq.eigenvalues b - hH_num_cq.eigenvalues a| :=
            (Finset.prod_erase_mul s_pairs _ hp_in).symm
        _ ≤ |hH_num_cq.eigenvalues b - hH_num_cq.eigenvalues a| * B_diam ^ (D * D) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
    have hsq_le : r_gap ^ (D * (D - 1)) ≤
        (|hH_num_cq.eigenvalues b - hH_num_cq.eigenvalues a| * B_diam ^ (D * D)) ^ 2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) hprod_le 2
      rw [sq_abs] at hs
      exact hge'.trans hs
    have hd_even : 2 * ((D * (D - 1)) / 2) = D * (D - 1) := by
      have hev_D : 2 ∣ D := ⟨2 ^ (K - 1), by
        conv_lhs => rw [show D = 2 ^ (1 + (K - 1)) by dsimp only [D]; congr 1; omega]
        rw [pow_add]; ring⟩
      exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left hev_D (D - 1))
    have hr_sq : r_gap ^ (D * (D - 1)) = (r_gap ^ ((D * (D - 1)) / 2)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, hd_even]
    rw [hr_sq] at hsq_le
    have hlin : r_gap ^ ((D * (D - 1)) / 2) ≤
        |hH_num_cq.eigenvalues b - hH_num_cq.eigenvalues a| * B_diam ^ (D * D) :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
    dsimp only [γ_min, B_diam]
    rw [show 2 * (r_gap ^ ((D * (D - 1)) / 2) / (2 * (2 * R_spec) ^ (D * D))) =
      r_gap ^ ((D * (D - 1)) / 2) / (2 * R_spec) ^ (D * D) by ring, div_le_iff₀ (by positivity)]
    exact hlin
  have hcard_eq : Fintype.card (Fin K → Bool) = D := by simp [D]
  let castEquiv : Fin (Fintype.card (Fin K → Bool)) ≃ Fin D := finCongr hcard_eq
  have hsort_eq : BoundaryField.sortedFieldLevels (fun s => (hH_herm s).eigenvalues) cq =
      fun idx => sortedTuple hH_num_cq.eigenvalues (castEquiv idx) := by
    funext idx
    dsimp only [BoundaryField.sortedFieldLevels]
    have hmono1 : Monotone (sortedTuple ((hH_herm cq).eigenvalues ∘ eqv_fin.symm) ∘ castEquiv.symm) :=
      fun a b hab => monotone_sortedTuple _ (by simpa [castEquiv] using hab)
    have hpow_same : ∀ p : ℕ,
        (∑ m : Fin D, (sortedTuple ((hH_herm cq).eigenvalues ∘ eqv_fin.symm) (castEquiv.symm m)) ^ p) =
          ∑ m : Fin D, (sortedTuple hH_num_cq.eigenvalues m) ^ p := by
      intro p
      rw [Equiv.sum_comp castEquiv.symm (fun u => (sortedTuple _ u) ^ p),
        sum_pow_sortedTuple]
      dsimp only [Function.comp_apply]
      rw [Equiv.sum_comp eqv_fin.symm (fun b => ((hH_herm cq).eigenvalues b) ^ p),
        sum_pow_sortedTuple, sum_pow_eigenvalues_eq_trace_pow_re' (hH_herm cq) p,
        ← trace_pow_reindex q_eqv, hmat_cq, ← sum_pow_eigenvalues_eq_trace_pow_re' hH_num_cq p]
    have hfun_eq := eq_of_monotone_of_sum_pow_eq hmono1 (monotone_sortedTuple _) hpow_same
    simpa [castEquiv] using congrFun hfun_eq (castEquiv idx)
  rw [hsort_eq]
  let s_perm := Tuple.sort hH_num_cq.eigenvalues
  exact hgap_num_cq (s_perm.injective.ne (castEquiv.injective.ne hij).symm)

private def extAnchor (K : ℕ) : Fin K → Bool := fun _ => false

private def extTorusModes (k : ℕ) :
    Finset ({i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ) :=
  fejerNonzeroBox {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} (extFejerCutoff k)

private def extLiftToFin (k : ℕ)
    (ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ) : Fin (2 ^ (k + 3)) → ℤ :=
  fun j => BoundaryField.liftPacket (extAnchor (k + 3)) ν ((qubitConfigFin (k + 3)).symm j)

private def extSlopeModes (k : ℕ) : Finset (Fin (2 ^ (k + 3)) → ℤ) :=
  (extTorusModes k).image (extLiftToFin k)

private def extCoordMap (k : ℕ) (ω : PathPauliDisorder) :
    Fin (Fintype.card (ChainLabel (k + 3))) → ℝ :=
  fun i => pathPauliDisorderShell ω (k + 1) (pathCoeffEquiv (k + 1) i)

private def extBadBox (k : ℕ) : Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
  ⋃ i, {x | extBoxRadius k < |x i|}

private def extBadGap (k : ℕ) : Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
  {x | MvPolynomial.eval x (spectralDiscriminantPoly (chainPauliFin (k + 3))) <
    extGapParam k ^ extGapDeg k}

private def extBadSlp (k : ℕ) : Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
  ⋃ c ∈ extSlopeModes k,
    {x | ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTerminalSlopePolynomial k c)‖ <
      ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c)‖ *
        extSlopeParam k ^ (pauliTerminalSlopePolynomial k c).totalDegree}

private def extBadIdx (k : ℕ) : Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
  extBadBox k ∪ extBadGap k ∪ extBadSlp k

private def extOrderedBasis (η : PathPauliDisorder) (k : ℕ) (y : ℝ) :
    (Fin (k + 3) → Bool) → (Fin (k + 3) → Bool) → ℂ :=
  let eqv_fin := Fintype.equivFin (FiniteQubitConfiguration (Fin ((k + 1) + 2)))
  let hH := BoundaryField.boundaryHermitian η k y
  let perm := (eqv_fin.trans (Tuple.sort (hH.eigenvalues ∘ eqv_fin.symm))).trans eqv_fin.symm
  fun b => hermitianEigenBasis (BoundaryField.boundaryHamiltonian η k y) hH (perm b)

private theorem isOrthoEigenBasis_extOrderedBasis (η : PathPauliDisorder) (k : ℕ) (y : ℝ) :
    IsOrthoEigenBasis (BoundaryField.boundaryHamiltonian η k y)
      (extOrderedBasis η k y) (BoundaryField.orderedBoundaryEnergy η k y) := by
  unfold extOrderedBasis
  exact (isOrthoEigenBasis_hermitian (BoundaryField.boundaryHamiltonian η k y)
    (BoundaryField.boundaryHermitian η k y)).reindex _

private theorem extParams_basic {k : ℕ} (hk10 : 10 ≤ k) :
    Fintype.card (ChainLabel (k + 3)) = 12 * (k + 3) - 9 ∧
    0 < extGapDeg k ∧
    0 < extSlopeDeg k ∧
    0 < extModeBound k ∧
    0 < extMicroGridCount k ∧
    1 ≤ extBoxRadius k ∧
    1 ≤ extSpecCap k ∧
    0 < extGapParam k ∧
    extGapParam k ≤ 1 ∧
    0 < extMinGap k ∧
    extMinGap k ≤ 1 ∧
    0 < extSlopeParam k ∧
    extSlopeParam k ≤ 1 ∧
    0 < extMinSlope k ∧
    0 ≤ extCurvCap k ∧
    0 < extOscBudget k ∧
    1 ≤ explicitExteriorThreshold k := by
  have hK13 : 13 ≤ k + 3 := by omega
  have hD_ge : 8192 ≤ 2 ^ (k + 3) := by
    have : 2 ^ 13 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) hK13
    omega
  have hm_card : Fintype.card (ChainLabel (k + 3)) = 12 * (k + 3) - 9 := by
    have hc := card_prefixIndex (k + 1)
    rw [Fintype.card_fin] at hc
    change Fintype.card (ChainLabel (k + 3)) = 12 * (k + 1) + 15 at hc
    omega
  have hd_gap : 0 < extGapDeg k := by
    unfold extGapDeg; exact Nat.mul_pos (by omega) (by omega)
  have hd_slp : 0 < extSlopeDeg k := by
    unfold extSlopeDeg; exact Nat.mul_pos (Nat.factorial_pos _) hd_gap
  have hN_pos : 0 < extModeBound k := by
    unfold extModeBound; positivity
  have hMgrid_pos : 0 < extMicroGridCount k := Nat.succ_pos _
  have hR0_ge1 : 1 ≤ extBoxRadius k := by
    unfold extBoxRadius; exact one_le_pow₀ (by norm_num)
  have hRspec_ge1 : 1 ≤ extSpecCap k := by
    unfold extSpecCap
    have hm1 : (1 : ℝ) ≤ ((12 * (k + 3) - 9 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 12 * (k + 3) - 9 by omega)
    exact one_le_mul_of_one_le_of_one_le hm1 hR0_ge1
  have hr_gap_pos : 0 < extGapParam k := by
    unfold extGapParam
    exact div_pos (by positivity) (by exact_mod_cast Nat.mul_pos (by decide) hd_gap)
  have hr_gap_le1 : extGapParam k ≤ 1 := by
    unfold extGapParam
    have h1 : (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ 6 * (extGapDeg k : ℝ) := by
      have : (1 : ℝ) ≤ (extGapDeg k : ℝ) := by exact_mod_cast hd_gap
      linarith
    exact div_le_one_of_le₀ (h1.trans h2) (by exact_mod_cast Nat.mul_pos (by decide) hd_gap |>.le)
  have hγ_pos : 0 < extMinGap k := by
    unfold extMinGap
    exact div_pos (pow_pos hr_gap_pos _)
      (mul_pos two_pos (pow_pos (by linarith only [hRspec_ge1]) _))
  have hγ_le1 : extMinGap k ≤ 1 := by
    unfold extMinGap
    have h1 : extGapParam k ^ (extGapDeg k / 2) ≤ 1 := pow_le_one₀ hr_gap_pos.le hr_gap_le1
    have h2 : 1 ≤ 2 * (2 * extSpecCap k) ^ (2 ^ (k + 3) * 2 ^ (k + 3)) := by
      have : 1 ≤ (2 * extSpecCap k) ^ (2 ^ (k + 3) * 2 ^ (k + 3)) :=
        one_le_pow₀ (by linarith only [hRspec_ge1])
      linarith
    exact div_le_one_of_le₀ (h1.trans h2)
      (mul_pos two_pos (pow_pos (by linarith only [hRspec_ge1]) _)).le
  have hr_slp_pos : 0 < extSlopeParam k := by
    unfold extSlopeParam
    have hden : 0 < 6 * (extModeBound k : ℝ) * (extSlopeDeg k : ℝ) :=
      mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hN_pos)) (Nat.cast_pos.mpr hd_slp)
    exact div_pos (by positivity) hden
  have hr_slp_le1 : extSlopeParam k ≤ 1 := by
    unfold extSlopeParam
    have h1 : (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn1 : (1 : ℝ) ≤ (extModeBound k : ℝ) := by exact_mod_cast hN_pos
    have hd1 : (1 : ℝ) ≤ (extSlopeDeg k : ℝ) := by exact_mod_cast hd_slp
    have h2 : (1 : ℝ) ≤ 6 * (extModeBound k : ℝ) * (extSlopeDeg k : ℝ) := by nlinarith
    exact div_le_one_of_le₀ (h1.trans h2) (by linarith)
  have hm_min_pos : 0 < extMinSlope k := by
    unfold extMinSlope
    have hfejer_pos : 0 < (extFejerCutoff k : ℝ) := by unfold extFejerCutoff; positivity
    have hbase : 0 < 2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) :=
      mul_pos (mul_pos two_pos (by positivity)) hfejer_pos
    exact div_pos (pow_pos hr_slp_pos _)
      (mul_pos (mul_pos two_pos (pow_pos (by linarith only [hRspec_ge1]) _)) (pow_pos hbase _))
  have hκ_nn : 0 ≤ extCurvCap k := by
    unfold extCurvCap
    have hnum : 0 ≤ 4 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) := by
      unfold extFejerCutoff; positivity
    exact div_nonneg hnum hγ_pos.le
  have hε_pos : 0 < extOscBudget k := by unfold extOscBudget; positivity
  have hT_one : 1 ≤ explicitExteriorThreshold k := le_max_left _ _
  exact ⟨hm_card, hd_gap, hd_slp, hN_pos, hMgrid_pos, hR0_ge1, hRspec_ge1, hr_gap_pos,
    hr_gap_le1, hγ_pos, hγ_le1, hr_slp_pos, hr_slp_le1, hm_min_pos, hκ_nn, hε_pos, hT_one⟩

private theorem extMicroGrid_step_bounds {k : ℕ} (hk10 : 10 ≤ k) :
    let τ := extBoxRadius k / (extMicroGridCount k : ℝ)
    0 < τ ∧
    6 * τ ≤ extMinGap k ∧
    2 * extCurvCap k * τ ≤ extMinSlope k ∧
    ((2 ^ (k + 3) : ℕ) : ℝ) * (((2 ^ (k + 3) : ℕ) : ℝ) * extLagrangeFac k ^ (2 ^ (k + 3)) *
      ((6 * extSpecCap k / extMinGap k ^ 2) * (2 * τ))) < 1 / 160 := by
  intro τ
  obtain ⟨_, _, _, _, hMgrid_pos, hR0_ge1, _, _, _, hγ_pos, _, _, _, hm_min_pos, _, _, _⟩ :=
    extParams_basic hk10
  have hτ_pos : 0 < τ := div_pos (zero_lt_one.trans_le hR0_ge1) (Nat.cast_pos.mpr hMgrid_pos)
  let B_max := max (6 / extMinGap k)
    (max (2 * extCurvCap k / extMinSlope k)
      (3840 * ((2 ^ (k + 3) : ℕ) : ℝ) ^ 2 * extSpecCap k *
        extLagrangeFac k ^ (2 ^ (k + 3)) / extMinGap k ^ 2))
  have hMgrid_gt : extBoxRadius k * B_max < (extMicroGridCount k : ℝ) := by
    unfold extMicroGridCount
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (extBoxRadius k * B_max)]
  have hτ_lt_inv : τ * B_max < 1 := by
    dsimp only [τ]
    rw [div_mul_eq_mul_div, div_lt_one (Nat.cast_pos.mpr hMgrid_pos)]
    exact hMgrid_gt
  have h6τ : 6 * τ ≤ extMinGap k := by
    have h1 : τ * (6 / extMinGap k) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ_pos.le).trans hτ_lt_inv.le
    rw [← mul_div_assoc τ 6 (extMinGap k), div_le_one hγ_pos] at h1
    linarith only [h1]
  have h2κτ : 2 * extCurvCap k * τ ≤ extMinSlope k := by
    have h1 : τ * (2 * extCurvCap k / extMinSlope k) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hτ_pos.le).trans
        hτ_lt_inv.le
    rw [← mul_div_assoc τ (2 * extCurvCap k) (extMinSlope k), div_le_one hm_min_pos] at h1
    linarith only [h1]
  have hfrz : ((2 ^ (k + 3) : ℕ) : ℝ) * (((2 ^ (k + 3) : ℕ) : ℝ) * extLagrangeFac k ^ (2 ^ (k + 3)) *
      ((6 * extSpecCap k / extMinGap k ^ 2) * (2 * τ))) < 1 / 160 := by
    have h1 : τ * (3840 * ((2 ^ (k + 3) : ℕ) : ℝ) ^ 2 * extSpecCap k *
        extLagrangeFac k ^ (2 ^ (k + 3)) / extMinGap k ^ 2) < 1 :=
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hτ_pos.le).trans_lt
        hτ_lt_inv
    have hrew : ((2 ^ (k + 3) : ℕ) : ℝ) * (((2 ^ (k + 3) : ℕ) : ℝ) * extLagrangeFac k ^ (2 ^ (k + 3)) *
        ((6 * extSpecCap k / extMinGap k ^ 2) * (2 * τ))) =
        (1 / 320 : ℝ) * (τ * (3840 * ((2 ^ (k + 3) : ℕ) : ℝ) ^ 2 * extSpecCap k *
          extLagrangeFac k ^ (2 ^ (k + 3)) / extMinGap k ^ 2)) := by ring
    rw [hrew]
    linarith only [h1]
  exact ⟨hτ_pos, h6τ, h2κτ, hfrz⟩

private theorem extTorusModes_props (k : ℕ) :
    (extTorusModes k).card ≤ extModeBound k ∧
    (extSlopeModes k).card ≤ extModeBound k ∧
    (∀ c ∈ extSlopeModes k, SpectralCharacterBalanced c ∧ c ≠ 0) ∧
    (∀ ν ∈ extTorusModes k,
      (∑ i : Fin (2 ^ (k + 3)), |(extLiftToFin k ν i : ℝ)|) ≤
        2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) := by
  classical
  have hΛ_card : (extTorusModes k).card ≤ extModeBound k := by
    unfold extTorusModes fejerNonzeroBox extModeBound
    have hcard_Ir : Fintype.card {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} =
        2 ^ (k + 3) - 1 := by
      rw [Fintype.card_subtype_compl (fun i : Fin (k + 3) → Bool => i = extAnchor (k + 3)),
        Fintype.card_subtype_eq]
      simp
    calc ((Fintype.piFinset fun _ : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} =>
          Finset.Icc (-(extFejerCutoff k : ℤ)) (extFejerCutoff k : ℤ)).erase 0).card
        ≤ (Fintype.piFinset fun _ : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} =>
          Finset.Icc (-(extFejerCutoff k : ℤ)) (extFejerCutoff k : ℤ)).card := Finset.card_erase_le
      _ = ((Finset.Icc (-(extFejerCutoff k : ℤ)) (extFejerCutoff k : ℤ)).card) ^ (2 ^ (k + 3) - 1) := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_Ir]
      _ = (2 * extFejerCutoff k + 1) ^ (2 ^ (k + 3) - 1) := by
          congr 1; rw [Int.card_Icc]; omega
  have hS_card : (extSlopeModes k).card ≤ extModeBound k := by
    unfold extSlopeModes
    exact Finset.card_image_le.trans hΛ_card
  have hS_props : ∀ c ∈ extSlopeModes k, SpectralCharacterBalanced c ∧ c ≠ 0 := by
    intro c hcS
    unfold extSlopeModes at hcS
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hcS
    have hν_ne : ν ≠ 0 := (Finset.mem_erase.mp hν).1
    refine ⟨?_, ?_⟩
    · unfold SpectralCharacterBalanced extLiftToFin
      exact (Equiv.sum_comp (qubitConfigFin (k + 3)).symm
        (fun b => BoundaryField.liftPacket (extAnchor (k + 3)) ν b)).trans
        (BoundaryField.lift_sum (extAnchor (k + 3)) ν)
    · intro hzero
      apply hν_ne
      funext j
      have hj := congrFun hzero (qubitConfigFin (k + 3) j.val)
      simpa [extLiftToFin, BoundaryField.lift_off_anchor] using hj
  have hS_l1 : ∀ ν ∈ extTorusModes k,
      (∑ i : Fin (2 ^ (k + 3)), |(extLiftToFin k ν i : ℝ)|) ≤
        2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) := by
    intro ν hν
    have hν_box := (Finset.mem_erase.mp hν).2
    rw [Fintype.mem_piFinset] at hν_box
    have hν_abs (q : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)}) :
        |(ν q : ℝ)| ≤ (extFejerCutoff k : ℝ) := by
      have hq := Finset.mem_Icc.mp (hν_box q)
      rw [abs_le]
      exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
    let r_anc := extAnchor (k + 3)
    have hsum_cfg : (∑ b : Fin (k + 3) → Bool, |(BoundaryField.liftPacket r_anc ν b : ℝ)|) ≤
        2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_anc)]
      have hoff : ∀ b ∈ Finset.univ.erase r_anc,
          |(BoundaryField.liftPacket r_anc ν b : ℝ)| ≤ (extFejerCutoff k : ℝ) := by
        intro b hb
        have hbr : b ≠ r_anc := (Finset.mem_erase.mp hb).1
        rw [BoundaryField.lift_off_anchor r_anc ν ⟨b, hbr⟩]
        exact hν_abs ⟨b, hbr⟩
      have hsum_off : (∑ b ∈ Finset.univ.erase r_anc,
          |(BoundaryField.liftPacket r_anc ν b : ℝ)|) ≤
          ((2 ^ (k + 3) - 1 : ℕ) : ℝ) * (extFejerCutoff k : ℝ) := by
        refine (Finset.sum_le_sum hoff).trans_eq ?_
        simp
      have hanc_eq : BoundaryField.liftPacket r_anc ν r_anc =
          -∑ b ∈ Finset.univ.erase r_anc, BoundaryField.liftPacket r_anc ν b := by
        have h0 := BoundaryField.lift_sum r_anc ν
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_anc)] at h0
        omega
      have hanc_le : |(BoundaryField.liftPacket r_anc ν r_anc : ℝ)| ≤
          ((2 ^ (k + 3) - 1 : ℕ) : ℝ) * (extFejerCutoff k : ℝ) := by
        rw [hanc_eq, Int.cast_neg, abs_neg, Int.cast_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_off
      have hD1 : ((2 ^ (k + 3) - 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 3) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (2 ^ (k + 3)) 1
      have hM_nn : 0 ≤ (extFejerCutoff k : ℝ) := Nat.cast_nonneg _
      nlinarith only [hanc_le, hsum_off, hD1, hM_nn]
    unfold extLiftToFin
    exact (Equiv.sum_comp (qubitConfigFin (k + 3)).symm
      (fun b => |(BoundaryField.liftPacket r_anc ν b : ℝ)|)).trans_le hsum_cfg
  exact ⟨hΛ_card, hS_card, hS_props, hS_l1⟩

private theorem extBadIdx_measure_le {k : ℕ} (hk10 : 10 ≤ k) :
    MeasurableSet (extBadIdx k) ∧
    pathPauliDisorderLaw (extCoordMap k ⁻¹' extBadIdx k) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) := by
  classical
  obtain ⟨hm_card, hd_gap, hd_slp, hN_pos, _, hR0_ge1, _, hr_gap_pos, hr_gap_le1, _, _,
    hr_slp_pos, hr_slp_le1, _, _, _, _⟩ := extParams_basic hk10
  obtain ⟨_, hS_card, hS_props, _⟩ := extTorusModes_props k
  let K := k + 3
  let D : ℕ := 2 ^ K
  let m_dim := 12 * K - 9
  let Idx := Fin (Fintype.card (ChainLabel K))
  let μ_idx := Measure.pi fun _ : Idx => gaussianReal 0 1
  haveI : IsProbabilityMeasure μ_idx := by dsimp only [μ_idx]; infer_instance
  have hBadBox_meas : MeasurableSet (extBadBox k) :=
    MeasurableSet.iUnion fun i => (isOpen_lt continuous_const (continuous_apply i).abs).measurableSet
  have hBadGap_meas : MeasurableSet (extBadGap k) :=
    (isOpen_lt (MvPolynomial.continuous_eval _) continuous_const).measurableSet
  have hBadSlp_meas : MeasurableSet (extBadSlp k) :=
    (extSlopeModes k).finite_toSet.measurableSet_biUnion fun c _ =>
      (isOpen_lt ((pauliTerminalSlopePolynomial k c).continuous_eval.comp
        (continuous_pi fun a => Complex.continuous_ofReal.comp (continuous_apply a))).norm
        continuous_const).measurableSet
  have hBadIdx_meas : MeasurableSet (extBadIdx k) :=
    (hBadBox_meas.union hBadGap_meas).union hBadSlp_meas
  refine ⟨hBadIdx_meas, ?_⟩
  have hBox_prob : μ_idx (extBadBox k) ≤ ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D) := by
    have hi (i : Idx) : μ_idx.real {x | extBoxRadius k ≤ |x i|} ≤
        2 * Real.exp (-extBoxRadius k ^ 2 / 2) := by
      have hmp_i := measurePreserving_eval (fun _ : Idx => gaussianReal 0 1) i
      exact measureReal_abs_ge_le_of_standardGaussian hmp_i.measurable.aemeasurable hmp_i.map_eq
        (zero_le_one.trans hR0_ge1)
    have hsub_le : extBadBox k ⊆ ⋃ i : Idx, {x | extBoxRadius k ≤ |x i|} :=
      iUnion_mono fun i x hx => show extBoxRadius k ≤ |x i| from le_of_lt hx
    have hreal_le : μ_idx.real (extBadBox k) ≤
        2 * (m_dim : ℝ) * Real.exp (-extBoxRadius k ^ 2 / 2) := by
      calc μ_idx.real (extBadBox k)
          ≤ μ_idx.real (⋃ i : Idx, {x | extBoxRadius k ≤ |x i|}) :=
            measureReal_mono hsub_le (measure_ne_top _ _)
        _ ≤ ∑ i : Idx, μ_idx.real {x | extBoxRadius k ≤ |x i|} := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Idx, (2 * Real.exp (-extBoxRadius k ^ 2 / 2)) :=
            Finset.sum_le_sum fun i _ => hi i
        _ = 2 * (m_dim : ℝ) * Real.exp (-extBoxRadius k ^ 2 / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp only [Idx]
            rw [Fintype.card_fin, hm_card]
            ring
    have hexp_bound : 2 * (m_dim : ℝ) * Real.exp (-extBoxRadius k ^ 2 / 2) ≤
        (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D := by
      have hR0_sq : extBoxRadius k ^ 2 / 2 = (2 : ℝ) ^ (2 * K - 1) := by
        unfold extBoxRadius
        have h1 : ((2 : ℝ) ^ K) ^ 2 = (2 : ℝ) ^ (2 * K - 1) * 2 := by
          rw [← pow_mul, ← pow_succ]
          congr 1; dsimp only [K]; omega
        change ((2 : ℝ) ^ K) ^ 2 / 2 = _
        rw [h1]; ring
      have hlarge : 4 * (D : ℝ) ≤ extBoxRadius k ^ 2 / 2 := by
        rw [hR0_sq]
        have hsplit : 2 * K - 1 = (K - 1) + K := by dsimp only [K]; omega
        rw [hsplit, pow_add]
        have hpowK1 : (4 : ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
          have : 2 ^ 2 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [K]; omega)
          exact_mod_cast this
        dsimp only [D]; push_cast
        exact mul_le_mul_of_nonneg_right hpowK1 (by positivity)
      have hexp_ge : 6 * (m_dim : ℝ) * (2 : ℝ) ^ D ≤ Real.exp (4 * (D : ℝ)) := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow1 : (2 : ℝ) ^ D ≤ (Real.exp 1) ^ D := pow_le_pow_left₀ (by norm_num) he1.le D
        rw [← Real.exp_nat_mul, mul_one] at hpow1
        have hpow3 : 6 * (m_dim : ℝ) ≤ Real.exp (3 * (D : ℝ)) := by
          have hlin := Real.add_one_le_exp (3 * (D : ℝ))
          have hmD : 6 * (12 * K - 9) ≤ 3 * 2 ^ K + 1 := by
            have hle : K - 12 ≤ 2 ^ (K - 13) := by
              have hlt := Nat.lt_two_pow_self (n := K - 13); dsimp only [K] at hlt ⊢; omega
            have h2K13 : 2 ^ 13 * (K - 12) ≤ 2 ^ K := by
              calc 2 ^ 13 * (K - 12) ≤ 2 ^ 13 * 2 ^ (K - 13) := Nat.mul_le_mul_left _ hle
                _ = 2 ^ K := by rw [← pow_add]; congr 1; dsimp only [K]; omega
            dsimp only [K] at h2K13 ⊢; omega
          have hm_le : 6 * (m_dim : ℝ) ≤ 3 * (D : ℝ) + 1 := by
            dsimp only [m_dim, D]; exact_mod_cast hmD
          exact hm_le.trans hlin
        calc 6 * (m_dim : ℝ) * (2 : ℝ) ^ D
            ≤ Real.exp (3 * (D : ℝ)) * Real.exp (D : ℝ) :=
              mul_le_mul hpow3 hpow1 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (4 * (D : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hexp_R0 : 6 * (m_dim : ℝ) * (2 : ℝ) ^ D ≤ Real.exp (extBoxRadius k ^ 2 / 2) :=
        hexp_ge.trans (Real.exp_le_exp.mpr hlarge)
      have hgoal : 2 * (m_dim : ℝ) * (Real.exp (extBoxRadius k ^ 2 / 2))⁻¹ ≤
          (1 / 3 : ℝ) * ((2 : ℝ) ^ D)⁻¹ := by
        have hpos_den : 0 < (3 : ℝ) * (2 : ℝ) ^ D := by positivity
        rw [← div_eq_mul_inv, show (1 / 3 : ℝ) * ((2 : ℝ) ^ D)⁻¹ = 1 / (3 * (2 : ℝ) ^ D) by ring,
          div_le_div_iff₀ (Real.exp_pos _) hpos_den]
        linarith only [hexp_R0]
      have hneg_exp : Real.exp (-extBoxRadius k ^ 2 / 2) = (Real.exp (extBoxRadius k ^ 2 / 2))⁻¹ := by
        rw [show -extBoxRadius k ^ 2 / 2 = -(extBoxRadius k ^ 2 / 2) by ring, Real.exp_neg]
      have hhalf_pow : (1 / 2 : ℝ) ^ D = ((2 : ℝ) ^ D)⁻¹ := by rw [one_div, inv_pow]
      rwa [hneg_exp, hhalf_pow]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_idx _)]
    exact ENNReal.ofReal_le_ofReal (hreal_le.trans hexp_bound)
  have hGap_prob : μ_idx (extBadGap k) ≤ ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D) := by
    have hg := gaussian_pauli_discriminant_lower_tail k hr_gap_pos hr_gap_le1
    dsimp only at hg
    have hdeg_disc : spectralDiscriminantDegree (2 ^ (k + 3)) = extGapDeg k := by
      unfold extGapDeg
      rw [spectralDiscriminantDegree, mul_comm, Fin.sum_univ_eq_sum_range (fun i => i) _,
        Finset.sum_range_id_mul_two]
    rw [hdeg_disc] at hg
    refine hg.trans_eq ?_
    congr 1
    unfold extGapParam
    have hd_ne : (extGapDeg k : ℝ) ≠ 0 := by exact_mod_cast hd_gap.ne'
    field_simp [hd_ne]; ring
  have hSlp_prob : μ_idx (extBadSlp k) ≤ ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D) := by
    unfold extBadSlp
    refine (measure_biUnion_finset_le (extSlopeModes k) _).trans ?_
    have hterm (c : Fin D → ℤ) (hcS : c ∈ extSlopeModes k) :
        μ_idx {x | ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTerminalSlopePolynomial k c)‖ <
          ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c)‖ *
            extSlopeParam k ^ (pauliTerminalSlopePolynomial k c).totalDegree} ≤
        ENNReal.ofReal (2 * (extSlopeDeg k : ℝ) * extSlopeParam k) := by
      obtain ⟨hbal, hc_ne⟩ := hS_props c hcS
      have hmv := gaussian_mvPolynomial_sublevel (pauliTerminalSlopePolynomial k c)
        (pauliTerminalSlopePolynomial_ne_zero k c hbal hc_ne) hr_slp_pos hr_slp_le1
      have hdeg := pauliTerminalSlopePolynomial_totalDegree k c hbal hc_ne
      dsimp only at hdeg
      exact hmv.trans_eq (by unfold extSlopeDeg extGapDeg; rw [hdeg])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcard_r : ((extSlopeModes k).card : ℝ) ≤ (extModeBound k : ℝ) := by exact_mod_cast hS_card
    have hrhs_nn : 0 ≤ 2 * (extSlopeDeg k : ℝ) * extSlopeParam k :=
      mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) hr_slp_pos.le
    calc ((extSlopeModes k).card : ℝ) * (2 * (extSlopeDeg k : ℝ) * extSlopeParam k)
        ≤ (extModeBound k : ℝ) * (2 * (extSlopeDeg k : ℝ) * extSlopeParam k) :=
          mul_le_mul_of_nonneg_right hcard_r hrhs_nn
      _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D := by
          unfold extSlopeParam
          have hn_ne : (extModeBound k : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
          have hd_ne : (extSlopeDeg k : ℝ) ≠ 0 := by exact_mod_cast hd_slp.ne'
          dsimp only [D, K]
          field_simp [hn_ne, hd_ne]; ring
  have hmp_coord := gaussian_pauli_prefix_coordinates_law (k + 1)
  have hpre : pathPauliDisorderLaw (extCoordMap k ⁻¹' extBadIdx k) = μ_idx (extBadIdx k) :=
    hmp_coord.measure_preimage hBadIdx_meas.nullMeasurableSet
  rw [hpre]
  unfold extBadIdx
  have hunion : μ_idx (extBadBox k ∪ extBadGap k ∪ extBadSlp k) ≤
      μ_idx (extBadBox k) + μ_idx (extBadGap k) + μ_idx (extBadSlp k) :=
    (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  refine hunion.trans ((add_le_add (add_le_add hBox_prob hGap_prob) hSlp_prob).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
private def extPhaseDetuning (η : PathPauliDisorder) (k : ℕ)
    (ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ) (y : ℝ) : ℝ :=
  finiteTorusCharacterDetuning ν
    (projectiveFrequency (fun b => -BoundaryField.orderedBoundaryEnergy η k y b) (extAnchor (k + 3)))

private theorem extOrderedBasis_slope_lower {k : ℕ} (hk10 : 10 ≤ k)
    {η : PathPauliDisorder} (hη_zero : η (terminalCoordinate k) = 0)
    {cq : ℝ}
    (hx_not_Slp : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉ extBadSlp k)
    (hE_le : ∀ b, |BoundaryField.orderedBoundaryEnergy η k cq b| ≤ extSpecCap k)
    (hinj_cq : Function.Injective (BoundaryField.boundaryHermitian η k cq).eigenvalues)
    {ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ} (hν : ν ∈ extTorusModes k) :
    2 * extMinSlope k ≤ |deriv (extPhaseDetuning η k ν) cq| := by
  classical
  obtain ⟨_, _, _, _, _, _, hRspec_ge1, _, _, _, _, hr_slp_pos, _, _, _, _, _⟩ :=
    extParams_basic hk10
  obtain ⟨_, _, hS_props, hS_l1⟩ := extTorusModes_props k
  let K := k + 3
  let D : ℕ := 2 ^ K
  let q_eqv := qubitConfigFin K
  let eqv_fin := Fintype.equivFin (FiniteQubitConfiguration (Fin ((k + 1) + 2)))
  let x_cq := extCoordMap k (Function.update η (terminalCoordinate k) cq)
  let c_fin := extLiftToFin k ν
  have hc_mem_S : c_fin ∈ extSlopeModes k := Finset.mem_image.mpr ⟨ν, hν, rfl⟩
  obtain ⟨hbal_c, hne_c⟩ := hS_props c_fin hc_mem_S
  have hnot_sub : ¬ ‖MvPolynomial.eval (fun a => (x_cq a : ℂ))
      (pauliTerminalSlopePolynomial k c_fin)‖ <
      ‖lexHeadCoefficient (pauliTerminalSlopePolynomial k c_fin)‖ *
        extSlopeParam k ^ (pauliTerminalSlopePolynomial k c_fin).totalDegree :=
    fun hlt => hx_not_Slp (mem_iUnion₂.mpr ⟨c_fin, hc_mem_S, hlt⟩)
  push Not at hnot_sub
  have hdeg_c := pauliTerminalSlopePolynomial_totalDegree k c_fin hbal_c hne_c
  dsimp only at hdeg_c
  have hdeg_eq : (pauliTerminalSlopePolynomial k c_fin).totalDegree = extSlopeDeg k := by
    unfold extSlopeDeg extGapDeg
    exact hdeg_c
  rw [hdeg_eq] at hnot_sub
  have hlex1 := one_le_pauliTerminalSlopePolynomial_lexHead k c_fin hbal_c hne_c
  have hr_pow_le : extSlopeParam k ^ extSlopeDeg k ≤
      ‖MvPolynomial.eval (fun a => (x_cq a : ℂ)) (pauliTerminalSlopePolynomial k c_fin)‖ :=
    (le_mul_of_one_le_left (pow_nonneg hr_slp_pos.le _) hlex1).trans hnot_sub
  have hupd_H : pathHamiltonian (pathPauliDisorderShell
      (Function.update η (terminalCoordinate k) cq) (k + 1)) =
      BoundaryField.boundaryHamiltonian η k cq := by
    have hbu := boundary_update η k cq 0
    simp only [hη_zero, sub_zero, add_zero, BoundaryField.boundaryHamiltonian,
      Complex.ofReal_zero, zero_smul] at hbu
    exact hbu
  have hmat_cq : Matrix.reindex q_eqv q_eqv (BoundaryField.boundaryHamiltonian η k cq) =
      spectralEnsembleMatrix (chainPauliFin K) x_cq := by
    rw [← hupd_H]
    exact reindex_pathHamiltonian _
  have hB_re : Matrix.reindex q_eqv.symm q_eqv.symm
      (spectralEnsembleMatrix (chainPauliFin K) x_cq) =
      BoundaryField.boundaryHamiltonian η k cq := by
    ext b1 b2
    simp [← hmat_cq]
  let e_num_cq (j m : Fin D) : ℂ := extOrderedBasis η k cq (q_eqv.symm j) (q_eqv.symm m)
  let E_num_cq (j : Fin D) : ℝ := BoundaryField.orderedBoundaryEnergy η k cq (q_eqv.symm j)
  have heb_num_cq : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin K) x_cq)
      e_num_cq E_num_cq :=
    IsOrthoEigenBasis.ofReindex q_eqv.symm
      (hB_re.symm ▸ isOrthoEigenBasis_extOrderedBasis η k cq)
  have hinj_Eord : Function.Injective (BoundaryField.orderedBoundaryEnergy η k cq) := by
    intro b1 b2 hb
    have hs_inj : Function.Injective (BoundaryField.sortedFieldLevels
        (fun s => (BoundaryField.boundaryHermitian η k s).eigenvalues) cq) :=
      injective_sortedTuple (hinj_cq.comp eqv_fin.symm.injective)
    exact eqv_fin.injective (hs_inj hb)
  have hinj_num_cq : Function.Injective E_num_cq := hinj_Eord.comp q_eqv.symm.injective
  have heval_norm := gaussian_pauli_terminal_slope_resultant_sublevel.2.1 k c_fin x_cq
    heb_num_cq hinj_num_cq
  dsimp only at heval_norm
  rw [heval_norm] at hr_pow_le
  let s_diag (j : Fin D) : ℝ :=
    (finiteComplexInner (e_num_cq j) (BoundaryField.terminalZ k *ᵥ e_num_cq j)).re
  have hZ_herm : (SpinExtension.lastPauli (k + 2) 2).IsHermitian := by
    rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
  have hs_eq_deriv (j : Fin D) :
      s_diag j = deriv (fun u => BoundaryField.orderedBoundaryEnergy η k u (q_eqv.symm j)) cq := by
    obtain ⟨_, hd1_cq, _⟩ := affine_sortedFieldLevels_first_and_second_deriv
      (isSelfAdjoint_pathHamiltonian _).isHermitian hZ_herm
      (BoundaryField.boundaryHermitian η k) hinj_cq (eqv_fin (q_eqv.symm j))
    refine Eq.trans ?_ hd1_cq.symm
    dsimp only [s_diag, e_num_cq]
    unfold extOrderedBasis
    exact congrArg Complex.re
      (quadForm_reindex_eq_conjUnitary_diag (BoundaryField.boundaryHermitian η k cq) q_eqv _)
  have hξ_eq (y : ℝ) : extPhaseDetuning η k ν y =
      -∑ b : Fin K → Bool,
        (BoundaryField.liftPacket (extAnchor K) ν b : ℝ) *
          BoundaryField.orderedBoundaryEnergy η k y b := by
    unfold extPhaseDetuning
    rw [← BoundaryField.lift_energy]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rfl
  have hξ'_cq_val : |deriv (extPhaseDetuning η k ν) cq| =
      |∑ i : Fin D, (c_fin i : ℝ) * s_diag i| := by
    have hE_ana (b : Fin K → Bool) :
        AnalyticAt ℝ (fun u => BoundaryField.orderedBoundaryEnergy η k u b) cq :=
      BoundaryField.sortedFieldLevels_analytic
        (isSelfAdjoint_pathHamiltonian _).isHermitian hZ_herm
        (BoundaryField.boundaryHermitian η k) hinj_cq (eqv_fin b)
    have hd_sum : HasDerivAt (extPhaseDetuning η k ν)
        (-∑ b : Fin K → Bool,
          (BoundaryField.liftPacket (extAnchor K) ν b : ℝ) *
            deriv (fun u => BoundaryField.orderedBoundaryEnergy η k u b) cq) cq := by
      rw [funext hξ_eq]
      exact (HasDerivAt.fun_sum fun b _ =>
        ((hE_ana b).differentiableAt.hasDerivAt.const_mul _)).neg
    rw [hd_sum.deriv, abs_neg]
    congr 1
    simp_rw [hs_eq_deriv]
    exact (Equiv.sum_comp q_eqv.symm
      (fun b => (BoundaryField.liftPacket (extAnchor K) ν b : ℝ) *
        deriv (fun u => BoundaryField.orderedBoundaryEnergy η k u b) cq)).symm
  have hvand_le : (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a,
      |E_num_cq a - E_num_cq b|) ^ D.factorial ≤
      (2 * extSpecCap k) ^ extSlopeDeg k := by
    have hinner (a : Fin D) :
        (∏ b ∈ Finset.univ.erase a, |E_num_cq a - E_num_cq b|) ≤
          (2 * extSpecCap k) ^ (D - 1) := by
      calc (∏ b ∈ Finset.univ.erase a, |E_num_cq a - E_num_cq b|)
          ≤ ∏ _b ∈ Finset.univ.erase a, (2 * extSpecCap k) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun b _ =>
              (abs_sub _ _).trans (by linarith [hE_le (q_eqv.symm a), hE_le (q_eqv.symm b)])
        _ = (2 * extSpecCap k) ^ (D - 1) := by simp [D]
    have houter : (∏ a : Fin D, ∏ b ∈ Finset.univ.erase a, |E_num_cq a - E_num_cq b|) ≤
        (2 * extSpecCap k) ^ (D * (D - 1)) := by
      refine (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
        fun a _ => hinner a).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (D - 1) D]
    refine (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
      houter D.factorial).trans_eq ?_
    unfold extSlopeDeg extGapDeg
    dsimp only [D, K]
    rw [← pow_mul]
    congr 1; ring
  have hperm_le : (∏ σ : Equiv.Perm (Fin D), |∑ i : Fin D, (c_fin i : ℝ) * s_diag (σ i)|) ≤
      |deriv (extPhaseDetuning η k ν) cq| *
        (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.factorial - 1) := by
    let Fp (σ : Equiv.Perm (Fin D)) := |∑ i : Fin D, (c_fin i : ℝ) * s_diag (σ i)|
    have hFp_le (σ : Equiv.Perm (Fin D)) : Fp σ ≤ 2 * (D : ℝ) * (extFejerCutoff k : ℝ) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans
        (hS_l1 ν hν)
      rw [abs_mul]
      have hv1 : finiteComplexInner (e_num_cq (σ i)) (e_num_cq (σ i)) = 1 := by
        simpa using heb_num_cq.orth (σ i) (σ i)
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_terminalZ_expectation_le_one k hv1)
    have herase : (∏ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin D)), Fp σ) ≤
        (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.factorial - 1) := by
      refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun σ _ => hFp_le σ).trans_eq ?_
      simp [Fintype.card_perm, D]
    rw [← Finset.mul_prod_erase Finset.univ Fp (Finset.mem_univ 1)]
    have h1_eq : Fp 1 = |deriv (extPhaseDetuning η k ν) cq| := by rw [hξ'_cq_val]; rfl
    rw [h1_eq]
    exact mul_le_mul_of_nonneg_left herase (abs_nonneg _)
  have h2R_pos : 0 < (2 * extSpecCap k) ^ extSlopeDeg k :=
    pow_pos (by linarith only [hRspec_ge1]) _
  have h2DM_pos : 0 < (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.factorial - 1) := by
    have hM_pos : 0 < (extFejerCutoff k : ℝ) := by unfold extFejerCutoff; positivity
    exact pow_pos (mul_pos (mul_pos two_pos (by dsimp only [D]; positivity)) hM_pos) _
  have htot_le : extSlopeParam k ^ extSlopeDeg k ≤
      |deriv (extPhaseDetuning η k ν) cq| *
        ((2 * extSpecCap k) ^ extSlopeDeg k *
          (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.factorial - 1)) := by
    have hm := mul_le_mul hvand_le hperm_le
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) h2R_pos.le
    exact hr_pow_le.trans (hm.trans_eq (by ring))
  unfold extMinSlope
  dsimp only [D, K] at h2DM_pos htot_le ⊢
  have hden_pos : 0 < 2 * (2 * extSpecCap k) ^ extSlopeDeg k *
      (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ ((2 ^ (k + 3)).factorial - 1) :=
    mul_pos (mul_pos two_pos h2R_pos) h2DM_pos
  rw [← mul_div_assoc, div_le_iff₀ hden_pos]
  linarith only [htot_le, show |deriv (extPhaseDetuning η k ν) cq| *
      (2 * (2 * extSpecCap k) ^ extSlopeDeg k *
        (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ ((2 ^ (k + 3)).factorial - 1)) =
    2 * (|deriv (extPhaseDetuning η k ν) cq| *
      ((2 * extSpecCap k) ^ extSlopeDeg k *
        (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ ((2 ^ (k + 3)).factorial - 1))) by ring]

private theorem extMicroCell_capture_measure_le {k : ℕ} (hk10 : 10 ≤ k)
    (hc0_fourth : ∀ {H : Reg (k + 3)} {E : (Fin (k + 3) → Bool) → ℝ}
      {e : (Fin (k + 3) → Bool) → (Fin (k + 3) → Bool) → ℂ},
      IsOrthoEigenBasis H e E → Function.Injective E → ∀ r : Fin (k + 3) → Bool,
        fejerCaptureZeroMode H E r (2 ^ (k + 3) / (32 * (k + 3 + 1))) ≤
          (1 / 4 : ℝ) ^ (2 ^ (k + 3) : ℕ))
    {η : PathPauliDisorder} (hη_zero : η (terminalCoordinate k) = 0)
    {t_obs a b cq : ℝ} (ht_obs_ge : explicitExteriorThreshold k ≤ t_obs)
    (hab : a ≤ b) (hba : b - a = 2 * (extBoxRadius k / (extMicroGridCount k : ℝ)))
    (hc_in_I : cq ∈ Icc a b)
    (hc_not_Bad : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉ extBadIdx k)
    (hH_norm : ∀ y ∈ Icc a b,
      ‖BoundaryField.boundaryHamiltonian η k y‖ ≤ extSpecCap k ∧
      ∀ b', |BoundaryField.orderedBoundaryEnergy η k y b'| ≤ extSpecCap k) :
    ∃ Bcell : Set ℝ,
      (∀ y ∈ Icc a b,
        HasProjectiveCircuitApproximation (k + 3) (9 / 80) (2 ^ (k + 3) / (32 * (k + 3 + 1)))
          (unitaryEvolution (BoundaryField.boundaryHamiltonian η k y) t_obs) → y ∈ Bcell) ∧
      (gaussianReal 0 1).real Bcell ≤
        (1 / 4 : ℝ) ^ (2 ^ (k + 3) : ℕ) * (gaussianReal 0 1).real (Icc a b) +
          (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (k + 3) : ℕ) *
            ((2 + Real.sqrt 2 * extCurvCap k / extMinSlope k) /
              (explicitExteriorThreshold k * extMinSlope k)) := by
  obtain ⟨_, _, _, _, _, _, hRspec_ge1, hr_gap_pos, _, hγ_pos, hγ_le1,
    _, _, hm_min_pos, hκ_nn, _, hT_one⟩ := extParams_basic hk10
  obtain ⟨hτ_pos, h6τ_le, h2κτ_le, hfrz_τ_lt⟩ := extMicroGrid_step_bounds hk10
  obtain ⟨hΛ_card, _, _, hS_l1⟩ := extTorusModes_props k
  let K := k + 3
  let D : ℕ := 2 ^ K
  let s := D / (32 * (K + 1))
  let r_anc := extAnchor K
  let τ_frz := extBoxRadius k / (extMicroGridCount k : ℝ)
  let eqv_fin := Fintype.equivFin (Fin K → Bool)
  let H₀ : Reg K := pathHamiltonian (pathPauliDisorderShell η (k + 1))
  let Z_last : Reg K := SpinExtension.lastPauli (k + 2) 2
  have hH₀_herm : H₀.IsHermitian := (isSelfAdjoint_pathHamiltonian _).isHermitian
  have hZ_herm : Z_last.IsHermitian := by
    dsimp only [Z_last]; rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
  have hZ_sq : Z_last * Z_last = 1 := SpinExtension.lastPauli_square (k + 2) 2
  have hZ_norm : ‖Z_last‖ ≤ 1 := by
    dsimp only [Z_last]; rw [SpinExtension.lastPauli_word, norm_finitePauliMatrix]
  have hH_herm (y : ℝ) : (H₀ + (y : ℂ) • Z_last).IsHermitian :=
    BoundaryField.boundaryHermitian η k y
  have hx_not_Gap : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉ extBadGap k :=
    fun hg => hc_not_Bad (Or.inl (Or.inr hg))
  have hx_not_Slp : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉ extBadSlp k :=
    fun hs => hc_not_Bad (Or.inr hs)
  have hupd_H_cq : pathHamiltonian (pathPauliDisorderShell
      (Function.update η (terminalCoordinate k) cq) (k + 1)) =
      BoundaryField.boundaryHamiltonian η k cq := by
    have hbu := boundary_update η k cq 0
    simp only [hη_zero, sub_zero, add_zero, BoundaryField.boundaryHamiltonian,
      Complex.ofReal_zero, zero_smul] at hbu
    exact hbu
  have hmat_cq : Matrix.reindex (qubitConfigFin K) (qubitConfigFin K)
      (BoundaryField.boundaryHamiltonian η k cq) =
      spectralEnsembleMatrix (chainPauliFin K)
        (extCoordMap k (Function.update η (terminalCoordinate k) cq)) := by
    rw [← hupd_H_cq]; exact reindex_pathHamiltonian _
  have hgap_ord_cq : ∀ i_f j_f : Fin (Fintype.card (Fin K → Bool)), i_f ≠ j_f →
      2 * extMinGap k ≤ |BoundaryField.sortedFieldLevels (fun s => (hH_herm s).eigenvalues) cq i_f -
        BoundaryField.sortedFieldLevels (fun s => (hH_herm s).eigenvalues) cq j_f| :=
    sortedFieldLevels_gap_of_discriminant_ge (by omega : 1 ≤ k + 3)
      (BoundaryField.boundaryHamiltonian η k) hH_herm hRspec_ge1 hr_gap_pos
      (hH_norm cq hc_in_I).1 hmat_cq (le_of_not_gt hx_not_Gap)
  have hlen_q : b - a ≤ extMinGap k / 3 := by rw [hba]; linarith only [h6τ_le]
  have hboot := bootstrap_gap_and_lipschitz_on_Icc H₀ Z_last hH₀_herm hZ_herm hZ_sq hH_herm
    hc_in_I hγ_pos hlen_q hgap_ord_cq
  have hfrz_q (y : ℝ) (hy : y ∈ Icc a b) :
      Function.Injective (BoundaryField.orderedBoundaryEnergy η k y) ∧
      ∀ u, ‖physicalPacket (BoundaryField.boundaryHamiltonian η k y)
          (BoundaryField.orderedBoundaryEnergy η k y) r_anc u -
        physicalPacket (BoundaryField.boundaryHamiltonian η k cq)
          (BoundaryField.orderedBoundaryEnergy η k cq) r_anc u‖ < 1 / 160 := by
    obtain ⟨hinj_y, hgap_y, hlip_y⟩ := hboot y hy
    have hinj_Eord : Function.Injective (BoundaryField.orderedBoundaryEnergy η k y) := by
      intro b1 b2 hb
      have hs_inj : Function.Injective
          (BoundaryField.sortedFieldLevels (fun s => (hH_herm s).eigenvalues) y) :=
        injective_sortedTuple (hinj_y.comp eqv_fin.symm.injective)
      exact eqv_fin.injective (hs_inj hb)
    refine ⟨hinj_Eord, fun u => ?_⟩
    obtain ⟨hHy_norm, hEy_le⟩ := hH_norm y hy
    obtain ⟨hHcq_norm, hEcq_le⟩ := hH_norm cq hc_in_I
    have hyc_abs : |y - cq| ≤ 2 * τ_frz := by
      rw [abs_le]
      exact ⟨by linarith only [hy.1, hc_in_I.2, hba], by linarith only [hy.2, hc_in_I.1, hba]⟩
    have hlip_pkt := norm_physicalPacket_lipschitz_affine H₀ Z_last hZ_norm hRspec_ge1
      hγ_pos hγ_le1 hHy_norm hHcq_norm hEy_le hEcq_le
      (fun b1 b2 hb => hgap_y (eqv_fin b1) (eqv_fin b2) (eqv_fin.injective.ne hb))
      (fun b1 b2 hb => (hboot cq hc_in_I).2.1 (eqv_fin b1) (eqv_fin b2) (eqv_fin.injective.ne hb))
      (fun b => hlip_y (eqv_fin b)) r_anc u
    have hstep_le : (D : ℝ) * ((D : ℝ) * ((2 * extSpecCap k + 1) / extMinGap k) ^ D *
        ((6 * extSpecCap k / extMinGap k ^ 2) * |y - cq|)) < 1 / 160 := by
      have hfac_nn : 0 ≤ (2 * extSpecCap k + 1) / extMinGap k :=
        div_nonneg (by linarith only [hRspec_ge1]) hγ_pos.le
      have h6_nn : 0 ≤ 6 * extSpecCap k / extMinGap k ^ 2 :=
        div_nonneg (by linarith only [hRspec_ge1]) (sq_nonneg _)
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyc_abs h6_nn)
          (mul_nonneg (Nat.cast_nonneg D) (pow_nonneg hfac_nn D)))
        (Nat.cast_nonneg D)
      exact hm.trans_lt (by simpa only [extLagrangeFac, D, K, τ_frz] using hfrz_τ_lt)
    exact hlip_pkt.trans_lt hstep_le
  have hphase_reg (ν : {i : Fin K → Bool // i ≠ r_anc} → ℤ) (hν : ν ∈ extTorusModes k) :
      ∃ ξ' ξ'' : ℝ → ℝ,
        (∀ y ∈ Icc a b, HasDerivAt (extPhaseDetuning η k ν) (ξ' y) y) ∧
        ContinuousOn ξ' (Icc a b) ∧
        (∀ y ∈ Icc a b, HasDerivAt ξ' (ξ'' y) y) ∧
        ContinuousOn ξ'' (Icc a b) ∧
        (∀ y ∈ Icc a b, extMinSlope k ≤ |ξ' y|) ∧
        (∀ y ∈ Icc a b, |ξ'' y| ≤ extCurvCap k) := by
    let c_cfg := BoundaryField.liftPacket r_anc ν
    have hξ_eq (y : ℝ) : extPhaseDetuning η k ν y =
        -∑ b' : Fin K → Bool, (c_cfg b' : ℝ) * BoundaryField.orderedBoundaryEnergy η k y b' := by
      unfold extPhaseDetuning
      rw [← BoundaryField.lift_energy]
      simp only [mul_neg, Finset.sum_neg_distrib]
      rfl
    have hE_ana (y : ℝ) (hy : y ∈ Icc a b) (b' : Fin K → Bool) :
        AnalyticAt ℝ (fun u => BoundaryField.orderedBoundaryEnergy η k u b') y :=
      BoundaryField.sortedFieldLevels_analytic hH₀_herm hZ_herm hH_herm
        (hboot y hy).1 (eqv_fin b')
    have hξ_ana (y : ℝ) (hy : y ∈ Icc a b) : AnalyticAt ℝ (extPhaseDetuning η k ν) y := by
      rw [funext hξ_eq]
      exact (Finset.analyticAt_fun_sum _ fun b' _ =>
        analyticAt_const.mul (hE_ana y hy b')).neg
    let ξ' := deriv (extPhaseDetuning η k ν)
    let ξ'' := deriv ξ'
    have hd1 (y : ℝ) (hy : y ∈ Icc a b) :
        HasDerivAt (extPhaseDetuning η k ν) (ξ' y) y := (hξ_ana y hy).differentiableAt.hasDerivAt
    have hd2 (y : ℝ) (hy : y ∈ Icc a b) :
        HasDerivAt ξ' (ξ'' y) y := (hξ_ana y hy).deriv.differentiableAt.hasDerivAt
    have hc1 : ContinuousOn ξ' (Icc a b) :=
      fun y hy => (hd2 y hy).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn ξ'' (Icc a b) :=
      fun y hy => (hξ_ana y hy).deriv.deriv.continuousAt.continuousWithinAt
    have hcurv (y : ℝ) (hy : y ∈ Icc a b) : |ξ'' y| ≤ extCurvCap k := by
      have hξ'_ev : ξ' =ᶠ[𝓝 y]
          (fun u => -∑ b' : Fin K → Bool,
            (c_cfg b' : ℝ) * deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b') u) := by
        obtain ⟨U_nhd, hU_mem, hU_open, hyU⟩ := mem_nhds_iff.mp
          (Filter.eventually_all.mpr fun b' : Fin K → Bool => (hE_ana y hy b').eventually_analyticAt)
        filter_upwards [hU_open.mem_nhds hyU] with u huU
        have hd_sum : HasDerivAt (extPhaseDetuning η k ν)
            (-∑ b' : Fin K → Bool,
              (c_cfg b' : ℝ) * deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b') u) u := by
          rw [funext hξ_eq]
          exact (HasDerivAt.fun_sum fun b' _ =>
            ((hU_mem huU b').differentiableAt.hasDerivAt.const_mul (c_cfg b' : ℝ))).neg
        exact hd_sum.deriv
      have hd2_sum : HasDerivAt
          (fun u => -∑ b' : Fin K → Bool,
            (c_cfg b' : ℝ) * deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b') u)
          (-∑ b' : Fin K → Bool,
            (c_cfg b' : ℝ) * deriv (deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b')) y) y :=
        (HasDerivAt.fun_sum fun b' _ =>
          ((hE_ana y hy b').deriv.differentiableAt.hasDerivAt.const_mul (c_cfg b' : ℝ))).neg
      have hξ''_val : ξ'' y =
          -∑ b' : Fin K → Bool,
            (c_cfg b' : ℝ) * deriv (deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b')) y :=
        hξ'_ev.deriv_eq.trans hd2_sum.deriv
      rw [hξ''_val, abs_neg]
      have hb_curv (b' : Fin K → Bool) :
          |deriv (deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b')) y| ≤
            2 / extMinGap k :=
        abs_second_deriv_ordered_le H₀ Z_last hH₀_herm hZ_herm hZ_sq hH_herm hγ_pos
          (hboot y hy).1 (hboot y hy).2.1 (eqv_fin b')
      have hl1 : (∑ b' : Fin K → Bool, |(c_cfg b' : ℝ)|) ≤
          2 * (D : ℝ) * (extFejerCutoff k : ℝ) := by
        have h1 := hS_l1 ν hν
        unfold extLiftToFin at h1
        rwa [Equiv.sum_comp (qubitConfigFin K).symm (fun b' => |(c_cfg b' : ℝ)|)] at h1
      calc |∑ b' : Fin K → Bool,
            (c_cfg b' : ℝ) * deriv (deriv (fun v => BoundaryField.orderedBoundaryEnergy η k v b')) y|
          ≤ ∑ b' : Fin K → Bool, |(c_cfg b' : ℝ)| * (2 / extMinGap k) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_curv b') (abs_nonneg _))
        _ = (∑ b' : Fin K → Bool, |(c_cfg b' : ℝ)|) * (2 / extMinGap k) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) * (2 / extMinGap k) :=
            mul_le_mul_of_nonneg_right hl1 (div_nonneg two_pos.le hγ_pos.le)
        _ = extCurvCap k := by unfold extCurvCap; dsimp only [D, K]; ring
    have hξ'_cq : 2 * extMinSlope k ≤ |ξ' cq| :=
      extOrderedBasis_slope_lower hk10 hη_zero hx_not_Slp (hH_norm cq hc_in_I).2
        (hboot cq hc_in_I).1 hν
    have hlo_all (y : ℝ) (hy : y ∈ Icc a b) : extMinSlope k ≤ |ξ' y| := by
      have hmvt_ξ' : |ξ' y - ξ' cq| ≤ extCurvCap k * |y - cq| := by
        rcases le_total cq y with hcy | hyc
        · have hsub_I : Icc cq y ⊆ Icc a b :=
            fun z hz => ⟨hc_in_I.1.trans hz.1, hz.2.trans hy.2⟩
          have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun z hz => (hd2 z (hsub_I hz)).hasDerivWithinAt)
            (fun z hz => by rw [Real.norm_eq_abs]; exact hcurv z (hsub_I hz))
            (convex_Icc cq y) (left_mem_Icc.mpr hcy) (right_mem_Icc.mpr hcy)
          simpa [Real.norm_eq_abs] using hm
        · have hsub_I : Icc y cq ⊆ Icc a b :=
            fun z hz => ⟨hy.1.trans hz.1, hz.2.trans hc_in_I.2⟩
          have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun z hz => (hd2 z (hsub_I hz)).hasDerivWithinAt)
            (fun z hz => by rw [Real.norm_eq_abs]; exact hcurv z (hsub_I hz))
            (convex_Icc y cq) (right_mem_Icc.mpr hyc) (left_mem_Icc.mpr hyc)
          simpa [Real.norm_eq_abs] using hm
      have hyc_le : |y - cq| ≤ 2 * τ_frz := by
        rw [abs_le]
        exact ⟨by linarith only [hy.1, hc_in_I.2, hba], by linarith only [hy.2, hc_in_I.1, hba]⟩
      have hdiff_le : |ξ' y - ξ' cq| ≤ extMinSlope k :=
        hmvt_ξ'.trans ((mul_le_mul_of_nonneg_left hyc_le hκ_nn).trans (by linarith only [h2κτ_le]))
      have htri := abs_sub_le (ξ' cq) (ξ' y) 0
      rw [sub_zero, sub_zero, abs_sub_comm (ξ' cq)] at htri
      linarith only [hξ'_cq, hdiff_le, htri]
    exact ⟨ξ', ξ'', hd1, hc1, hd2, hc2, hlo_all, hcurv⟩
  obtain ⟨_, _, _, hd_norm_cq, hmaj_cq⟩ :=
    explicit_fejer_convolution_majorant_packetCapture.1 (s := s)
      (isOrthoEigenBasis_extOrderedBasis η k cq) (hfrz_q cq hc_in_I).1 r_anc
  have hc0_le_fourth : fejerCaptureZeroMode (BoundaryField.boundaryHamiltonian η k cq)
      (BoundaryField.orderedBoundaryEnergy η k cq) r_anc s ≤ (1 / 4 : ℝ) ^ D :=
    hc0_fourth (isOrthoEigenBasis_extOrderedBasis η k cq) (hfrz_q cq hc_in_I).1 r_anc
  let c0_cq := fejerCaptureZeroMode (BoundaryField.boundaryHamiltonian η k cq)
    (BoundaryField.orderedBoundaryEnergy η k cq) r_anc s
  let d_cq := fejerCaptureModeCoeff (extFejerCutoff k)
    (BoundaryField.boundaryHamiltonian η k cq)
    (BoundaryField.orderedBoundaryEnergy η k cq) r_anc s
  let Ψ_cq (y : ℝ) : ℝ :=
    c0_cq + ∑ ν ∈ extTorusModes k,
      (d_cq ν * Complex.exp (((t_obs * extPhaseDetuning η k ν y : ℝ) : ℂ) * Complex.I)).re
  have hΨ_eq_torus (y : ℝ) : Ψ_cq y = c0_cq + ∑ ν ∈ extTorusModes k,
      (d_cq ν * UnitAddTorus.mFourier ν
        (finiteClockPhasePoint
          (projectiveFrequency (fun b => -BoundaryField.orderedBoundaryEnergy η k y b) r_anc)
          t_obs)).re := by
    dsimp only [Ψ_cq]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mFourier_finiteClockPhasePoint]
    rfl
  have hΨ_nn (y : ℝ) : 0 ≤ Ψ_cq y := by
    rw [hΨ_eq_torus]
    exact (indicator_nonneg (fun _ _ => zero_le_one) _).trans
      (hmaj_cq (finiteClockPhasePoint
        (projectiveFrequency (fun b => -BoundaryField.orderedBoundaryEnergy η k y b) r_anc) t_obs))
  refine ⟨Icc a b ∩ {y | 1 ≤ Ψ_cq y}, ?_, ?_⟩
  · intro y hy hyfit
    refine ⟨hy, ?_⟩
    obtain ⟨hinj_y, hfr_y⟩ := hfrz_q y hy
    let u_y := finiteClockPhasePoint
      (projectiveFrequency (fun b => -BoundaryField.orderedBoundaryEnergy η k y b) r_anc) t_obs
    let anc := anchorPhase (BoundaryField.orderedBoundaryEnergy η k y) r_anc t_obs
    have hanc_norm : ‖anc‖ = 1 := by simp [anc, anchorPhase, Complex.norm_exp]
    have hanc_ne : anc ≠ 0 := fun h => by simp [h] at hanc_norm
    rw [evolution_eq_physicalPacket
      (isOrthoEigenBasis_extOrderedBasis η k y) hinj_y r_anc t_obs] at hyfit
    have hraw := move_phase (a := anc⁻¹) (by rw [norm_inv, hanc_norm, inv_one]) hyfit
    change HasProjectiveCircuitApproximation K (9 / 80) s
      (anc⁻¹ • anc • physicalPacket (BoundaryField.boundaryHamiltonian η k y)
        (BoundaryField.orderedBoundaryEnergy η k y) r_anc u_y) at hraw
    rw [smul_smul, inv_mul_cancel₀ hanc_ne, one_smul] at hraw
    have hmem19 : u_y ∈ packetCapture (BoundaryField.boundaryHamiltonian η k cq)
        (BoundaryField.orderedBoundaryEnergy η k cq) r_anc s (19 / 160) :=
      transfer_capture hraw
        ((hfr_y u_y).trans_eq (by norm_num : (1 / 160 : ℝ) = 19 / 160 - 9 / 80))
    have hind := hmaj_cq u_y
    rw [indicator_of_mem hmem19] at hind
    change 1 ≤ Ψ_cq y
    rw [hΨ_eq_torus y]
    exact hind
  · exact gaussianReal_fejerCell_le (extTorusModes k) hΛ_card hab hT_one ht_obs_ge
      hm_min_pos hκ_nn hc0_le_fourth d_cq hd_norm_cq (extPhaseDetuning η k) hphase_reg hΨ_nn

private theorem explicit_exterior_gridHit_measure_le :
    ∀ᶠ k : ℕ in atTop,
      ∀ (o_ext t : PathPauliDisorder → ℝ), Measurable o_ext → Measurable t →
        (∀ η, explicitExteriorThreshold k ≤ o_ext η + t η) →
        pathPauliDisorderLaw (gridHit k (o_ext ∘ eraseTerminal k) t) ≤
          ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) := by
  classical
  refine (((tendsto_add_atTop_nat 3).eventually
    explicit_fejer_convolution_majorant_packetCapture.2).and
    (eventually_ge_atTop 10)).mono fun k ⟨⟨_hfc_sixth, hc0_fourth⟩, hk10⟩ => ?_
  intro o_ext t ho_ext ht hthr
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw; infer_instance
  obtain ⟨_, _, _, hN_pos, hMgrid_pos, hR0_ge1, _, _, _, _, _, _, _,
    hm_min_pos, hκ_nn, hε_osc_pos, hT_one⟩ := extParams_basic hk10
  obtain ⟨hτ_pos, _, _, _⟩ := extMicroGrid_step_bounds hk10
  obtain ⟨hBadIdx_meas, hBad_prob⟩ := extBadIdx_measure_le hk10
  let K := k + 3
  let D : ℕ := 2 ^ K
  let s := D / (32 * (K + 1))
  let L_grid := 2 ^ D + 1
  let hmp_coord := gaussian_pauli_prefix_coordinates_law (k + 1)
  let BadDis : Set PathPauliDisorder := extCoordMap k ⁻¹' extBadIdx k
  have hBadDis_meas : MeasurableSet BadDis := hBadIdx_meas.preimage hmp_coord.measurable
  let G_cell (i : Fin L_grid) : Set PathPauliDisorder :=
    {ω | HasProjectiveCircuitApproximation K (9 / 80) s
      (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
        (o_ext (eraseTerminal k ω) + (t (eraseTerminal k ω) + (i.val : ℝ))))}
  have hG_meas (i : Fin L_grid) : MeasurableSet (G_cell i) := by
    let t_tot (ω : PathPauliDisorder) : ℝ :=
      o_ext (eraseTerminal k ω) + (t (eraseTerminal k ω) + (i.val : ℝ))
    have ht_tot : Measurable t_tot :=
      (ho_ext.comp (continuous_eraseTerminal k).measurable).add
        ((ht.comp (continuous_eraseTerminal k).measurable).add_const _)
    have hdist_m := (PrescribedTimes.continuous_distance (k + 1) s).measurable.comp
      (hmp_coord.measurable.prodMk ht_tot)
    have heq : G_cell i =
        {ω | PrescribedTimes.pathGateDistance (k + 1) s (extCoordMap k ω) (t_tot ω) ≤ 9 / 80} := by
      ext ω
      dsimp only [G_cell, t_tot, mem_setOf_eq, PrescribedTimes.pathGateDistance]
      unfold extCoordMap
      rw [PrescribedTimes.numberedGenerator_shell]
      exact hasProjectiveCircuitApproximation_iff_infDist _ s (9 / 80)
    rw [heq]
    exact measurableSet_le hdist_m measurable_const
  have hcell_good_le (i : Fin L_grid) :
      pathPauliDisorderLaw (G_cell i \ BadDis) ≤
        ENNReal.ofReal ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D) := by
    let i_term := terminalCoordinate k
    let R_upd (p : PathPauliDisorder × ℝ) := Function.update p.1 i_term p.2
    have hR_mp : MeasurePreserving R_upd (pathPauliDisorderLaw.prod (gaussianReal 0 1))
        pathPauliDisorderLaw := resample_preserving (gaussianReal 0 1) i_term
    let Ev := G_cell i \ BadDis
    have hEv_meas : MeasurableSet Ev := (hG_meas i).diff hBadDis_meas
    have hpre_prod : pathPauliDisorderLaw Ev =
        ∫⁻ ω, (gaussianReal 0 1) {y : ℝ | Function.update ω i_term y ∈ Ev} ∂pathPauliDisorderLaw :=
      (hR_mp.measure_preimage hEv_meas.nullMeasurableSet).symm.trans
        (Measure.prod_apply (hEv_meas.preimage hR_mp.measurable))
    rw [hpre_prod]
    suffices hfiber : ∀ ω : PathPauliDisorder,
        (gaussianReal 0 1).real {y : ℝ | Function.update ω i_term y ∈ Ev} ≤
          (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D by
      have hle_enn (ω : PathPauliDisorder) :
          (gaussianReal 0 1) {y : ℝ | Function.update ω i_term y ∈ Ev} ≤
            ENNReal.ofReal ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hfiber ω)
      exact (lintegral_mono hle_enn).trans_eq (by simp)
    intro ω
    let η := eraseTerminal k ω
    have hη_zero : η (terminalCoordinate k) = 0 := by simp [η, eraseTerminal]
    have hupd_eq (y : ℝ) : Function.update ω i_term y = Function.update η i_term y := by
      simp [η, i_term, eraseTerminal, Function.update_idem]
    let t_obs : ℝ := o_ext η + (t η + (i.val : ℝ))
    have ht_obs_ge : explicitExteriorThreshold k ≤ t_obs := by
      have hbase := hthr η
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      dsimp only [t_obs]; linarith only [hbase, hi0]
    let τ_frz : ℝ := extBoxRadius k / (extMicroGridCount k : ℝ)
    let a_grid (q : Fin (extMicroGridCount k)) : ℝ := -extBoxRadius k + 2 * (q.val : ℝ) * τ_frz
    let b_grid (q : Fin (extMicroGridCount k)) : ℝ :=
      -extBoxRadius k + 2 * ((q.val : ℝ) + 1) * τ_frz
    have hab_grid (q : Fin (extMicroGridCount k)) :
        a_grid q ≤ b_grid q ∧ b_grid q - a_grid q = 2 * τ_frz := by
      dsimp only [a_grid, b_grid]
      exact ⟨by linarith only [hτ_pos], by ring⟩
    have hcover_R0 : ∀ y ∈ Icc (-extBoxRadius k) (extBoxRadius k),
        ∃ q : Fin (extMicroGridCount k), y ∈ Icc (a_grid q) (b_grid q) := by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
      · refine ⟨⟨extMicroGridCount k - 1, Nat.sub_lt hMgrid_pos Nat.one_pos⟩, ?_⟩
        have hb_last : b_grid ⟨extMicroGridCount k - 1, Nat.sub_lt hMgrid_pos Nat.one_pos⟩ =
            extBoxRadius k := by
          dsimp only [b_grid, τ_frz]
          have hm1 : ((extMicroGridCount k - 1 : ℕ) : ℝ) + 1 = (extMicroGridCount k : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hMgrid_pos
          rw [hm1]
          have hne : (extMicroGridCount k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMgrid_pos).ne'
          field_simp [hne]; ring
        refine ⟨?_, hb_last.symm.le⟩
        have ha_le := (hab_grid ⟨extMicroGridCount k - 1, Nat.sub_lt hMgrid_pos Nat.one_pos⟩).1
        rwa [hb_last] at ha_le
      · let q_nat := ⌊(y + extBoxRadius k) / (2 * τ_frz)⌋₊
        have h2τ_pos : 0 < 2 * τ_frz := by linarith only [hτ_pos]
        have hdiv_nn : 0 ≤ (y + extBoxRadius k) / (2 * τ_frz) :=
          div_nonneg (by linarith only [hy.1]) h2τ_pos.le
        have hdiv_lt : (y + extBoxRadius k) / (2 * τ_frz) < (extMicroGridCount k : ℝ) := by
          rw [div_lt_iff₀ h2τ_pos]
          have h2M : (extMicroGridCount k : ℝ) * (2 * τ_frz) = 2 * extBoxRadius k := by
            dsimp only [τ_frz]
            have hne : (extMicroGridCount k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMgrid_pos).ne'
            field_simp [hne]
          linarith only [hy_lt, h2M]
        have hq_lt : q_nat < extMicroGridCount k := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
        refine ⟨⟨q_nat, hq_lt⟩, ?_⟩
        have hlo := (le_div_iff₀ h2τ_pos).mp (Nat.floor_le hdiv_nn)
        have hhi := (div_lt_iff₀ h2τ_pos).mp
          (Nat.lt_floor_add_one ((y + extBoxRadius k) / (2 * τ_frz)))
        dsimp only [a_grid, b_grid]
        exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
    let GoodSet : Set ℝ :=
      {y : ℝ | extCoordMap k (Function.update η i_term y) ∉ extBadIdx k ∧ |y| ≤ extBoxRadius k}
    let Q_good : Finset (Fin (extMicroGridCount k)) :=
      Finset.univ.filter fun q => (Icc (a_grid q) (b_grid q) ∩ GoodSet).Nonempty
    have hy_in_GoodSet : ∀ y : ℝ, Function.update ω i_term y ∈ Ev → y ∈ GoodSet := by
      intro y hyEv
      rw [hupd_eq y] at hyEv
      refine ⟨hyEv.2, ?_⟩
      let idx_last : Fin (Fintype.card (ChainLabel K)) :=
        (pathCoeffEquiv (k + 1)).symm (.inl (Fin.last (k + 2), 2))
      have hy_coord : extCoordMap k (Function.update η i_term y) idx_last = y := by
        dsimp only [extCoordMap, idx_last]
        rw [Equiv.apply_symm_apply]
        exact Function.update_self i_term y η
      by_contra! hgt_R0
      apply hyEv.2
      left; left
      exact mem_iUnion.mpr ⟨idx_last, by dsimp only [mem_setOf_eq]; rwa [hy_coord]⟩
    have hq_in_R0 (q : Fin (extMicroGridCount k)) :
        Icc (a_grid q) (b_grid q) ⊆ Icc (-extBoxRadius k) (extBoxRadius k) := by
      intro y hy
      have hlo : -extBoxRadius k ≤ a_grid q := by
        dsimp only [a_grid]
        linarith [mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg q.val)) hτ_pos.le]
      have hhi : b_grid q ≤ extBoxRadius k := by
        dsimp only [b_grid, τ_frz]
        have hq1 : (q.val : ℝ) + 1 ≤ (extMicroGridCount k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt q.isLt
        have hmul : 2 * ((q.val : ℝ) + 1) * (extBoxRadius k / (extMicroGridCount k : ℝ)) ≤
            2 * extBoxRadius k := by
          rw [← mul_div_assoc (2 * ((q.val : ℝ) + 1)) (extBoxRadius k) (extMicroGridCount k : ℝ),
            div_le_iff₀ (Nat.cast_pos.mpr hMgrid_pos)]
          nlinarith [zero_le_one.trans hR0_ge1, hq1]
        linarith only [hmul]
      exact ⟨hlo.trans hy.1, hy.2.trans hhi⟩
    by_cases hQ_empty : Q_good = ∅
    · have hempty_set : {y : ℝ | Function.update ω i_term y ∈ Ev} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hyG := hy_in_GoodSet y hy
        obtain ⟨q, hq_mem⟩ := hcover_R0 y (abs_le.mp hyG.2)
        have hq_good : q ∈ Q_good := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨y, hq_mem, hyG⟩⟩
        rw [hQ_empty] at hq_good
        exact Finset.notMem_empty q hq_good
      rw [hempty_set, measureReal_empty]
      positivity
    obtain ⟨q_any, hq_any⟩ := Finset.nonempty_iff_ne_empty.mpr hQ_empty
    obtain ⟨y_any, _, hy_any_good⟩ := (Finset.mem_filter.mp hq_any).2
    have hupd_H (y : ℝ) : pathHamiltonian (pathPauliDisorderShell
        (Function.update η i_term y) (k + 1)) =
        BoundaryField.boundaryHamiltonian η k y := by
      have hbu := boundary_update η k y 0
      simp only [hη_zero, sub_zero, add_zero, BoundaryField.boundaryHamiltonian,
        Complex.ofReal_zero, zero_smul] at hbu
      exact hbu
    have hcoord_le_R0 {y : ℝ} (hy : y ∈ Icc (-extBoxRadius k) (extBoxRadius k))
        (idx : Fin (Fintype.card (ChainLabel K))) :
        |extCoordMap k (Function.update η i_term y) idx| ≤ extBoxRadius k := by
      rcases h : pathCoeffEquiv (k + 1) idx with ⟨s_site, a_dir⟩ | ⟨e_edge, ab_dir⟩
      · by_cases hlast : s_site = Fin.last (k + 2) ∧ a_dir = 2
        · obtain ⟨rfl, rfl⟩ := hlast
          have hval : extCoordMap k (Function.update η i_term y) idx = y := by
            dsimp only [extCoordMap]; rw [h]
            exact Function.update_self i_term y η
          rw [hval]; exact abs_le.mpr hy
        · have hsame : extCoordMap k (Function.update η i_term y) idx =
              extCoordMap k (Function.update η i_term y_any) idx := by
            dsimp only [extCoordMap]; rw [h]
            have hne : (s_site.val, Sum.inl a_dir) ≠ i_term := by
              dsimp only [i_term, terminalCoordinate]
              intro heq
              apply hlast
              exact ⟨Fin.ext (congrArg Prod.fst heq), Sum.inl.inj (congrArg Prod.snd heq)⟩
            change Function.update η i_term y (s_site.val, Sum.inl a_dir) =
              Function.update η i_term y_any (s_site.val, Sum.inl a_dir)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
          rw [hsame]
          by_contra! hgt
          exact hy_any_good.1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨idx, hgt⟩)))
      · have hsame : extCoordMap k (Function.update η i_term y) idx =
            extCoordMap k (Function.update η i_term y_any) idx := by
          dsimp only [extCoordMap]; rw [h]
          have hne : (e_edge.val, Sum.inr ab_dir) ≠ i_term := by
            dsimp only [i_term, terminalCoordinate]; intro hc; exact nomatch (Prod.mk.inj hc).2
          change Function.update η i_term y (e_edge.val, Sum.inr ab_dir) =
            Function.update η i_term y_any (e_edge.val, Sum.inr ab_dir)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
        rw [hsame]
        by_contra! hgt
        exact hy_any_good.1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨idx, hgt⟩)))
    have hH_norm_Rspec {y : ℝ} (hy : y ∈ Icc (-extBoxRadius k) (extBoxRadius k)) :
        ‖BoundaryField.boundaryHamiltonian η k y‖ ≤ extSpecCap k ∧
        ∀ b', |BoundaryField.orderedBoundaryEnergy η k y b'| ≤ extSpecCap k := by
      have hgen : BoundaryField.boundaryHamiltonian η k y =
          numberedGenerator (k + 1) (extCoordMap k (Function.update η i_term y)) := by
        rw [← hupd_H y]
        exact (numberedGenerator_shell _).symm
      have hnorm_le : ‖BoundaryField.boundaryHamiltonian η k y‖ ≤ extSpecCap k := by
        rw [hgen, numberedGenerator]
        refine (norm_sum_le _ _).trans ?_
        have hterm (l : PathLabel (k + 1)) :
            ‖(extCoordMap k (Function.update η i_term y) ((pathCoeffEquiv (k + 1)).symm l) : ℂ) •
              finitePauliMatrix (pathWord l)‖ ≤ extBoxRadius k := by
          rw [norm_smul, norm_finitePauliMatrix, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hcoord_le_R0 hy _
        refine (Finset.sum_le_sum fun l _ => hterm l).trans_eq ?_
        have hcard_pl : Fintype.card (PathLabel (k + 1)) = 12 * (k + 3) - 9 := by
          rw [← Fintype.card_congr (pathCoeffEquiv (k + 1)), card_prefixIndex (k + 1)]
          omega
        unfold extSpecCap
        simp [hcard_pl]
      refine ⟨hnorm_le, fun b' => ?_⟩
      unfold BoundaryField.orderedBoundaryEnergy BoundaryField.sortedFieldLevels
      exact abs_sortedTuple_le (fun j =>
        (abs_hermitian_eigenvalues_le_opNorm (BoundaryField.boundaryHermitian η k y) _).trans
          hnorm_le) _
    let c_wit (q : Fin (extMicroGridCount k)) : ℝ :=
      if h : (Icc (a_grid q) (b_grid q) ∩ GoodSet).Nonempty then h.some else a_grid q
    have hc_wit_spec {q : Fin (extMicroGridCount k)} (hq : q ∈ Q_good) :
        c_wit q ∈ Icc (a_grid q) (b_grid q) ∧ c_wit q ∈ GoodSet := by
      have hne := (Finset.mem_filter.mp hq).2
      simpa only [c_wit, dif_pos hne, Set.mem_inter_iff] using hne.some_mem
    have hex_cell (q : {q // q ∈ Q_good}) :=
      extMicroCell_capture_measure_le hk10 hc0_fourth hη_zero ht_obs_ge
        (hab_grid q.1).1 (hab_grid q.1).2 (hc_wit_spec q.2).1 (hc_wit_spec q.2).2.1
        (fun y hy => hH_norm_Rspec (hq_in_R0 q.1 hy))
    choose Bcell_f hBcell_f using hex_cell
    have hsub_Bcells : {y : ℝ | Function.update ω i_term y ∈ Ev} ⊆
        ⋃ q : {q // q ∈ Q_good}, Bcell_f q := by
      intro y hyEv
      have hyG := hy_in_GoodSet y hyEv
      obtain ⟨q, hq_mem⟩ := hcover_R0 y (abs_le.mp hyG.2)
      have hq_in : q ∈ Q_good := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨y, hq_mem, hyG⟩⟩
      refine mem_iUnion.mpr ⟨⟨q, hq_in⟩, (hBcell_f ⟨q, hq_in⟩).1 y hq_mem ?_⟩
      have hfit := hyEv.1
      dsimp only [G_cell, mem_setOf_eq] at hfit
      have herase_upd : eraseTerminal k (Function.update ω i_term y) = η := by
        simp [η, eraseTerminal, i_term, Function.update_idem]
      rw [herase_upd, hupd_eq y, hupd_H y] at hfit
      exact hfit
    have hsum_Icc_le_one :
        (∑ q ∈ Q_good, (gaussianReal 0 1).real (Icc (a_grid q) (b_grid q))) ≤ 1 := by
      have hIcc_eq_Ioc (q : Fin (extMicroGridCount k)) :
          (gaussianReal 0 1).real (Icc (a_grid q) (b_grid q)) =
            (gaussianReal 0 1).real (Ioc (a_grid q) (b_grid q)) := by
        have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
        have hsing : (gaussianReal 0 1) {a_grid q} = 0 := hac (measure_singleton _)
        have hm_eq : (gaussianReal 0 1) (Icc (a_grid q) (b_grid q)) =
            (gaussianReal 0 1) (Ioc (a_grid q) (b_grid q)) := by
          apply le_antisymm
          · rw [← Set.Ioc_union_left (hab_grid q).1]
            exact (measure_union_le _ _).trans_eq (by rw [hsing, add_zero])
          · exact measure_mono Ioc_subset_Icc_self
        simp only [Measure.real, hm_eq]
      simp_rw [hIcc_eq_Ioc]
      have hpdisj : (Q_good : Set (Fin (extMicroGridCount k))).PairwiseDisjoint
          (fun q => Ioc (a_grid q) (b_grid q)) := by
        intro q1 _ q2 _ hne
        rw [Function.onFun, Set.disjoint_iff]
        rintro y ⟨hy1, hy2⟩
        rcases lt_trichotomy q1.val q2.val with hlt | heq | hgt
        · have hle : b_grid q1 ≤ a_grid q2 := by
            dsimp only [a_grid, b_grid]
            have hq12 : (q1.val : ℝ) + 1 ≤ (q2.val : ℝ) := by exact_mod_cast hlt
            nlinarith only [hq12, hτ_pos]
          linarith only [hy1.2, hy2.1, hle]
        · exact hne (Fin.ext heq)
        · have hle : b_grid q2 ≤ a_grid q1 := by
            dsimp only [a_grid, b_grid]
            have hq21 : (q2.val : ℝ) + 1 ≤ (q1.val : ℝ) := by exact_mod_cast hgt
            nlinarith only [hq21, hτ_pos]
          linarith only [hy2.2, hy1.1, hle]
      rw [← measureReal_biUnion_finset hpdisj (fun _ _ => measurableSet_Ioc)]
      exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    have hunion_real : (gaussianReal 0 1).real {y : ℝ | Function.update ω i_term y ∈ Ev} ≤
        ∑ q ∈ Q_good.attach, (gaussianReal 0 1).real (Bcell_f q) := by
      have hle_m : (gaussianReal 0 1) {y : ℝ | Function.update ω i_term y ∈ Ev} ≤
          ∑ q : {q // q ∈ Q_good}, (gaussianReal 0 1) (Bcell_f q) :=
        (measure_mono hsub_Bcells).trans (measure_iUnion_fintype_le (gaussianReal 0 1) Bcell_f)
      have hfin_sum : (∑ q : {q // q ∈ Q_good}, (gaussianReal 0 1) (Bcell_f q)) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _).ne
      have hto := (ENNReal.toReal_mono hfin_sum hle_m).trans_eq
        (ENNReal.toReal_sum fun _ _ => measure_ne_top _ _)
      exact hto.trans_eq (by simp [Finset.univ_eq_attach, Measure.real])
    have hcard_Q : (Q_good.card : ℝ) ≤ (extMicroGridCount k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Q_good).trans_eq (Fintype.card_fin _)
    let osc_unit : ℝ := (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
      ((2 + Real.sqrt 2 * extCurvCap k / extMinSlope k) /
        (explicitExteriorThreshold k * extMinSlope k))
    have hosc_sum_le : (Q_good.card : ℝ) * osc_unit ≤ extOscBudget k := by
      have hT_ge_osc : ((extMicroGridCount k : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
          (2 + Real.sqrt 2 * extCurvCap k / extMinSlope k)) /
          (extMinSlope k * extOscBudget k) ≤ explicitExteriorThreshold k := le_max_right _ _
      have hosc_nn : 0 ≤ osc_unit := by
        dsimp only [osc_unit]
        have hnum_nn : 0 ≤ 2 + Real.sqrt 2 * extCurvCap k / extMinSlope k :=
          add_nonneg two_pos.le
            (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hκ_nn) hm_min_pos.le)
        have hden_pos : 0 < explicitExteriorThreshold k * extMinSlope k :=
          mul_pos (zero_lt_one.trans_le hT_one) hm_min_pos
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (div_nonneg hnum_nn hden_pos.le)
      have h1 : (Q_good.card : ℝ) * osc_unit ≤
          ((extMicroGridCount k : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
            (2 + Real.sqrt 2 * extCurvCap k / extMinSlope k)) /
            (explicitExteriorThreshold k * extMinSlope k) :=
        (mul_le_mul_of_nonneg_right hcard_Q hosc_nn).trans_eq (by dsimp only [osc_unit]; ring)
      refine h1.trans ?_
      rw [div_le_iff₀ (mul_pos (zero_lt_one.trans_le hT_one) hm_min_pos)]
      have hm := (div_le_iff₀ (mul_pos hm_min_pos hε_osc_pos)).mp hT_ge_osc
      linarith only [hm,
        show explicitExteriorThreshold k * (extMinSlope k * extOscBudget k) =
          extOscBudget k * (explicitExteriorThreshold k * extMinSlope k) by ring]
    calc (gaussianReal 0 1).real {y : ℝ | Function.update ω i_term y ∈ Ev}
        ≤ ∑ q ∈ Q_good.attach, (gaussianReal 0 1).real (Bcell_f q) := hunion_real
      _ ≤ ∑ q ∈ Q_good.attach,
            ((1 / 4 : ℝ) ^ D * (gaussianReal 0 1).real (Icc (a_grid q.1) (b_grid q.1)) + osc_unit) :=
          Finset.sum_le_sum fun q _ => (hBcell_f q).2
      _ = (1 / 4 : ℝ) ^ D *
            (∑ q ∈ Q_good, (gaussianReal 0 1).real (Icc (a_grid q) (b_grid q))) +
            (Q_good.card : ℝ) * osc_unit := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_attach Q_good
            (fun q => (gaussianReal 0 1).real (Icc (a_grid q) (b_grid q))),
            Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ (1 / 4 : ℝ) ^ D * 1 + extOscBudget k :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_Icc_le_one (by positivity)) hosc_sum_le
      _ = (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D := by unfold extOscBudget; dsimp only [D, K]; ring
  have hgrid_sub : gridHit k (o_ext ∘ eraseTerminal k) t ⊆
      BadDis ∪ ⋃ i : Fin L_grid, (G_cell i \ BadDis) := by
    intro ω ⟨i, hi⟩
    by_cases hbad : ω ∈ BadDis
    · exact Or.inl hbad
    · exact Or.inr (mem_iUnion.mpr ⟨i, hi, hbad⟩)
  have hL_le : (L_grid : ℝ) ≤ 2 * (2 : ℝ) ^ D := by
    have h1 : 1 ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    dsimp only [L_grid]; push_cast; linarith only [h1]
  calc pathPauliDisorderLaw (gridHit k (o_ext ∘ eraseTerminal k) t)
      ≤ pathPauliDisorderLaw BadDis +
          ∑ i : Fin L_grid, pathPauliDisorderLaw (G_cell i \ BadDis) :=
        (measure_mono hgrid_sub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl
            (measure_iUnion_fintype_le pathPauliDisorderLaw fun i => G_cell i \ BadDis)))
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ D) +
          ∑ _i : Fin L_grid, ENNReal.ofReal ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D) :=
        add_le_add hBad_prob (Finset.sum_le_sum fun i _ => hcell_good_le i)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ D + (L_grid : ℝ) * ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ D) := by
        apply ENNReal.ofReal_le_ofReal
        calc (1 / 2 : ℝ) ^ D + (L_grid : ℝ) * ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D)
            ≤ (1 / 2 : ℝ) ^ D + (2 * (2 : ℝ) ^ D) * ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ D) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hL_le (by positivity))
          _ = 4 * (1 / 2 : ℝ) ^ D := by
              rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]; ring

/-- Closed-form `Nat.find`-free exterior threshold and doubly-exponential first wait:
1. Eventually in `k`, for every measurable exterior-selected origin `o_ext : PathPauliDisorder → ℝ`
   and measurable delay `t : PathPauliDisorder → ℝ` satisfying
   `∀ η, explicitExteriorThreshold k ≤ o_ext η + t η`,
   `pathPauliDisorderLaw (gridHit k (o_ext ∘ eraseTerminal k) t) ≤ ENNReal.ofReal (4 * (1 / 2) ^ (2 ^ (k + 3)))`.
2. There exists `C : ℕ` such that for every sequence of measurable `o_k, t_k : PathPauliDisorder → ℝ`,
   almost surely under `pathPauliDisorderLaw`, eventually in `k` (`K = k + 3`, `D = 2 ^ K`),
   `prefixPoint k ω ∈ Ω_rk3(k + 1, (k + 3)⁻²)` and whenever
   `explicitExteriorThreshold k ≤ o_k (eraseTerminal k ω) + t_k (eraseTerminal k ω)`, every budget
   `s ≤ nearHilbertContinuousCircuitBudget K` obeys
   `firstVisit H (o_k (eraseTerminal k ω) + t_k (eraseTerminal k ω)) s (1 / 10) - (o_k (eraseTerminal k ω) + t_k (eraseTerminal k ω)) ∈ Ioc (2 ^ D) (2 ^ (D ^ C))`. -/
theorem explicit_natFindFree_exterior_threshold_and_wait :
    (∀ᶠ k : ℕ in atTop,
      ∀ (o_ext t : PathPauliDisorder → ℝ), Measurable o_ext → Measurable t →
        (∀ η, explicitExteriorThreshold k ≤ o_ext η + t η) →
        pathPauliDisorderLaw (gridHit k (o_ext ∘ eraseTerminal k) t) ≤
          ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ))) ∧
    (∃ C : ℕ, ∀ (o t : ℕ → PathPauliDisorder → ℝ),
      (∀ k, Measurable (o k)) → (∀ k, Measurable (t k)) →
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k + 3
        let D : ℕ := 2 ^ K
        let H : selfAdjoint (Reg K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩
        let a := o k (eraseTerminal k ω) + t k (eraseTerminal k ω)
        prefixPoint k ω ∈ bondRankThreeFieldEvent (k + 1) (((K : ℕ) : ℝ)⁻¹ ^ 2) ∧
        (explicitExteriorThreshold k ≤ a →
          ∀ s ≤ nearHilbertContinuousCircuitBudget K,
            PrecisionReturns.firstVisit H a s (1 / 10) - a ∈
              Ioc ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)))) := by
  classical
  have hpart1 := explicit_exterior_gridHit_measure_le
  refine ⟨hpart1, ?_⟩
  obtain ⟨C, hC⟩ := HighPrecision.gaussian_fine_scalar_windows
  refine ⟨C, fun o t ho ht => ?_⟩
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw; infer_instance
  let t_max (k : ℕ) (η : PathPauliDisorder) : ℝ :=
    max (explicitExteriorThreshold k - o k η) (t k η)
  have ht_max_meas (k : ℕ) : Measurable (t_max k) :=
    (measurable_const.sub (ho k)).max (ht k)
  have hsum : Summable (fun k => pathPauliDisorderLaw.real
      (gridHit k (o k ∘ eraseTerminal k) (t_max k))) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_norm_bounded_eventually_nat
    filter_upwards [hpart1] with k hk
    have hm := hk (o k) (t_max k) (ho k) (ht_max_meas k) fun η => by
      dsimp only [t_max]
      have h1 : explicitExteriorThreshold k - o k η ≤
          max (explicitExteriorThreshold k - o k η) (t k η) :=
        le_max_left _ _
      linarith only [h1]
    have hD : k + 2 ≤ 2 ^ (k + 3) :=
      (show k + 2 ≤ k + 3 by omega).trans (Nat.lt_two_pow_self (n := k + 3)).le
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    calc 4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) ≤ 4 * (1 / 2 : ℝ) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hD)
            (by norm_num)
      _ = _ := by rw [pow_add]; ring
  have havoid : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop,
      ω ∉ gridHit k (o k ∘ eraseTerminal k) (t_max k) := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top pathPauliDisorderLaw _)] using
      hsum.tsum_ofReal_ne_top
  filter_upwards [havoid, gaussian_unit_hit_enlargement, hC,
    rk3_summable_crossing_onset_and_choi_regime_separation.2.2] with ω hω hunit hupper hrk3
  filter_upwards [hω, hunit (1 / 80) (by norm_num), hupper,
    (tendsto_add_atTop_nat 3).eventually unit_overhead, hrk3] with k hav hu hk hpay hk_rk3
  intro K D H a
  refine ⟨hk_rk3.1, fun ha_ge s hs => ?_⟩
  apply physical_wait H a _ hu hk hpay s hs
  intro i hi
  apply hav
  refine ⟨i, ?_⟩
  have hmax_eq : t_max k (eraseTerminal k ω) = t k (eraseTerminal k ω) :=
    max_eq_right (by dsimp only [a] at ha_ge; linarith only [ha_ge])
  dsimp only [Function.comp_apply]
  rwa [hmax_eq, ← add_assoc]

#print axioms rk3_virtual_superexchange_floor_and_zero_delay_grid_dichotomy
#print axioms rk3_short_wait_gaussian_suppression_and_resolved_contrast_dichotomy
#print axioms explicit_fejer_convolution_majorant_packetCapture
#print axioms gaussian_pauli_terminal_slope_resultant_sublevel
#print axioms explicit_natFindFree_exterior_threshold_and_wait

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
