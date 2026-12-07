import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.Partition
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.Detuning
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.HammingPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.PrincipalWeights.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs.Laboratory
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Sub-Factorial Tuple-Slope Thresholds, Torus Majorant Sparsity Bounds, and the `resolvedContrast` Obstruction

This module establishes four unconditional results governing low-degree terminal-slope resolvent
polynomials, Fourier sparsity lower bounds for nonnegative torus majorants, sub-factorial
`Nat.find`-free nonstationary-phase thresholds, and post-crossing contrast vs. `pairMass` wait laws:

1. `vandermonde_torus_majorant_sparsity_obstruction`: exact prime Vandermonde dual-code
   orthogonality on `UnitAddTorus J` proving `c_0 ≥ (1 / p) ^ m` (for every prime
   `p > max M |J|`) and the prime-free Bertrand lower bound
   `c_0 ≥ (1 / (2 * max M |J| + 2)) ^ m` for every nonnegative trigonometric polynomial supported
   on nonzero modes in `[-M, M]^J` of Hamming weight at most `m` that majorizes a nonempty set;
   in particular `c_0 ≤ (1 / 4) ^ D` forces `D * log 4 ≤ m * log (2 * max M |J| + 2)`.
2. `pauliTupleSlopePolynomial_integrality_degree_and_sublevel`: a Gaussian-integer symmetric
   injective-`m`-tuple terminal-slope polynomial `pauliTupleSlopePolynomial k m w` replacing the
   degree-`D! * D * (D - 1)` full-`S_D` product by `Fin m ↪ Fin D` with local `m`-level
   Vandermonde denominators, dropping the exact total degree to
   `D.descFactorial m * (m * (D - 1)) ≤ m * D ^ (m + 1)` while retaining unit leading-coefficient
   norm and non-vanishing for every nonzero `w` (`m < D` or balanced).
3. `subfactorial_natFindFree_sparse_torus_threshold`: an explicit factorial-free closed-form
   threshold `explicitTupleModeThreshold k m` bounded eventually by `(2 : ℝ) ^ (D ^ (2 * m + 6))`
   (`D = 2 ^ (k + 3)`) that certifies uniform conditional nonstationary-phase oscillatory decay
   across all `(m - 1)`-sparse Fejér torus modes outside an event of Gaussian probability at most
   `(1 / 2) ^ D`.
4. `resolvedContrast_unconditional_obstruction_and_pairMass_dichotomy`: proves that the
   `resolvedContrast ≥ B ^ 2 * (9 / 10) ^ D` branch holds unconditionally almost surely eventually
   with exponential margin `B ^ 2 * (94 / 100) ^ D` for every circuit visiting at error `1 / 10`
   regardless of the elapsed wait `v - σ`, establishes the contrasting finite-window and asymptotic
   `≤ 25 * B` collapse of `pairMass` and `forwardContrast`, and upgrades post-crossing short-wait
   bounds from `s ≤ P / 2` to the full gate range `s ≤ P` with linear-in-`(P - s)` HHKL slack.
-/

open Filter Set MeasureTheory ProbabilityTheory Topology Matrix Real intervalIntegral
open scoped ENNReal BigOperators ComplexConjugate symmDiff Matrix.Norms.L2Operator

namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation

open AccuracyScales.TenthPlateau
open LocalPatches LocalPatches.PhysicalSpeed
open PrescribedTimes PrescribedTimes.ShortWindows FieldWindows PrefixCouplings
open ReturnExcursions ReturnExcursions.ExteriorCharacters
open ReturnExcursions.ExteriorCharacters.DenseResonances
open ReturnExcursions.ExteriorCharacters.ElapsedWindow
open ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
open AngularWindings.PhysicalTubes PrecisionReturns
  PhaseBoundary.FiniteCertificates.BudgetComparisons CrossingWitnesses
open SharpOccupation

open private homogeneous_of_doubling from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.ModeDegree
open private card_prefixIndex from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCrossingWaitBoundary
open private localPauli_mem_gaussianInt from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.Discriminant
open private finitePauliMatrix_trace_star_mul_eq_zero_of_ne from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.CutConditionedTransport
open private wave_add from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
open private norm_gaussianPDF_nonstationary_phase_le_aux from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.EffectiveRk3ThresholdDichotomy
open private
  fourier_arg_add norm_fourier_int
  lagrangeNumeratorPoly lagrangeTracePoly prod_erase_perm rename_lagrangeNumeratorPoly
  terminalZ_entry_mem_gaussianInt trace_eq_sum_orthoEigenBasis
  hermitian_inner_self_im_zero terminalZ_isHermitian terminalZ_sq_eq_one
  abs_terminalZ_expectation_le_one quadForm_reindex_eq_conjUnitary_diag
  sortedFieldLevels_gap_of_discriminant_ge bootstrap_gap_and_lipschitz_on_Icc
  abs_second_deriv_ordered_le affine_sortedFieldLevels_first_and_second_deriv Reg
  extAnchor extCoordMap extBadBox extBadGap extOrderedBasis isOrthoEigenBasis_extOrderedBasis
  extPhaseDetuning extLiftToFin extTorusModes extTorusModes_props extParams_basic
  iterated_crossing_zero_eq_prefixCrossing
  from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

noncomputable section

/-! ## Section 1: Prime Vandermonde Dual-Code Sparsity Obstruction on `UnitAddTorus` -/

/-- Canonical injection of a finite index type `J` into `ZMod p` when `Fintype.card J < p`. -/
private def vandermondeNode {J : Type*} [Fintype J] (p : ℕ) (q : J) : ZMod p :=
  ((Fintype.equivFin J q).val : ZMod p)

private theorem vandermondeNode_injective {J : Type*} [Fintype J] {p : ℕ}
    (hcard : Fintype.card J < p) : Function.Injective (vandermondeNode p (J := J)) := by
  haveI : NeZero p := ⟨by omega⟩
  intro q₁ q₂ h
  have h₁ : (Fintype.equivFin J q₁).val < p := (Fintype.equivFin J q₁).isLt.trans hcard
  have h₂ : (Fintype.equivFin J q₂).val < p := (Fintype.equivFin J q₂).isLt.trans hcard
  have hval := congrArg ZMod.val h
  simp only [vandermondeNode, ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at hval
  exact (Fintype.equivFin J).injective (Fin.ext hval)

/-- Torus evaluation point of the degree-`< m` polynomial `a : Fin m → ZMod p` at `vandermondeNode`. -/
def vandermondeTorusPoint {J : Type*} [Fintype J] (p m : ℕ) (a : Fin m → ZMod p) :
    UnitAddTorus J :=
  fun q => ((((∑ j : Fin m, a j * (vandermondeNode p q) ^ j.val).val : ℝ) / (p : ℝ)) : UnitAddCircle)

private theorem vandermondeTorusPoint_zero {J : Type*} [Fintype J] (p m : ℕ) :
    vandermondeTorusPoint (J := J) p m (fun _ => 0) = 0 := by
  funext q
  simp [vandermondeTorusPoint]

private theorem fourier_nat_div_eq_pow (c : ℤ) (p n : ℕ) :
    fourier c (((n : ℝ) / (p : ℝ)) : UnitAddCircle) =
      (fourier c (((1 : ℝ) / (p : ℝ)) : UnitAddCircle)) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsplit : (((n + 1 : ℕ) : ℝ) / (p : ℝ) : UnitAddCircle) =
        (((n : ℝ) / (p : ℝ)) : UnitAddCircle) + (((1 : ℝ) / (p : ℝ)) : UnitAddCircle) := by
      rw [← AddCircle.coe_add]
      congr 1
      push_cast
      ring
    rw [hsplit, fourier_arg_add, ih, pow_succ]

private theorem fourier_zmod_sum_eq_zero {p : ℕ} [Fact p.Prime] {c : ℤ}
    (hc0 : c ≠ 0) (hcp : c.natAbs < p) :
    (∑ z : ZMod p, fourier c (((z.val : ℝ) / (p : ℝ)) : UnitAddCircle)) = 0 := by
  have hp : p.Prime := Fact.out
  let ζ : ℂ := fourier c (((1 : ℝ) / (p : ℝ)) : UnitAddCircle)
  have hζ_pow : ζ ^ p = 1 := by
    rw [← fourier_nat_div_eq_pow c p p]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [div_self hp_ne, AddCircle.coe_period, fourier_eval_zero]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1
    rw [fourier_coe_apply] at h1
    simp only [Complex.ofReal_one, div_one] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    push_cast at hk
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hkc : (c : ℂ) * (1 / (p : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((c : ℂ) * (1 / (p : ℂ)))
          = 2 * ↑Real.pi * Complex.I * ↑c * (1 / ↑p) := by ring
        _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    have hp_c_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hceq : (c : ℂ) = (k : ℂ) * (p : ℂ) := by
      rw [mul_one_div, div_eq_iff hp_c_ne] at hkc
      exact hkc
    have hzeq : c = k * (p : ℤ) := by exact_mod_cast hceq
    have hdvd_int : (p : ℤ) ∣ c := ⟨k, by linarith⟩
    have hdvd_nat : p ∣ c.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd_int
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) hdvd_nat).not_gt hcp
  have hrange_zero : (∑ n ∈ Finset.range p, ζ ^ n) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne)
    rw [mul_comm, geom_sum_mul, hζ_pow, sub_self, mul_zero]
  have hbij : (∑ z : ZMod p, fourier c (((z.val : ℝ) / (p : ℝ)) : UnitAddCircle)) =
      ∑ n ∈ Finset.range p, ζ ^ n := by
    refine Finset.sum_bij (fun (z : ZMod p) _ => z.val) ?_ ?_ ?_ ?_
    · intro z _
      exact Finset.mem_range.mpr (ZMod.val_lt z)
    · intro z₁ _ z₂ _ heq
      exact ZMod.val_injective p heq
    · intro n hn
      exact ⟨(n : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
    · intro z _
      exact fourier_nat_div_eq_pow c p z.val
  exact hbij.trans hrange_zero

private theorem mFourier_add {J : Type*} [Fintype J] (ν : J → ℤ) (u x : UnitAddTorus J) :
    UnitAddTorus.mFourier ν (u + x) = UnitAddTorus.mFourier ν u * UnitAddTorus.mFourier ν x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_arg_add]
  exact Finset.prod_mul_distrib

private theorem vandermonde_mode_sum_eq_zero {J : Type*} [Fintype J] [DecidableEq J]
    {p m : ℕ} [Fact p.Prime] (hJ : Fintype.card J < p)
    {ν : J → ℤ} (hν_ne : ν ≠ 0) (hν_deg : ∀ q : J, (ν q).natAbs < p)
    (hν_supp : (Finset.univ.filter fun q : J => ν q ≠ 0).card ≤ m)
    (u₀ : UnitAddTorus J) :
    (∑ a : Fin m → ZMod p,
      UnitAddTorus.mFourier ν (u₀ + vandermondeTorusPoint p m a)) = 0 := by
  let S := Finset.univ.filter fun q : J => ν q ≠ 0
  let r := S.card
  have hr_pos : 0 < r := by
    dsimp only [r, S]
    rw [Finset.card_pos]
    obtain ⟨q₀, hq₀⟩ : ∃ q, ν q ≠ 0 := by
      by_contra! hall
      exact hν_ne (funext hall)
    exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  have hrm : r ≤ m := hν_supp
  obtain ⟨emb_S, hemb_S⟩ : ∃ emb_S : Fin r ↪ J, Finset.univ.map emb_S = S :=
    Function.Embedding.exists_of_card_eq_finset (s := S) (by rw [Fintype.card_fin])
  have hmFourier_S (a : Fin m → ZMod p) :
      UnitAddTorus.mFourier ν (vandermondeTorusPoint p m a) =
        ∏ i : Fin r, fourier (ν (emb_S i))
          ((((∑ j : Fin m, a j * (vandermondeNode p (emb_S i)) ^ j.val).val : ℝ) / (p : ℝ)) :
            UnitAddCircle) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, vandermondeTorusPoint]
    have hprod_S : (∏ q : J, fourier (ν q)
        ((((∑ j : Fin m, a j * (vandermondeNode p q) ^ j.val).val : ℝ) / (p : ℝ)) :
          UnitAddCircle)) =
        ∏ q ∈ S, fourier (ν q)
          ((((∑ j : Fin m, a j * (vandermondeNode p q) ^ j.val).val : ℝ) / (p : ℝ)) :
            UnitAddCircle) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ S) fun q _ hnot => ?_
      have hq0 : ν q = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
      simp [hq0]
    rw [hprod_S]
    conv_lhs => rw [← hemb_S]
    rw [Finset.prod_map]
  let idxEquiv : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrm))
  let coeffEquiv : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ (Fin m → ZMod p) :=
    (Equiv.sumArrowEquivProdArrow (Fin r) (Fin (m - r)) (ZMod p)).symm.trans
      (Equiv.arrowCongr idxEquiv (Equiv.refl (ZMod p)))
  have hpoly_split (a_lo : Fin r → ZMod p) (a_hi : Fin (m - r) → ZMod p) (i : Fin r) :
      (∑ j : Fin m, coeffEquiv (a_lo, a_hi) j * (vandermondeNode p (emb_S i)) ^ j.val) =
        (Matrix.vandermonde (fun i' : Fin r => vandermondeNode p (emb_S i')) *ᵥ a_lo) i +
          ∑ k : Fin (m - r), a_hi k * (vandermondeNode p (emb_S i)) ^ (idxEquiv (.inr k)).val := by
    rw [← idxEquiv.sum_comp
      (fun j : Fin m => coeffEquiv (a_lo, a_hi) j * (vandermondeNode p (emb_S i)) ^ j.val)]
    rw [Fintype.sum_sum_type]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_val : (idxEquiv (.inl j)).val = j.val := by
        simp [idxEquiv, finSumFinEquiv_apply_left]
      have hcoeff_l : coeffEquiv (a_lo, a_hi) (idxEquiv (.inl j)) = a_lo j := by
        simp [coeffEquiv]
      rw [hcoeff_l, hj_val, mul_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hcoeff_r : coeffEquiv (a_lo, a_hi) (idxEquiv (.inr k)) = a_hi k := by
        simp [coeffEquiv]
      rw [hcoeff_r]
  let v_nodes : Fin r → ZMod p := fun i => vandermondeNode p (emb_S i)
  have hv_inj : Function.Injective v_nodes :=
    (vandermondeNode_injective hJ).comp emb_S.injective
  have hdet_ne : (Matrix.vandermonde v_nodes).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hdet_unit : IsUnit (Matrix.vandermonde v_nodes).det :=
    isUnit_iff_ne_zero.mpr hdet_ne
  have hinner_zero (a_hi : Fin (m - r) → ZMod p) :
      (∑ a_lo : Fin r → ZMod p,
        UnitAddTorus.mFourier ν (vandermondeTorusPoint p m (coeffEquiv (a_lo, a_hi)))) = 0 := by
    let rest (i : Fin r) : ZMod p :=
      ∑ k : Fin (m - r), a_hi k * (vandermondeNode p (emb_S i)) ^ (idxEquiv (.inr k)).val
    let Vmat := Matrix.vandermonde v_nodes
    let affEquiv : (Fin r → ZMod p) ≃ (Fin r → ZMod p) :=
      { toFun := fun a_lo => Vmat *ᵥ a_lo + rest
        invFun := fun y => Vmat⁻¹ *ᵥ (y - rest)
        left_inv := fun a_lo => by
          dsimp only
          rw [add_sub_cancel_right, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
        right_inv := fun y => by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit,
            Matrix.one_mulVec, sub_add_cancel] }
    simp_rw [hmFourier_S, hpoly_split]
    have hreidx : (∑ a_lo : Fin r → ZMod p,
        ∏ i : Fin r, fourier (ν (emb_S i))
          (((((Vmat *ᵥ a_lo) i + rest i).val : ℝ) / (p : ℝ)) : UnitAddCircle)) =
        ∑ y : Fin r → ZMod p,
          ∏ i : Fin r, fourier (ν (emb_S i)) ((((y i).val : ℝ) / (p : ℝ)) : UnitAddCircle) := by
      refine Equiv.sum_comp affEquiv
        (fun y : Fin r → ZMod p =>
          ∏ i : Fin r, fourier (ν (emb_S i)) ((((y i).val : ℝ) / (p : ℝ)) : UnitAddCircle))
    rw [hreidx, ← Fintype.prod_sum
      (fun (i : Fin r) (z : ZMod p) => fourier (ν (emb_S i)) (((z.val : ℝ) / (p : ℝ)) : UnitAddCircle))]
    let i₀ : Fin r := ⟨0, hr_pos⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hi₀_mem : emb_S i₀ ∈ S :=
      hemb_S ▸ Finset.mem_map_of_mem emb_S (Finset.mem_univ i₀)
    have hν_ne_zero : ν (emb_S i₀) ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    exact fourier_zmod_sum_eq_zero hν_ne_zero (hν_deg (emb_S i₀))
  simp_rw [mFourier_add ν u₀, ← Finset.mul_sum]
  rw [← coeffEquiv.sum_comp
    (fun a => UnitAddTorus.mFourier ν (vandermondeTorusPoint p m a)),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hinner_zero, Finset.sum_const_zero, mul_zero]

/-- Prime Vandermonde dual-code sparsity obstruction on `UnitAddTorus`:
1. For every prime `p > max M |J|` and every nonnegative trigonometric polynomial supported on
   nonzero modes `ν ∈ Λ` with `‖ν‖_∞ ≤ M` and Hamming weight `≤ m` satisfying `Q(u_0) ≥ 1` at
   some `u_0 ∈ UnitAddTorus J`, the constant term satisfies `(1 / p) ^ m ≤ c_0`.
2. Eliminating `p` via Bertrand's postulate gives `(1 / (2 * max M |J| + 2)) ^ m ≤ c_0`
   unconditionally, and whenever `c_0 ≤ (1 / 4) ^ D` (`1 ≤ M`), the sparsity satisfies
   `D * log 4 ≤ m * log (2 * max M |J| + 2)`. -/
theorem vandermonde_torus_majorant_sparsity_obstruction
    {J : Type*} [Fintype J] [DecidableEq J] {M m : ℕ}
    (Λ : Finset (J → ℤ))
    (hΛ_ne : ∀ ν ∈ Λ, ν ≠ 0)
    (hΛ_deg : ∀ ν ∈ Λ, ∀ q : J, (ν q).natAbs ≤ M)
    (hΛ_supp : ∀ ν ∈ Λ, (Finset.univ.filter fun q : J => ν q ≠ 0).card ≤ m)
    (c₀ : ℝ) (d : (J → ℤ) → ℂ) (u₀ : UnitAddTorus J)
    (hnonneg : ∀ u : UnitAddTorus J,
      0 ≤ c₀ + ∑ ν ∈ Λ, (d ν * UnitAddTorus.mFourier ν u).re)
    (hpeak : 1 ≤ c₀ + ∑ ν ∈ Λ, (d ν * UnitAddTorus.mFourier ν u₀).re) :
    (∀ {p : ℕ}, p.Prime → max M (Fintype.card J) < p →
      (1 / (p : ℝ)) ^ m ≤ c₀) ∧
    ((1 / (2 * (max M (Fintype.card J) : ℝ) + 2)) ^ m ≤ c₀ ∧
      ∀ D : ℕ, c₀ ≤ (1 / 4 : ℝ) ^ D →
        (D : ℝ) * Real.log 4 ≤ (m : ℝ) * Real.log (2 * (max M (Fintype.card J) : ℝ) + 2)) := by
  have hprime_floor : ∀ {p : ℕ}, p.Prime → max M (Fintype.card J) < p →
      (1 / (p : ℝ)) ^ m ≤ c₀ := by
    intro p hp hmax
    haveI : Fact p.Prime := ⟨hp⟩
    have hMp : M < p := (le_max_left M (Fintype.card J)).trans_lt hmax
    have hJp : Fintype.card J < p := (le_max_right M (Fintype.card J)).trans_lt hmax
    let Q (u : UnitAddTorus J) : ℝ := c₀ + ∑ ν ∈ Λ, (d ν * UnitAddTorus.mFourier ν u).re
    have hsum_Q : (∑ a : Fin m → ZMod p, Q (u₀ + vandermondeTorusPoint p m a)) =
        ((p : ℝ) ^ m) * c₀ := by
      dsimp only [Q]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card p, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hosc_zero : (∑ a : Fin m → ZMod p,
          ∑ ν ∈ Λ, (d ν * UnitAddTorus.mFourier ν (u₀ + vandermondeTorusPoint p m a)).re) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun ν hν => ?_
        simp_rw [← Complex.re_sum, ← Finset.mul_sum]
        have hzero := vandermonde_mode_sum_eq_zero hJp (hΛ_ne ν hν)
          (fun q => (hΛ_deg ν hν q).trans_lt hMp) (hΛ_supp ν hν) u₀
        rw [hzero, mul_zero, Complex.zero_re]
      rw [hosc_zero, add_zero]
    have hge_one : 1 ≤ ∑ a : Fin m → ZMod p, Q (u₀ + vandermondeTorusPoint p m a) := by
      let a₀ : Fin m → ZMod p := fun _ => 0
      have h0 : Q (u₀ + vandermondeTorusPoint p m a₀) ≤
          ∑ a : Fin m → ZMod p, Q (u₀ + vandermondeTorusPoint p m a) :=
        Finset.single_le_sum (f := fun a : Fin m → ZMod p => Q (u₀ + vandermondeTorusPoint p m a))
          (fun a _ => hnonneg _) (Finset.mem_univ a₀)
      rw [vandermondeTorusPoint_zero, add_zero] at h0
      exact hpeak.trans h0
    rw [hsum_Q] at hge_one
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp.pos) m
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hp_pos]
    linarith only [hge_one]
  refine ⟨hprime_floor, ?_⟩
  let N_base := max M (Fintype.card J) + 1
  obtain ⟨p, hp, hNp, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul N_base (Nat.succ_ne_zero _)
  have hmax_lt_p : max M (Fintype.card J) < p :=
    (Nat.lt_succ_self _).trans hNp
  have hp_bound : (p : ℝ) ≤ 2 * (max M (Fintype.card J) : ℝ) + 2 := by
    have hnat : p ≤ 2 * max M (Fintype.card J) + 2 := by dsimp only [N_base] at hp_le; omega
    exact_mod_cast hnat
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hB_pos : 0 < 2 * (max M (Fintype.card J) : ℝ) + 2 := by positivity
  have hbertrand_floor : (1 / (2 * (max M (Fintype.card J) : ℝ) + 2)) ^ m ≤ c₀ := by
    have h1 : 1 / (2 * (max M (Fintype.card J) : ℝ) + 2) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le hp_pos hp_bound
    exact (pow_le_pow_left₀ (by positivity) h1 m).trans (hprime_floor hp hmax_lt_p)
  refine ⟨hbertrand_floor, fun D hc0_le => ?_⟩
  have hineq : (1 / (2 * (max M (Fintype.card J) : ℝ) + 2)) ^ m ≤ (1 / 4 : ℝ) ^ D :=
    hbertrand_floor.trans hc0_le
  have h4_le : (4 : ℝ) ^ D ≤ (2 * (max M (Fintype.card J) : ℝ) + 2) ^ m := by
    rw [one_div, inv_pow, one_div, inv_pow] at hineq
    exact (inv_le_inv₀ (pow_pos hB_pos m) (pow_pos (by norm_num) D)).mp hineq
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 4) D) h4_le
  rwa [Real.log_pow, Real.log_pow] at hlog

/-! ## Section 2: Degree-`D^{O(1)}` Gaussian-Integer Injective-`m`-Tuple Slope Polynomials -/

private def localVandermondePoly (R : Type*) [CommRing R] (D : ℕ) (j : Fin D) :
    MvPolynomial (Fin D) R :=
  ∏ l ∈ Finset.univ.erase j, (MvPolynomial.X j - MvPolynomial.X l)

private def tupleSlopeFactor {R : Type*} [CommRing R] {D m : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (w : Fin m → ℤ) (ι : Fin m ↪ Fin D) :
    MvPolynomial (Fin D) R :=
  ∑ q : Fin m, MvPolynomial.C (w q : R) *
    (lagrangeTracePoly M Z (ι q) *
      ∏ r ∈ Finset.univ.erase q, localVandermondePoly R D (ι r))

private def tupleSlopeOrbitPoly {R : Type*} [CommRing R] {D m : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (w : Fin m → ℤ) : MvPolynomial (Fin D) R :=
  ∏ ι : Fin m ↪ Fin D, tupleSlopeFactor M Z w ι

private theorem rename_localVandermondePoly (R : Type*) [CommRing R] (D : ℕ)
    (τ : Equiv.Perm (Fin D)) (j : Fin D) :
    MvPolynomial.rename τ (localVandermondePoly R D j) = localVandermondePoly R D (τ j) := by
  unfold localVandermondePoly
  rw [map_prod, prod_erase_perm τ j]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp

private theorem rename_lagrangeTracePoly {R : Type*} [CommRing R] {D : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (τ : Equiv.Perm (Fin D)) (j : Fin D) :
    MvPolynomial.rename τ (lagrangeTracePoly M Z j) = lagrangeTracePoly M Z (τ j) := by
  unfold lagrangeTracePoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, MvPolynomial.rename_C]
  congr 1
  have hc := congrArg (fun p => p.coeff r) (rename_lagrangeNumeratorPoly R D τ j)
  simpa [Polynomial.coeff_map] using hc

private theorem rename_tupleSlopeFactor {R : Type*} [CommRing R] {D m : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (w : Fin m → ℤ) (τ : Equiv.Perm (Fin D))
    (ι : Fin m ↪ Fin D) :
    MvPolynomial.rename τ (tupleSlopeFactor M Z w ι) =
      tupleSlopeFactor M Z w (ι.trans τ.toEmbedding) := by
  unfold tupleSlopeFactor
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, MvPolynomial.rename_C, map_mul, rename_lagrangeTracePoly, map_prod]
  congr 2
  refine Finset.prod_congr rfl fun r _ => ?_
  exact rename_localVandermondePoly R D τ (ι r)

private theorem tupleSlopeOrbitPoly_isSymmetric {R : Type*} [CommRing R] {D m : ℕ}
    (M Z : Matrix (Fin D) (Fin D) R) (w : Fin m → ℤ) :
    (tupleSlopeOrbitPoly M Z w).IsSymmetric := by
  classical
  intro τ
  unfold tupleSlopeOrbitPoly
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.embeddingCongr (Equiv.refl (Fin m)) τ) _ _ fun ι => ?_
  rw [rename_tupleSlopeFactor]
  rfl

private theorem map_tupleSlopeOrbitPoly {R S : Type*} [CommRing R] [CommRing S] {D m : ℕ}
    (φ : R →+* S) (M Z : Matrix (Fin D) (Fin D) R) (w : Fin m → ℤ) :
    MvPolynomial.map φ (tupleSlopeOrbitPoly M Z w) =
      tupleSlopeOrbitPoly (φ.mapMatrix M) (φ.mapMatrix Z) w := by
  unfold tupleSlopeOrbitPoly tupleSlopeFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, MvPolynomial.map_C, map_intCast, map_mul]
  congr 1
  congr 1
  · unfold lagrangeTracePoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.map_C]
    congr 1
    · have hnum : Polynomial.map (MvPolynomial.map φ) (lagrangeNumeratorPoly R D (ι q)) =
          lagrangeNumeratorPoly S D (ι q) := by
        unfold lagrangeNumeratorPoly
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun l _ => ?_
        simp [Polynomial.map_sub]
      simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff r) hnum
    · congr 1
      rw [← trace_mapMatrix, map_mul, map_pow]
  · unfold localVandermondePoly
    simp [map_prod]

/-- Symmetric injective-`m`-tuple terminal-slope polynomial in the physical Pauli couplings of
prefix `k` (`K = k + 3`, `D = 2 ^ K`), whose value at simple spectra equals the product over all
injections `ι : Fin m ↪ Fin D` of the `m`-level Vandermonde factor times the `w`-weighted sum of
terminal-`Z` eigenvalue slopes. -/
def pauliTupleSlopePolynomial (k m : ℕ) (w : Fin m → ℤ) :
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
      ⟨tupleSlopeOrbitPoly MC ZC w, tupleSlopeOrbitPoly_isSymmetric MC ZC w⟩
  exact MvPolynomial.eval₂ (RingHom.id RC) (matrixCharacteristicElementaryPolynomial MC) coeffPoly

private theorem eval_lagrangeTracePoly_orthoEigenBasis {D : ℕ}
    {H Z : Matrix (Fin D) (Fin D) ℂ} {e : Fin D → Fin D → ℂ} {E : Fin D → ℝ}
    (heb : IsOrthoEigenBasis H e E) (j : Fin D) :
    MvPolynomial.eval (fun a : Fin D => (E a : ℂ)) (lagrangeTracePoly H Z j) =
      (∏ l ∈ Finset.univ.erase j, ((E j : ℂ) - (E l : ℂ))) *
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

private theorem pauliTupleSlopePolynomial_integral (k m : ℕ) (w : Fin m → ℤ) :
    pauliTupleSlopePolynomial k m w ∈ (MvPolynomial.map GaussianInt.toComplex).range := by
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
      ⟨tupleSlopeOrbitPoly MG ZG w, tupleSlopeOrbitPoly_isSymmetric MG ZG w⟩
  let MC := spectralGenericMatrix (chainPauliFin K)
  let ZC : Matrix (Fin D) (Fin D) RC := MvPolynomial.C.mapMatrix (BoundaryField.terminalZ k)
  let qC : MvPolynomial (Fin (Fintype.card (Fin D))) RC :=
    (MvPolynomial.esymmAlgEquiv (Fin D) RC rfl).symm
      ⟨tupleSlopeOrbitPoly MC ZC w, tupleSlopeOrbitPoly_isSymmetric MC ZC w⟩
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
    have hG_sym : (MvPolynomial.esymmAlgHom (Fin D) RG _ qG).val = tupleSlopeOrbitPoly MG ZG w := by
      change ((MvPolynomial.esymmAlgEquiv (Fin D) RG rfl) qG).val = _
      simp [qG]
    have hC_sym : (MvPolynomial.esymmAlgHom (Fin D) RC _ qC).val = tupleSlopeOrbitPoly MC ZC w := by
      change ((MvPolynomial.esymmAlgEquiv (Fin D) RC rfl) qC).val = _
      simp [qC]
    rw [hcomm, hG_sym, hC_sym, map_tupleSlopeOrbitPoly, hMG', hZG]
  refine ⟨MvPolynomial.eval₂ (RingHom.id RG) cG qG, ?_⟩
  unfold pauliTupleSlopePolynomial
  dsimp only
  change φ (MvPolynomial.eval₂ (RingHom.id RG) cG qG) = MvPolynomial.eval₂ (RingHom.id RC) _ qC
  rw [MvPolynomial.hom_eval₂, ← hq_map, MvPolynomial.eval₂_map]
  simp only [RingHom.comp_id, RingHom.id_comp, hcG]
  rfl

private theorem pauliTupleSlopePolynomial_eval_ortho (k m : ℕ) (w : Fin m → ℤ)
    (x : Fin (Fintype.card (ChainLabel (k + 3))) → ℝ)
    {e : Fin (2 ^ (k + 3)) → Fin (2 ^ (k + 3)) → ℂ} {E : Fin (2 ^ (k + 3)) → ℝ}
    (heb : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin (k + 3)) x) e E) :
    let D : ℕ := 2 ^ (k + 3)
    MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w) =
      ∏ ι : Fin m ↪ Fin D,
        ((∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), ((E (ι q) : ℂ) - (E l : ℂ))) *
          ∑ q : Fin m, (w q : ℂ) *
            finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))) := by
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
    ⟨tupleSlopeOrbitPoly MC ZC w, tupleSlopeOrbitPoly_isSymmetric MC ZC w⟩
  have h1 : MvPolynomial.eval xC (pauliTupleSlopePolynomial k m w) =
      MvPolynomial.eval (fun j => evHom (matrixCharacteristicElementaryPolynomial MC j))
        (MvPolynomial.map evHom qC) := by
    unfold pauliTupleSlopePolynomial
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
        ⟨tupleSlopeOrbitPoly H Z w, tupleSlopeOrbitPoly_isSymmetric H Z w⟩ := by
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
        tupleSlopeOrbitPoly MC ZC w := by
      change ((MvPolynomial.esymmAlgEquiv (Fin D) (MvPolynomial Idx ℂ) rfl) qC).val = _
      simp [qC]
    have hR : ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl)
        ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).symm
          ⟨tupleSlopeOrbitPoly H Z w, tupleSlopeOrbitPoly_isSymmetric H Z w⟩)).val =
        tupleSlopeOrbitPoly H Z w := by
      simp
    rw [hR]
    change (MvPolynomial.esymmAlgHom (Fin D) ℂ _ (MvPolynomial.map evHom qC)).val =
      tupleSlopeOrbitPoly H Z w
    rw [hcomm, hL, map_tupleSlopeOrbitPoly, hMC_eval, hZC_eval]
  have hpow_E (p : ℕ) : (∑ i : Fin D, E i ^ p) = ((H ^ p).trace).re := by
    rw [trace_eq_sum_orthoEigenBasis heb (H ^ p)]
    have hp (r : Fin D) : H ^ p *ᵥ e r = ((E r ^ p : ℝ) : ℂ) • e r := by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heb.eigen r, smul_smul]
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
        ⟨tupleSlopeOrbitPoly H Z w, tupleSlopeOrbitPoly_isSymmetric H Z w⟩) =
      MvPolynomial.eval (fun i : Fin D => (E i : ℂ)) (tupleSlopeOrbitPoly H Z w) := by
    let pSym := (MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl).symm
      ⟨tupleSlopeOrbitPoly H Z w, tupleSlopeOrbitPoly_isSymmetric H Z w⟩
    have h := congrArg (MvPolynomial.aeval (fun i : Fin D => (E i : ℂ)))
      (show (MvPolynomial.esymmAlgHom (Fin D) ℂ (Fintype.card (Fin D)) pSym).val =
        tupleSlopeOrbitPoly H Z w by
        change ((MvPolynomial.esymmAlgEquiv (Fin D) ℂ rfl) pSym).val = _; simp [pSym])
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply] at h
    have hid : algebraMap ℂ ℂ = RingHom.id ℂ := RingHom.ext fun _ => rfl
    simpa only [MvPolynomial.aeval_def, hid, MvPolynomial.eval₂_id] using h
  rw [hesymm_inv]
  unfold tupleSlopeOrbitPoly tupleSlopeFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_mul, eval_lagrangeTracePoly_orthoEigenBasis heb (ι q)]
  have hvand_rest : MvPolynomial.eval (fun i : Fin D => (E i : ℂ))
      (∏ r ∈ Finset.univ.erase q, localVandermondePoly ℂ D (ι r)) =
      ∏ r ∈ Finset.univ.erase q, ∏ l ∈ Finset.univ.erase (ι r),
        ((E (ι r) : ℂ) - (E l : ℂ)) := by
    unfold localVandermondePoly
    simp [map_prod]
  rw [hvand_rest]
  have hpull : (∏ q' : Fin m, ∏ l ∈ Finset.univ.erase (ι q'), ((E (ι q') : ℂ) - (E l : ℂ))) =
      (∏ l ∈ Finset.univ.erase (ι q), ((E (ι q) : ℂ) - (E l : ℂ))) *
        ∏ r ∈ Finset.univ.erase q, ∏ l ∈ Finset.univ.erase (ι r),
          ((E (ι r) : ℂ) - (E l : ℂ)) :=
    (Finset.mul_prod_erase Finset.univ
      (fun r => ∏ l ∈ Finset.univ.erase (ι r), ((E (ι r) : ℂ) - (E l : ℂ)))
      (Finset.mem_univ q)).symm
  rw [hpull]
  ring

private theorem terminalZ_trace_eq_zero (k : ℕ) : (BoundaryField.terminalZ k).trace = 0 := by
  unfold BoundaryField.terminalZ
  have hre : (Matrix.reindex (qubitConfigFin (k + 3)) (qubitConfigFin (k + 3))
      (SpinExtension.lastPauli (k + 2) 2)).trace =
      (SpinExtension.lastPauli (k + 2) 2).trace :=
    (qubitConfigFin (k + 3)).symm.sum_comp
      (fun x => SpinExtension.lastPauli (k + 2) 2 x x)
  rw [hre, SpinExtension.lastPauli_word]
  apply finitePauliMatrix_trace_eq_zero_of_ne_identity
  intro hnone
  have hlast := congrFun hnone (Fin.last (k + 2))
  simp at hlast

private theorem pauliTupleSlopePolynomial_ne_zero (k : ℕ) {m : ℕ} (_hm : m ≤ 2 ^ (k + 3))
    (w : Fin m → ℤ) (hw_cond : m < 2 ^ (k + 3) ∨ (∑ q : Fin m, w q) = 0) (hw_ne : w ≠ 0) :
    pauliTupleSlopePolynomial k m w ≠ 0 := by
  classical
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw; infer_instance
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
  let D : ℕ := 2 ^ K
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
  let e_num (j r : Fin D) : ℂ :=
    hermitianEigenBasis (BoundaryField.boundaryHamiltonian ω k z) hHz
      (p_sort (eqv_fin (q_eqv.symm j))) (q_eqv.symm r)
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
  have hsum_slopes_zero :
      (∑ b : Fin K → Bool, deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z) = 0 := by
    rw [← q_eqv.symm.sum_comp
      (fun b => deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z)]
    simp_rw [← hslope_eq, ← Complex.re_sum,
      ← trace_eq_sum_orthoEigenBasis heb_num (BoundaryField.terminalZ k),
      terminalZ_trace_eq_zero k, Complex.zero_re]
  intro hpoly_zero
  have hev := pauliTupleSlopePolynomial_eval_ortho k m w x_wit heb_num
  rw [hpoly_zero, map_zero] at hev
  have hprod_ne : (∏ ι : Fin m ↪ Fin D,
      ((∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), ((E_num (ι q) : ℂ) - (E_num l : ℂ))) *
        ∑ q : Fin m, (w q : ℂ) *
          finiteComplexInner (e_num (ι q)) (BoundaryField.terminalZ k *ᵥ e_num (ι q)))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ι _ => mul_ne_zero ?_ ?_
    · refine Finset.prod_ne_zero_iff.mpr fun q _ =>
        Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr ?_
      exact fun hEq => (Finset.mem_erase.mp hl).1 (hinj_num (Complex.ofReal_injective hEq)).symm
    · intro hsum0
      have hre0 := congrArg Complex.re hsum0
      simp only [Complex.zero_re, Complex.re_sum] at hre0
      have hre_term (q : Fin m) :
          ((w q : ℂ) * finiteComplexInner (e_num (ι q))
            (BoundaryField.terminalZ k *ᵥ e_num (ι q))).re =
          (w q : ℝ) * deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm (ι q))) z := by
        have him := hermitian_inner_self_im_zero (terminalZ_isHermitian k) (e_num (ι q))
        rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, hslope_eq]
      simp_rw [hre_term] at hre0
      let ext_w (j : Fin D) : ℤ :=
        ∑ q : Fin m, if ι q = j then w q else 0
      have hext_at_ι (q : Fin m) : ext_w (ι q) = w q := by
        dsimp only [ext_w]
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hne
          exact if_neg (ι.injective.ne hne)
        · exact fun h => (h (Finset.mem_univ q)).elim
      have hext_sum : (∑ j : Fin D, ext_w j) = ∑ q : Fin m, w q := by
        dsimp only [ext_w]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp
      have hext_slope_sum :
          (∑ b : Fin K → Bool, (ext_w (q_eqv b) : ℝ) *
            deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z) = 0 := by
        rw [← q_eqv.symm.sum_comp
          (fun b => (ext_w (q_eqv b) : ℝ) *
            deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z)]
        simp only [Equiv.apply_symm_apply]
        have hswap : (∑ j : Fin D, (ext_w j : ℝ) *
            deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm j)) z) =
            ∑ q : Fin m, (w q : ℝ) *
              deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u (q_eqv.symm (ι q))) z := by
          dsimp only [ext_w]
          simp_rw [Int.cast_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single (ι q)]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · exact fun h => (h (Finset.mem_univ (ι q))).elim
        exact hswap.trans hre0
      let S_sum : ℤ := ∑ q : Fin m, w q
      by_cases hS0 : S_sum = 0
      · let m_cfg (b : Fin K → Bool) : ℤ := ext_w (q_eqv b)
        have hm_bal : (∑ b : Fin K → Bool, m_cfg b) = 0 := by
          have h1 : (∑ b : Fin K → Bool, ext_w (q_eqv b)) = ∑ j : Fin D, ext_w j :=
            Equiv.sum_comp q_eqv ext_w
          exact h1.trans (hext_sum.trans hS0)
        have hm0 := hmaxSlope m_cfg hm_bal hext_slope_sum
        apply hw_ne
        funext q
        have hq0 := congrFun hm0 (q_eqv.symm (ι q))
        simpa [m_cfg, hext_at_ι] using hq0
      · rcases hw_cond with hlt_D | hbal_w
        · have hmap_card : (Finset.univ.map ι).card < (Finset.univ : Finset (Fin D)).card := by
            simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
            exact hlt_D
          obtain ⟨j_out, _, hj_out⟩ := Finset.exists_mem_notMem_of_card_lt_card hmap_card
          have hext_out : ext_w j_out = 0 := by
            dsimp only [ext_w]
            refine Finset.sum_eq_zero fun q _ => if_neg fun heq => hj_out ?_
            exact Finset.mem_map.mpr ⟨q, Finset.mem_univ q, heq⟩
          let m_cfg (b : Fin K → Bool) : ℤ := (D : ℤ) * ext_w (q_eqv b) - S_sum
          have hm_bal : (∑ b : Fin K → Bool, m_cfg b) = 0 := by
            dsimp only [m_cfg]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Equiv.sum_comp q_eqv ext_w, hext_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul]
            dsimp only [D, S_sum]
            push_cast
            ring
          have hm_slope : (∑ b : Fin K → Bool, (m_cfg b : ℝ) *
              deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z) = 0 := by
            have hexp : ∀ b : Fin K → Bool,
                (m_cfg b : ℝ) * deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z =
                (D : ℝ) * ((ext_w (q_eqv b) : ℝ) *
                  deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z) -
                (S_sum : ℝ) * deriv (fun u => BoundaryField.orderedBoundaryEnergy ω k u b) z := by
              intro b
              dsimp only [m_cfg]
              push_cast
              ring
            simp_rw [hexp]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hext_slope_sum, hsum_slopes_zero, mul_zero, mul_zero, sub_self]
          have hm0 := hmaxSlope m_cfg hm_bal hm_slope
          have hout0 := congrFun hm0 (q_eqv.symm j_out)
          simp only [m_cfg, Equiv.apply_symm_apply, hext_out, mul_zero, zero_sub,
            Pi.zero_apply, neg_eq_zero] at hout0
          exact hS0 hout0
        · exact hS0 hbal_w
  exact hprod_ne hev.symm


private theorem pauliTupleSlopePolynomial_totalDegree (k : ℕ) {m : ℕ} (hm : m ≤ 2 ^ (k + 3))
    (w : Fin m → ℤ) (hw_cond : m < 2 ^ (k + 3) ∨ (∑ q : Fin m, w q) = 0) (hw_ne : w ≠ 0) :
    let D : ℕ := 2 ^ (k + 3)
    (pauliTupleSlopePolynomial k m w).totalDegree = D.descFactorial m * (m * (D - 1)) := by
  classical
  intro D
  let K := k + 3
  apply MvPolynomial.IsHomogeneous.totalDegree _
    (pauliTupleSlopePolynomial_ne_zero k hm w hw_cond hw_ne)
  apply homogeneous_of_doubling
  intro x
  let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x
  let e := hermitianEigenBasis (spectralEnsembleMatrix (chainPauliFin K) x) hH
  let E := hH.eigenvalues
  have heb : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin K) x) e E :=
    isOrthoEigenBasis_hermitian _ hH
  have h2mat : spectralEnsembleMatrix (chainPauliFin K) (fun a => 2 * x a) =
      (2 : ℂ) • spectralEnsembleMatrix (chainPauliFin K) x := by
    unfold spectralEnsembleMatrix
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]; push_cast; rfl
  have heb2 : IsOrthoEigenBasis
      (spectralEnsembleMatrix (chainPauliFin K) (fun a => 2 * x a)) e (fun j => 2 * E j) :=
    ⟨heb.orth, fun j => by
      rw [h2mat, Matrix.smul_mulVec, heb.eigen j, smul_smul]; push_cast; rfl, heb.complete⟩
  have hev1 := pauliTupleSlopePolynomial_eval_ortho k m w x heb
  have hev2 := pauliTupleSlopePolynomial_eval_ortho k m w (fun a => 2 * x a) heb2
  dsimp only at hev1 hev2
  have hcast : (fun a => ((2 * x a : ℝ) : ℂ)) = (fun a => (2 : ℂ) * (x a : ℂ)) :=
    funext fun a => by push_cast; rfl
  rw [← hcast, hev2, hev1]
  have hfac (ι : Fin m ↪ Fin D) :
      (∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q),
        (((2 * E (ι q) : ℝ) : ℂ) - ((2 * E l : ℝ) : ℂ))) =
        (2 : ℂ) ^ (m * (D - 1)) *
          ∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), ((E (ι q) : ℂ) - (E l : ℂ)) := by
    have hinner (q : Fin m) :
        (∏ l ∈ Finset.univ.erase (ι q),
          (((2 * E (ι q) : ℝ) : ℂ) - ((2 * E l : ℝ) : ℂ))) =
          (2 : ℂ) ^ (D - 1) *
            ∏ l ∈ Finset.univ.erase (ι q), ((E (ι q) : ℂ) - (E l : ℂ)) := by
      have hsub : ∀ l : Fin D,
          (((2 * E (ι q) : ℝ) : ℂ) - ((2 * E l : ℝ) : ℂ)) =
            (2 : ℂ) * ((E (ι q) : ℂ) - (E l : ℂ)) := fun _ => by push_cast; ring
      simp_rw [hsub]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (D - 1) m]
  have hprod_eq : (∏ ι : Fin m ↪ Fin (2 ^ (k + 3)),
      ((∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q),
        (((2 * E (ι q) : ℝ) : ℂ) - ((2 * E l : ℝ) : ℂ))) *
        ∑ q : Fin m, (w q : ℂ) *
          finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q)))) =
      ∏ ι : Fin m ↪ Fin D,
        ((2 : ℂ) ^ (m * (D - 1)) *
          ((∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), ((E (ι q) : ℂ) - (E l : ℂ))) *
            ∑ q : Fin m, (w q : ℂ) *
              finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q)))) :=
    Finset.prod_congr rfl fun ι _ => by rw [hfac ι, mul_assoc]
  rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    mul_comm (m * (D - 1)) (D.descFactorial m)]

private theorem one_le_pauliTupleSlopePolynomial_lexHead (k : ℕ) {m : ℕ} (hm : m ≤ 2 ^ (k + 3))
    (w : Fin m → ℤ) (hw_cond : m < 2 ^ (k + 3) ∨ (∑ q : Fin m, w q) = 0) (hw_ne : w ≠ 0) :
    1 ≤ ‖lexHeadCoefficient (pauliTupleSlopePolynomial k m w)‖ := by
  obtain ⟨g, hg⟩ := pauliTupleSlopePolynomial_integral k m w
  obtain ⟨a, ha⟩ := lexHeadCoefficient_is_coeff (pauliTupleSlopePolynomial k m w)
  have he : GaussianInt.toComplex (g.coeff a) =
      lexHeadCoefficient (pauliTupleSlopePolynomial k m w) := by
    rw [← ha, ← hg, MvPolynomial.coeff_map]
  have hn := lexHeadCoefficient_ne_zero _
    (pauliTupleSlopePolynomial_ne_zero k hm w hw_cond hw_ne)
  rw [← he] at hn ⊢
  exact one_le_gaussianInt_norm _ hn

private theorem descFactorial_le_pow (D m : ℕ) : D.descFactorial m ≤ D ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le D m) ih

/-- Degree-`D^{O(1)}` Gaussian-integer injective-`m`-tuple terminal-slope resolvent polynomial:
1. `pauliTupleSlopePolynomial k m w` has Gaussian-integer coefficients, is nonzero with leading
   coefficient norm `≥ 1` whenever `w ≠ 0` and `(m < D ∨ ∑ q, w q = 0)`, and has exact total
   degree `D.descFactorial m * (m * (D - 1)) ≤ m * D ^ (m + 1)`.
2. At any simple orthonormal eigenbasis `(e, E)` of `H(x)`, its evaluation norm equals the product
   over `ι : Fin m ↪ Fin D` of the `m`-level Vandermonde product times
   `|∑_{q : Fin m} w_q Re ⟨e_{ι(q)}, Z_last e_{ι(q)}⟩|`.
3. Under standard Gaussian Pauli disorder on prefix `k + 3`, the sublevel event where some simple
   eigenbasis in `[-R, R]` and some `ι : Fin m ↪ Fin D` violate the normalized slope floor has
   measure at most `2 * d_m * r` (`d_m = D.descFactorial m * (m * (D - 1))`). -/
theorem pauliTupleSlopePolynomial_integrality_degree_and_sublevel :
    (∀ (k : ℕ) {m : ℕ} (_hm : m ≤ 2 ^ (k + 3)) (w : Fin m → ℤ),
      let D : ℕ := 2 ^ (k + 3)
      pauliTupleSlopePolynomial k m w ∈ (MvPolynomial.map GaussianInt.toComplex).range ∧
      ((m < D ∨ (∑ q : Fin m, w q) = 0) → w ≠ 0 →
        pauliTupleSlopePolynomial k m w ≠ 0 ∧
        1 ≤ ‖lexHeadCoefficient (pauliTupleSlopePolynomial k m w)‖ ∧
        (pauliTupleSlopePolynomial k m w).totalDegree = D.descFactorial m * (m * (D - 1)) ∧
        (pauliTupleSlopePolynomial k m w).totalDegree ≤ m * D ^ (m + 1))) ∧
    (∀ (k m : ℕ) (w : Fin m → ℤ) (x : Fin (Fintype.card (ChainLabel (k + 3))) → ℝ)
      {e : Fin (2 ^ (k + 3)) → Fin (2 ^ (k + 3)) → ℂ} {E : Fin (2 ^ (k + 3)) → ℝ},
      IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin (k + 3)) x) e E →
      let D : ℕ := 2 ^ (k + 3)
      ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ =
        ∏ ι : Fin m ↪ Fin D,
          ((∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), |E (ι q) - E l|) *
            |∑ q : Fin m, (w q : ℝ) *
              (finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re|)) ∧
    (∀ (k : ℕ) {m : ℕ} (_hm : m ≤ 2 ^ (k + 3)) (w : Fin m → ℤ),
      let D : ℕ := 2 ^ (k + 3)
      let N_m : ℕ := D.descFactorial m
      let d_m : ℕ := N_m * (m * (D - 1))
      (m < D ∨ (∑ q : Fin m, w q) = 0) → w ≠ 0 →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (R : ℝ),
        (Measure.pi fun _ : Fin (Fintype.card (ChainLabel (k + 3))) => gaussianReal 0 1)
          {x | ∃ (e : Fin D → Fin D → ℂ) (E : Fin D → ℝ),
            IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin (k + 3)) x) e E ∧
            (∀ j : Fin D, |E j| ≤ R) ∧
            ∃ ι : Fin m ↪ Fin D,
              |∑ q : Fin m, (w q : ℝ) *
                  (finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re| *
                (2 * R) ^ d_m * (∑ q : Fin m, |(w q : ℝ)|) ^ (N_m - 1) < r ^ d_m} ≤
          ENNReal.ofReal (2 * (d_m : ℝ) * r)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k m hm w D
    refine ⟨pauliTupleSlopePolynomial_integral k m w, fun hw_cond hw_ne => ?_⟩
    have hdeg := pauliTupleSlopePolynomial_totalDegree k hm w hw_cond hw_ne
    dsimp only at hdeg
    refine ⟨pauliTupleSlopePolynomial_ne_zero k hm w hw_cond hw_ne,
      one_le_pauliTupleSlopePolynomial_lexHead k hm w hw_cond hw_ne, hdeg, ?_⟩
    rw [hdeg]
    calc D.descFactorial m * (m * (D - 1))
        ≤ D ^ m * (m * D) :=
          Nat.mul_le_mul (descFactorial_le_pow D m) (Nat.mul_le_mul_left m (Nat.sub_le D 1))
      _ = m * D ^ (m + 1) := by rw [pow_succ]; ring
  · intro k m w x e E heb D
    rw [pauliTupleSlopePolynomial_eval_ortho k m w x heb, norm_prod]
    refine Finset.prod_congr rfl fun ι _ => ?_
    rw [norm_mul, norm_prod]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      rw [norm_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    · have hreal_sum : (∑ q : Fin m, (w q : ℂ) *
          finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))) =
          ((∑ q : Fin m, (w q : ℝ) *
            (finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have him := hermitian_inner_self_im_zero (terminalZ_isHermitian k) (e (ι q))
        have hre_self : finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q)) =
            ((finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re : ℂ) := by
          apply Complex.ext <;> simp [him]
        conv_lhs => rw [hre_self]
        rw [Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [hreal_sum, Complex.norm_real, Real.norm_eq_abs]
  · intro k m hm w D N_m d_m hw_cond hw_ne r hr0 hr1 R
    have hne := pauliTupleSlopePolynomial_ne_zero k hm w hw_cond hw_ne
    have hlex := one_le_pauliTupleSlopePolynomial_lexHead k hm w hw_cond hw_ne
    have hdeg := pauliTupleSlopePolynomial_totalDegree k hm w hw_cond hw_ne
    dsimp only at hdeg
    have hdeg_eq : (pauliTupleSlopePolynomial k m w).totalDegree = d_m := hdeg
    have hsub := gaussian_mvPolynomial_sublevel (pauliTupleSlopePolynomial k m w) hne hr0 hr1
    rw [hdeg_eq] at hsub
    refine (measure_mono ?_).trans hsub
    rintro x ⟨e, E, heb, hE_le, ι₀, hlt⟩
    change ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ <
      ‖lexHeadCoefficient (pauliTupleSlopePolynomial k m w)‖ * r ^ d_m
    have hR_nn : 0 ≤ R := (abs_nonneg (E 0)).trans (hE_le 0)
    have hev := pauliTupleSlopePolynomial_eval_ortho k m w x heb
    dsimp only at hev
    have hnorm_ev : ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ =
        (∏ ι : Fin m ↪ Fin D, ∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), |E (ι q) - E l|) *
          ∏ ι : Fin m ↪ Fin D,
            |∑ q : Fin m, (w q : ℝ) *
              (finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re| := by
      rw [hev, norm_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ι _ => ?_
      rw [norm_mul, norm_prod]
      congr 1
      · refine Finset.prod_congr rfl fun q _ => ?_
        rw [norm_prod]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      · have hreal_sum : (∑ q : Fin m, (w q : ℂ) *
            finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))) =
            ((∑ q : Fin m, (w q : ℝ) *
              (finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have him := hermitian_inner_self_im_zero (terminalZ_isHermitian k) (e (ι q))
          have hre_self : finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q)) =
              ((finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re : ℂ) := by
            apply Complex.ext <;> simp [him]
          conv_lhs => rw [hre_self]
          rw [Complex.ofReal_mul, Complex.ofReal_intCast]
        rw [hreal_sum, Complex.norm_real, Real.norm_eq_abs]
    have hvand_le : (∏ ι : Fin m ↪ Fin D, ∏ q : Fin m,
        ∏ l ∈ Finset.univ.erase (ι q), |E (ι q) - E l|) ≤ (2 * R) ^ d_m := by
      have h1 (ι : Fin m ↪ Fin D) (q : Fin m) :
          (∏ l ∈ Finset.univ.erase (ι q), |E (ι q) - E l|) ≤ (2 * R) ^ (D - 1) := by
        calc (∏ l ∈ Finset.univ.erase (ι q), |E (ι q) - E l|)
            ≤ ∏ _l ∈ Finset.univ.erase (ι q), (2 * R) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l _ =>
                (abs_sub _ _).trans (by linarith [hE_le (ι q), hE_le l])
          _ = (2 * R) ^ (D - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin]
      have h2 (ι : Fin m ↪ Fin D) :
          (∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), |E (ι q) - E l|) ≤
            (2 * R) ^ (m * (D - 1)) := by
        refine (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          fun q _ => h1 ι q).trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (D - 1) m]
      refine (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => abs_nonneg _) fun ι _ => h2 ι).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, mul_comm (m * (D - 1)) (D.descFactorial m)]
    let F_slp (ι : Fin m ↪ Fin D) : ℝ :=
      |∑ q : Fin m, (w q : ℝ) *
        (finiteComplexInner (e (ι q)) (BoundaryField.terminalZ k *ᵥ e (ι q))).re|
    have hF_le (ι : Fin m ↪ Fin D) : F_slp ι ≤ ∑ q : Fin m, |(w q : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul]
      have hv1 : finiteComplexInner (e (ι q)) (e (ι q)) = 1 := by
        simpa using heb.orth (ι q) (ι q)
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_terminalZ_expectation_le_one k hv1)
    have hprod_slp : (∏ ι : Fin m ↪ Fin D, F_slp ι) ≤
        F_slp ι₀ * (∑ q : Fin m, |(w q : ℝ)|) ^ (N_m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ F_slp (Finset.mem_univ ι₀)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun ι _ => hF_le ι).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have htot : ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ ≤
        F_slp ι₀ * (2 * R) ^ d_m * (∑ q : Fin m, |(w q : ℝ)|) ^ (N_m - 1) := by
      rw [hnorm_ev]
      have hm_prod := mul_le_mul hvand_le hprod_slp
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (pow_nonneg (by linarith) _)
      exact hm_prod.trans_eq (by ring)
    exact (htot.trans_lt hlt).trans_le (le_mul_of_one_le_left (pow_nonneg hr0.le _) hlex)

/-! ## Section 3: Sub-Factorial (`2^{D^{O(m)}}`) `Nat.find`-Free Threshold for Sparse Torus Modes -/

/-- Exact degree `D.descFactorial m * (m * (D - 1))` of `pauliTupleSlopePolynomial k m w`. -/
def tupleSlopeDeg (k m : ℕ) : ℕ :=
  (2 ^ (k + 3)).descFactorial m * (m * (2 ^ (k + 3) - 1))

/-- Sublevel parameter allocating `(1 / 3) * (1 / 2) ^ D` Gaussian tail budget across `(m - 1)`-sparse modes. -/
def tupleSlopeParam (k m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) / (6 * (extModeBound k : ℝ) * (tupleSlopeDeg k m : ℝ))

/-- Terminal phase-slope lower floor certified by `pauliTupleSlopePolynomial` on `(m - 1)`-sparse modes. -/
def tupleMinSlope (k m : ℕ) : ℝ :=
  tupleSlopeParam k m ^ tupleSlopeDeg k m /
    (2 * (2 * extSpecCap k) ^ tupleSlopeDeg k m *
      (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ ((2 ^ (k + 3)).descFactorial m - 1))

/-- Factorial-free uniform micro-grid count partitioning `[-R_0(k), R_0(k)]` for `(m - 1)`-sparse modes. -/
def tupleMicroGridCount (k m : ℕ) : ℕ :=
  Nat.ceil (extBoxRadius k * max (6 / extMinGap k) (2 * extCurvCap k / tupleMinSlope k m)) + 1

/-- Explicit factorial-free closed-form exterior threshold `T_tuple(k, m)` for `(m - 1)`-sparse modes. -/
def explicitTupleModeThreshold (k m : ℕ) : ℝ :=
  max 1 (((tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (k + 3) : ℕ) *
    (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m)) / (tupleMinSlope k m * extOscBudget k))

/-- Subset of Fejér torus modes on prefix `k` whose support has cardinality at most `m - 1`. -/
def sparseTorusModes (k m : ℕ) :
    Finset ({i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ) :=
  (extTorusModes k).filter fun ν =>
    (Finset.univ.filter fun q => ν q ≠ 0).card ≤ m - 1

private theorem card_supp_extLiftToFin_le (k m : ℕ) (hm1 : 1 ≤ m)
    {ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ}
    (hν : ν ∈ sparseTorusModes k m) :
    (Finset.univ.filter fun j : Fin (2 ^ (k + 3)) => extLiftToFin k ν j ≠ 0).card ≤ m := by
  let K := k + 3
  let r_anc := extAnchor K
  let q_eqv := qubitConfigFin K
  have hν_sp : (Finset.univ.filter fun q => ν q ≠ 0).card ≤ m - 1 :=
    (Finset.mem_filter.mp hν).2
  let S_cfg := Finset.univ.filter fun b : Fin K → Bool => BoundaryField.liftPacket r_anc ν b ≠ 0
  have hcard_eq : (Finset.univ.filter fun j : Fin (2 ^ K) => extLiftToFin k ν j ≠ 0).card =
      S_cfg.card := by
    refine Finset.card_bij (fun j _ => q_eqv.symm j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h
      exact q_eqv.symm.injective h
    · intro b hb
      exact ⟨q_eqv b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [extLiftToFin, r_anc, q_eqv, K] using (Finset.mem_filter.mp hb).2⟩,
        q_eqv.symm_apply_apply b⟩
  rw [hcard_eq]
  let S_off := (Finset.univ.filter fun q : {i : Fin K → Bool // i ≠ r_anc} => ν q ≠ 0).map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : S_cfg ⊆ insert r_anc S_off := by
    intro b hb
    by_cases hbr : b = r_anc
    · subst hbr
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_map.mpr ⟨⟨b, hbr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hne := (Finset.mem_filter.mp hb).2
      rwa [BoundaryField.lift_off_anchor r_anc ν ⟨b, hbr⟩] at hne
  calc S_cfg.card
      ≤ (insert r_anc S_off).card := Finset.card_le_card hsub
    _ ≤ S_off.card + 1 := Finset.card_insert_le _ _
    _ = (Finset.univ.filter fun q => ν q ≠ 0).card + 1 := by rw [Finset.card_map]
    _ ≤ (m - 1) + 1 := Nat.add_le_add_right hν_sp 1
    _ = m := Nat.sub_add_cancel hm1

/-- Deterministic extraction of an `m`-element superset and injection `Fin m ↪ Fin D` covering the
support of a lifted `(m - 1)`-sparse torus mode. -/
private def sparseModeEmbedding (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ 2 ^ (k + 3))
    {ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ}
    (hν : ν ∈ sparseTorusModes k m) : Fin m ↪ Fin (2 ^ (k + 3)) :=
  let S₀ := Finset.univ.filter fun j : Fin (2 ^ (k + 3)) => extLiftToFin k ν j ≠ 0
  have hS₀_le : S₀.card ≤ m := card_supp_extLiftToFin_le k m hm1 hν
  have hm_univ : m ≤ Fintype.card (Fin (2 ^ (k + 3))) := by rw [Fintype.card_fin]; exact hmD
  let S_full := (Finset.exists_superset_card_eq hS₀_le hm_univ).choose
  have hS_card : Fintype.card (Fin m) = S_full.card := by
    rw [Fintype.card_fin]
    exact (Finset.exists_superset_card_eq hS₀_le hm_univ).choose_spec.2.symm
  (Function.Embedding.exists_of_card_eq_finset hS_card).choose

private def sparseModeWeight (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ 2 ^ (k + 3))
    {ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ}
    (hν : ν ∈ sparseTorusModes k m) : Fin m → ℤ :=
  fun q => extLiftToFin k ν (sparseModeEmbedding k hm1 hmD hν q)

private theorem sparseModeWeight_spec (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ 2 ^ (k + 3))
    {ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ}
    (hν : ν ∈ sparseTorusModes k m) :
    let ι := sparseModeEmbedding k hm1 hmD hν
    let w := sparseModeWeight k hm1 hmD hν
    (∑ q : Fin m, w q) = 0 ∧
    w ≠ 0 ∧
    (∑ q : Fin m, |(w q : ℝ)|) ≤ 2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) ∧
    (∀ f : Fin (2 ^ (k + 3)) → ℝ,
      (∑ j : Fin (2 ^ (k + 3)), (extLiftToFin k ν j : ℝ) * f j) =
        ∑ q : Fin m, (w q : ℝ) * f (ι q)) := by
  intro ι w
  let D := 2 ^ (k + 3)
  let c := extLiftToFin k ν
  let S₀ := Finset.univ.filter fun j : Fin D => c j ≠ 0
  have hS₀_le : S₀.card ≤ m := card_supp_extLiftToFin_le k m hm1 hν
  have hm_univ : m ≤ Fintype.card (Fin D) := by rw [Fintype.card_fin]; exact hmD
  let S_full := (Finset.exists_superset_card_eq hS₀_le hm_univ).choose
  have hS₀_sub : S₀ ⊆ S_full :=
    (Finset.exists_superset_card_eq hS₀_le hm_univ).choose_spec.1
  have hS_card : Fintype.card (Fin m) = S_full.card := by
    rw [Fintype.card_fin]
    exact (Finset.exists_superset_card_eq hS₀_le hm_univ).choose_spec.2.symm
  have hmap_ι : Finset.univ.map ι = S_full :=
    (Function.Embedding.exists_of_card_eq_finset hS_card).choose_spec
  have hc_zero_outside {j : Fin D} (hj : j ∉ S_full) : c j = 0 := by
    by_contra hne
    exact hj (hS₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
  have hsum_gen {R : Type} [AddCommMonoid R] (g : Fin D → R)
      (hg0 : ∀ j, c j = 0 → g j = 0) :
      (∑ j : Fin D, g j) = ∑ q : Fin m, g (ι q) := by
    have hsub_sum : (∑ j ∈ S_full, g j) = ∑ j : Fin D, g j :=
      Finset.sum_subset (Finset.subset_univ S_full) fun j _ hnot => hg0 j (hc_zero_outside hnot)
    rw [← hsub_sum, ← hmap_ι, Finset.sum_map]
  obtain ⟨_, _, hS_props, hS_l1⟩ := extTorusModes_props k
  have hν_ext : ν ∈ extTorusModes k := (Finset.mem_filter.mp hν).1
  have hc_mem : c ∈ (extTorusModes k).image (extLiftToFin k) :=
    Finset.mem_image.mpr ⟨ν, hν_ext, rfl⟩
  obtain ⟨hbal_c, hne_c⟩ := hS_props c hc_mem
  have hw_bal : (∑ q : Fin m, w q) = 0 :=
    (hsum_gen c (fun _ h => h)).symm.trans (show (∑ j, c j) = 0 from hbal_c)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hne_c
    funext j
    by_cases hj : j ∈ S_full
    · rw [← hmap_ι] at hj
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hj
      exact congrFun hw0 q
    · exact hc_zero_outside hj
  have hw_l1 : (∑ q : Fin m, |(w q : ℝ)|) ≤ 2 * ((D : ℕ) : ℝ) * (extFejerCutoff k : ℝ) :=
    (hsum_gen (fun j => |(c j : ℝ)|) (fun _ h => by rw [h]; simp)).symm.trans_le (hS_l1 ν hν_ext)
  refine ⟨hw_bal, hw_ne, hw_l1, fun f => ?_⟩
  exact hsum_gen (fun j => (c j : ℝ) * f j) (fun _ h => by rw [h]; simp)

/-- Bad coupling-coordinate set for `(m - 1)`-sparse slope polynomials on prefix `k`. -/
def tupleBadSlp (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ 2 ^ (k + 3)) :
    Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
  ⋃ ν ∈ (sparseTorusModes k m).attach,
    let w := sparseModeWeight k hm1 hmD ν.2
    {x | ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ <
      ‖lexHeadCoefficient (pauliTupleSlopePolynomial k m w)‖ *
        tupleSlopeParam k m ^ (pauliTupleSlopePolynomial k m w).totalDegree}

/-- Combined bad coupling-coordinate set (`extBadBox ∪ extBadGap ∪ tupleBadSlp`) for `(m - 1)`-sparse modes. -/
def tupleBadIdx (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ 2 ^ (k + 3)) :
    Set (Fin (Fintype.card (ChainLabel (k + 3))) → ℝ) :=
  extBadBox k ∪ extBadGap k ∪ tupleBadSlp k hm1 hmD

private theorem tupleParams_basic {k m : ℕ} (hk10 : 10 ≤ k) (hm2 : 2 ≤ m)
    (hmD : m ≤ 2 ^ (k + 3)) :
    0 < tupleSlopeDeg k m ∧
    0 < tupleSlopeParam k m ∧
    tupleSlopeParam k m ≤ 1 ∧
    0 < tupleMinSlope k m ∧
    0 < tupleMicroGridCount k m ∧
    1 ≤ explicitTupleModeThreshold k m := by
  obtain ⟨_, _, _, hN_pos, _, _, hRspec_ge1, _, _, _, _, _, _, _, _, _, _⟩ := extParams_basic hk10
  have hD_pos : 0 < 2 ^ (k + 3) := Nat.two_pow_pos _
  have hD_gt1 : 1 < 2 ^ (k + 3) := by
    have : 2 ^ 1 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdesc_pos : 0 < (2 ^ (k + 3)).descFactorial m :=
    Nat.descFactorial_pos.mpr hmD
  have hd_pos : 0 < tupleSlopeDeg k m := by
    unfold tupleSlopeDeg
    exact Nat.mul_pos hdesc_pos (Nat.mul_pos (by omega) (by omega))
  have hr_pos : 0 < tupleSlopeParam k m := by
    unfold tupleSlopeParam
    have hden : 0 < 6 * (extModeBound k : ℝ) * (tupleSlopeDeg k m : ℝ) :=
      mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hN_pos)) (Nat.cast_pos.mpr hd_pos)
    exact div_pos (by positivity) hden
  have hr_le1 : tupleSlopeParam k m ≤ 1 := by
    unfold tupleSlopeParam
    have h1 : (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn1 : (1 : ℝ) ≤ (extModeBound k : ℝ) := by exact_mod_cast hN_pos
    have hd1 : (1 : ℝ) ≤ (tupleSlopeDeg k m : ℝ) := by exact_mod_cast hd_pos
    have h2 : (1 : ℝ) ≤ 6 * (extModeBound k : ℝ) * (tupleSlopeDeg k m : ℝ) := by nlinarith
    exact div_le_one_of_le₀ (h1.trans h2) (by linarith)
  have hm_min_pos : 0 < tupleMinSlope k m := by
    unfold tupleMinSlope
    have hfejer_pos : 0 < (extFejerCutoff k : ℝ) := by unfold extFejerCutoff; positivity
    have hbase : 0 < 2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ) :=
      mul_pos (mul_pos two_pos (by positivity)) hfejer_pos
    exact div_pos (pow_pos hr_pos _)
      (mul_pos (mul_pos two_pos (pow_pos (by linarith only [hRspec_ge1]) _)) (pow_pos hbase _))
  exact ⟨hd_pos, hr_pos, hr_le1, hm_min_pos, Nat.succ_pos _, le_max_left _ _⟩

private theorem tupleBadIdx_measure_le {k m : ℕ} (hk10 : 10 ≤ k) (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    (hmD : m ≤ 2 ^ (k + 3)) :
    MeasurableSet (tupleBadIdx k hm1 hmD) ∧
    pathPauliDisorderLaw (extCoordMap k ⁻¹' tupleBadIdx k hm1 hmD) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) := by
  classical
  obtain ⟨hm_card, hd_gap, _, hN_pos, _, hR0_ge1, _, hr_gap_pos, hr_gap_le1, _, _, _, _, _, _, _, _⟩ :=
    extParams_basic hk10
  obtain ⟨hd_slp, hr_slp_pos, hr_slp_le1, _, _, _⟩ := tupleParams_basic hk10 hm2 hmD
  obtain ⟨hΛ_card, _, _, _⟩ := extTorusModes_props k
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
  have hBadSlp_meas : MeasurableSet (tupleBadSlp k hm1 hmD) :=
    (sparseTorusModes k m).attach.finite_toSet.measurableSet_biUnion fun ν _ =>
      (isOpen_lt ((pauliTupleSlopePolynomial k m (sparseModeWeight k hm1 hmD ν.2)).continuous_eval.comp
        (continuous_pi fun a => Complex.continuous_ofReal.comp (continuous_apply a))).norm
        continuous_const).measurableSet
  have hBadIdx_meas : MeasurableSet (tupleBadIdx k hm1 hmD) :=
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
            dsimp only [Idx]; rw [Fintype.card_fin, hm_card]; ring
    have hexp_bound : 2 * (m_dim : ℝ) * Real.exp (-extBoxRadius k ^ 2 / 2) ≤
        (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D := by
      have hR0_sq : extBoxRadius k ^ 2 / 2 = (2 : ℝ) ^ (2 * K - 1) := by
        unfold extBoxRadius
        have h1 : ((2 : ℝ) ^ K) ^ 2 = (2 : ℝ) ^ (2 * K - 1) * 2 := by
          rw [← pow_mul, ← pow_succ]; congr 1; dsimp only [K]; omega
        change ((2 : ℝ) ^ K) ^ 2 / 2 = _; rw [h1]; ring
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
          have hmD_ineq : 6 * (12 * K - 9) ≤ 3 * 2 ^ K + 1 := by
            have hle : K - 12 ≤ 2 ^ (K - 13) := by
              have hlt := Nat.lt_two_pow_self (n := K - 13); dsimp only [K] at hlt ⊢; omega
            have h2K13 : 2 ^ 13 * (K - 12) ≤ 2 ^ K := by
              calc 2 ^ 13 * (K - 12) ≤ 2 ^ 13 * 2 ^ (K - 13) := Nat.mul_le_mul_left _ hle
                _ = 2 ^ K := by rw [← pow_add]; congr 1; dsimp only [K]; omega
            dsimp only [K] at h2K13 ⊢; omega
          have hm_le : 6 * (m_dim : ℝ) ≤ 3 * (D : ℝ) + 1 := by
            dsimp only [m_dim, D]; exact_mod_cast hmD_ineq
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
  have hSlp_prob : μ_idx (tupleBadSlp k hm1 hmD) ≤ ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D) := by
    unfold tupleBadSlp
    refine (measure_biUnion_finset_le (sparseTorusModes k m).attach _).trans ?_
    have hterm (ν : {ν // ν ∈ sparseTorusModes k m}) (_hν : ν ∈ (sparseTorusModes k m).attach) :
        let w := sparseModeWeight k hm1 hmD ν.2
        μ_idx {x | ‖MvPolynomial.eval (fun a => (x a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ <
          ‖lexHeadCoefficient (pauliTupleSlopePolynomial k m w)‖ *
            tupleSlopeParam k m ^ (pauliTupleSlopePolynomial k m w).totalDegree} ≤
        ENNReal.ofReal (2 * (tupleSlopeDeg k m : ℝ) * tupleSlopeParam k m) := by
      intro w
      obtain ⟨hw_bal, hw_ne, _, _⟩ := sparseModeWeight_spec k hm1 hmD ν.2
      have hmv := gaussian_mvPolynomial_sublevel (pauliTupleSlopePolynomial k m w)
        (pauliTupleSlopePolynomial_ne_zero k hmD w (Or.inr hw_bal) hw_ne) hr_slp_pos hr_slp_le1
      have hdeg := pauliTupleSlopePolynomial_totalDegree k hmD w (Or.inr hw_bal) hw_ne
      dsimp only at hdeg
      exact hmv.trans_eq (by unfold tupleSlopeDeg; rw [hdeg])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hsp_card : (sparseTorusModes k m).card ≤ extModeBound k :=
      (Finset.card_filter_le _ _).trans hΛ_card
    have hcard_r : ((sparseTorusModes k m).card : ℝ) ≤ (extModeBound k : ℝ) := by
      exact_mod_cast hsp_card
    have hrhs_nn : 0 ≤ 2 * (tupleSlopeDeg k m : ℝ) * tupleSlopeParam k m :=
      mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) hr_slp_pos.le
    calc ((sparseTorusModes k m).card : ℝ) * (2 * (tupleSlopeDeg k m : ℝ) * tupleSlopeParam k m)
        ≤ (extModeBound k : ℝ) * (2 * (tupleSlopeDeg k m : ℝ) * tupleSlopeParam k m) :=
          mul_le_mul_of_nonneg_right hcard_r hrhs_nn
      _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ D := by
          unfold tupleSlopeParam
          have hn_ne : (extModeBound k : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
          have hd_ne : (tupleSlopeDeg k m : ℝ) ≠ 0 := by exact_mod_cast hd_slp.ne'
          dsimp only [D, K]
          field_simp [hn_ne, hd_ne]; ring
  have hmp_coord := gaussian_pauli_prefix_coordinates_law (k + 1)
  have hpre : pathPauliDisorderLaw (extCoordMap k ⁻¹' tupleBadIdx k hm1 hmD) =
      μ_idx (tupleBadIdx k hm1 hmD) :=
    hmp_coord.measure_preimage hBadIdx_meas.nullMeasurableSet
  rw [hpre]
  unfold tupleBadIdx
  have hunion : μ_idx (extBadBox k ∪ extBadGap k ∪ tupleBadSlp k hm1 hmD) ≤
      μ_idx (extBadBox k) + μ_idx (extBadGap k) + μ_idx (tupleBadSlp k hm1 hmD) :=
    (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  refine hunion.trans ((add_le_add (add_le_add hBox_prob hGap_prob) hSlp_prob).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private theorem tupleOrderedBasis_slope_lower {k m : ℕ} (hk10 : 10 ≤ k)
    (hm1 : 1 ≤ m) (hm2 : 2 ≤ m) (hmD : m ≤ 2 ^ (k + 3))
    {η : PathPauliDisorder} (hη_zero : η (terminalCoordinate k) = 0)
    {cq : ℝ}
    (hx_not_Slp : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉
      tupleBadSlp k hm1 hmD)
    (hE_le : ∀ b, |BoundaryField.orderedBoundaryEnergy η k cq b| ≤ extSpecCap k)
    (hinj_cq : Function.Injective (BoundaryField.boundaryHermitian η k cq).eigenvalues)
    {ν : {i : Fin (k + 3) → Bool // i ≠ extAnchor (k + 3)} → ℤ}
    (hν : ν ∈ sparseTorusModes k m) :
    2 * tupleMinSlope k m ≤ |deriv (extPhaseDetuning η k ν) cq| := by
  classical
  obtain ⟨_, _, _, _, _, _, hRspec_ge1, _, _, _, _, _, _, _, _, _, _⟩ := extParams_basic hk10
  obtain ⟨_, hr_slp_pos, _, _, _, _⟩ := tupleParams_basic hk10 hm2 hmD
  let K := k + 3
  let D : ℕ := 2 ^ K
  let q_eqv := qubitConfigFin K
  let eqv_fin := Fintype.equivFin (FiniteQubitConfiguration (Fin ((k + 1) + 2)))
  let x_cq := extCoordMap k (Function.update η (terminalCoordinate k) cq)
  let ι₀ := sparseModeEmbedding k hm1 hmD hν
  let w := sparseModeWeight k hm1 hmD hν
  obtain ⟨hw_bal, hw_ne, hw_l1, hw_sum_eq⟩ := sparseModeWeight_spec k hm1 hmD hν
  have hnot_sub : ¬ ‖MvPolynomial.eval (fun a => (x_cq a : ℂ))
      (pauliTupleSlopePolynomial k m w)‖ <
      ‖lexHeadCoefficient (pauliTupleSlopePolynomial k m w)‖ *
        tupleSlopeParam k m ^ (pauliTupleSlopePolynomial k m w).totalDegree :=
    fun hlt => hx_not_Slp (mem_iUnion₂.mpr ⟨⟨ν, hν⟩, Finset.mem_attach _ _, hlt⟩)
  push Not at hnot_sub
  have hdeg_w := pauliTupleSlopePolynomial_totalDegree k hmD w (Or.inr hw_bal) hw_ne
  dsimp only at hdeg_w
  have hdeg_eq : (pauliTupleSlopePolynomial k m w).totalDegree = tupleSlopeDeg k m := hdeg_w
  rw [hdeg_eq] at hnot_sub
  have hlex1 := one_le_pauliTupleSlopePolynomial_lexHead k hmD w (Or.inr hw_bal) hw_ne
  have hr_pow_le : tupleSlopeParam k m ^ tupleSlopeDeg k m ≤
      ‖MvPolynomial.eval (fun a => (x_cq a : ℂ)) (pauliTupleSlopePolynomial k m w)‖ :=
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
    rw [← hupd_H]; exact reindex_pathHamiltonian _
  have hB_re : Matrix.reindex q_eqv.symm q_eqv.symm
      (spectralEnsembleMatrix (chainPauliFin K) x_cq) =
      BoundaryField.boundaryHamiltonian η k cq := by
    ext b1 b2; simp [← hmat_cq]
  let e_num_cq (j r : Fin D) : ℂ := extOrderedBasis η k cq (q_eqv.symm j) (q_eqv.symm r)
  let E_num_cq (j : Fin D) : ℝ := BoundaryField.orderedBoundaryEnergy η k cq (q_eqv.symm j)
  have heb_num_cq : IsOrthoEigenBasis (spectralEnsembleMatrix (chainPauliFin K) x_cq)
      e_num_cq E_num_cq :=
    IsOrthoEigenBasis.ofReindex q_eqv.symm
      (hB_re.symm ▸ isOrthoEigenBasis_extOrderedBasis η k cq)
  have heval_norm := pauliTupleSlopePolynomial_integrality_degree_and_sublevel.2.1 k m w x_cq
    heb_num_cq
  dsimp only at heval_norm
  rw [heval_norm, Finset.prod_mul_distrib] at hr_pow_le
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
      |∑ q : Fin m, (w q : ℝ) * s_diag (ι₀ q)| := by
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
    rw [hd_sum.deriv, abs_neg, ← hw_sum_eq s_diag]
    congr 1
    simp_rw [hs_eq_deriv]
    exact (Equiv.sum_comp q_eqv.symm
      (fun b => (BoundaryField.liftPacket (extAnchor K) ν b : ℝ) *
        deriv (fun u => BoundaryField.orderedBoundaryEnergy η k u b) cq)).symm
  have hvand_le : (∏ ι : Fin m ↪ Fin D, ∏ q : Fin m,
      ∏ l ∈ Finset.univ.erase (ι q), |E_num_cq (ι q) - E_num_cq l|) ≤
      (2 * extSpecCap k) ^ tupleSlopeDeg k m := by
    have hinner (ι : Fin m ↪ Fin D) (q : Fin m) :
        (∏ l ∈ Finset.univ.erase (ι q), |E_num_cq (ι q) - E_num_cq l|) ≤
          (2 * extSpecCap k) ^ (D - 1) := by
      calc (∏ l ∈ Finset.univ.erase (ι q), |E_num_cq (ι q) - E_num_cq l|)
          ≤ ∏ _l ∈ Finset.univ.erase (ι q), (2 * extSpecCap k) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l _ =>
              (abs_sub _ _).trans (by linarith [hE_le (q_eqv.symm (ι q)), hE_le (q_eqv.symm l)])
        _ = (2 * extSpecCap k) ^ (D - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
    have hmid (ι : Fin m ↪ Fin D) :
        (∏ q : Fin m, ∏ l ∈ Finset.univ.erase (ι q), |E_num_cq (ι q) - E_num_cq l|) ≤
          (2 * extSpecCap k) ^ (m * (D - 1)) := by
      refine (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
        fun q _ => hinner ι q).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (D - 1) m]
    refine (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => abs_nonneg _) fun ι _ => hmid ι).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, mul_comm (m * (D - 1)) (D.descFactorial m)]
    rfl
  have htuple_le : (∏ ι : Fin m ↪ Fin D, |∑ q : Fin m, (w q : ℝ) * s_diag (ι q)|) ≤
      |deriv (extPhaseDetuning η k ν) cq| *
        (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.descFactorial m - 1) := by
    let Ft (ι : Fin m ↪ Fin D) := |∑ q : Fin m, (w q : ℝ) * s_diag (ι q)|
    have hFt_le (ι : Fin m ↪ Fin D) : Ft ι ≤ 2 * (D : ℝ) * (extFejerCutoff k : ℝ) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)).trans hw_l1
      rw [abs_mul]
      have hv1 : finiteComplexInner (e_num_cq (ι q)) (e_num_cq (ι q)) = 1 := by
        simpa using heb_num_cq.orth (ι q) (ι q)
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_terminalZ_expectation_le_one k hv1)
    have herase : (∏ ι ∈ Finset.univ.erase ι₀, Ft ι) ≤
        (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.descFactorial m - 1) := by
      refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun ι _ => hFt_le ι).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [← Finset.mul_prod_erase Finset.univ Ft (Finset.mem_univ ι₀)]
    have h0_eq : Ft ι₀ = |deriv (extPhaseDetuning η k ν) cq| := hξ'_cq_val.symm
    rw [h0_eq]
    exact mul_le_mul_of_nonneg_left herase (abs_nonneg _)
  have h2R_pos : 0 < (2 * extSpecCap k) ^ tupleSlopeDeg k m :=
    pow_pos (by linarith only [hRspec_ge1]) _
  have h2DM_pos : 0 < (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.descFactorial m - 1) := by
    have hM_pos : 0 < (extFejerCutoff k : ℝ) := by unfold extFejerCutoff; positivity
    exact pow_pos (mul_pos (mul_pos two_pos (by dsimp only [D]; positivity)) hM_pos) _
  have htot_le : tupleSlopeParam k m ^ tupleSlopeDeg k m ≤
      |deriv (extPhaseDetuning η k ν) cq| *
        ((2 * extSpecCap k) ^ tupleSlopeDeg k m *
          (2 * (D : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.descFactorial m - 1)) := by
    have hm_prod := mul_le_mul hvand_le htuple_le
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) h2R_pos.le
    exact hr_pow_le.trans (hm_prod.trans_eq (by ring))
  unfold tupleMinSlope
  dsimp only [D, K] at h2DM_pos htot_le ⊢
  have hden_pos : 0 < 2 * (2 * extSpecCap k) ^ tupleSlopeDeg k m *
      (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^
        ((2 ^ (k + 3)).descFactorial m - 1) :=
    mul_pos (mul_pos two_pos h2R_pos) h2DM_pos
  rw [← mul_div_assoc, div_le_iff₀ hden_pos]
  linarith only [htot_le, show |deriv (extPhaseDetuning η k ν) cq| *
      (2 * (2 * extSpecCap k) ^ tupleSlopeDeg k m *
        (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^
          ((2 ^ (k + 3)).descFactorial m - 1)) =
    2 * (|deriv (extPhaseDetuning η k ν) cq| *
      ((2 * extSpecCap k) ^ tupleSlopeDeg k m *
        (2 * ((2 ^ (k + 3) : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^
          ((2 ^ (k + 3)).descFactorial m - 1))) by ring]

private theorem explicitTupleModeThreshold_doubly_exp_upper {m : ℕ} (hm2 : 2 ≤ m) :
    ∀ᶠ k : ℕ in atTop,
      explicitTupleModeThreshold k m ≤ (2 : ℝ) ^ ((2 ^ (k + 3)) ^ (2 * m + 6)) := by
  have hm_lt_pow : ∀ᶠ k : ℕ in atTop, max 32 m ≤ 2 ^ k := by
    have hlim := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
    exact hlim.eventually_ge_atTop (max 32 m)
  filter_upwards [eventually_ge_atTop 20, hm_lt_pow] with k hk20 hk_pow
  have hk10 : 10 ≤ k := by omega
  let K := k + 3
  let D : ℕ := 2 ^ K
  have hm_2k : m ≤ 2 ^ k := (le_max_right 32 m).trans hk_pow
  have hmD : m ≤ D := by
    dsimp only [D, K]
    calc m ≤ 2 ^ k := hm_2k
      _ ≤ 2 ^ k * 8 := Nat.le_mul_of_pos_right _ (by decide)
      _ = 2 ^ (k + 3) := by rw [pow_add]; rfl
  obtain ⟨_, _, _, _, _, hR0_ge1, hRspec_ge1, _, _, hγ_pos, _, _, _, _, hκ_nn, _, _⟩ :=
    extParams_basic hk10
  obtain ⟨_, _, _, hm_min_pos, _, _⟩ := tupleParams_basic hk10 hm2 hmD
  -- Bound every constituent of `explicitTupleModeThreshold k m` by powers of `2` with exponent `≤ D ^ (2 * m + 5)`.
  have hD_ge : 2 ^ 23 ≤ D := by
    dsimp only [D, K]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hD_pos : 0 < D := Nat.two_pow_pos K
  have hK_le_D : K ≤ D := (Nat.lt_two_pow_self (n := K)).le
  have h4K20 : 4 * K + 20 ≤ D := by
    have hlt4 : K - 4 + 1 ≤ 2 ^ (K - 4) := Nat.lt_two_pow_self (n := K - 4)
    have h16 : 16 * (K - 4 + 1) ≤ D := by
      calc 16 * (K - 4 + 1) ≤ 2 ^ 4 * 2 ^ (K - 4) := Nat.mul_le_mul_left 16 hlt4
        _ = 2 ^ K := by rw [← pow_add]; congr 1; dsimp only [K]; omega
    dsimp only [K] at h16 ⊢
    omega
  -- 1. `2 * extSpecCap k ≤ 2 ^ (2 * K + 6)`
  have h2R_le : 2 * extSpecCap k ≤ (2 : ℝ) ^ (2 * K + 6) := by
    unfold extSpecCap extBoxRadius
    have h12 : (2 * ((12 * K - 9 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (K + 6) := by
      have hnat : 2 * (12 * K - 9) ≤ 2 ^ 6 * 2 ^ K := by
        have hkD : K ≤ 2 ^ K := hK_le_D
        omega
      rw [pow_add]
      exact_mod_cast (by simpa [mul_comm] using hnat : 2 * (12 * K - 9) ≤ 2 ^ K * 2 ^ 6)
    calc 2 * (((12 * K - 9 : ℕ) : ℝ) * (2 : ℝ) ^ K)
        = (2 * ((12 * K - 9 : ℕ) : ℝ)) * (2 : ℝ) ^ K := by ring
      _ ≤ (2 : ℝ) ^ (K + 6) * (2 : ℝ) ^ K := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = (2 : ℝ) ^ (2 * K + 6) := by rw [← pow_add]; congr 1; omega
  -- 2. `extModeBound k ≤ 2 ^ (D ^ 2)`
  have hMode_le : (extModeBound k : ℝ) ≤ (2 : ℝ) ^ (D ^ 2) := by
    unfold extModeBound extFejerCutoff
    have hbase_le : 2 * (204800 * D) + 1 ≤ 2 ^ (K + 20) := by
      have : 409601 ≤ 2 ^ 20 := by decide
      have h1 : 409600 * D + 1 ≤ 409601 * D := by omega
      have h2 : 409601 * D ≤ 2 ^ 20 * 2 ^ K := Nat.mul_le_mul this (le_rfl)
      rw [pow_add, mul_comm (2 ^ K)]
      omega
    have hexp_le : (K + 20) * (D - 1) ≤ D ^ 2 := by
      have hKD : K + 20 ≤ D := by omega
      calc (K + 20) * (D - 1) ≤ D * D := Nat.mul_le_mul hKD (Nat.sub_le D 1)
        _ = D ^ 2 := (sq D).symm
    have hnat : (2 * (204800 * D) + 1) ^ (D - 1) ≤ 2 ^ (D ^ 2) := by
      calc (2 * (204800 * D) + 1) ^ (D - 1)
          ≤ (2 ^ (K + 20)) ^ (D - 1) := Nat.pow_le_pow_left hbase_le _
        _ = 2 ^ ((K + 20) * (D - 1)) := (pow_mul 2 (K + 20) (D - 1)).symm
        _ ≤ 2 ^ (D ^ 2) := Nat.pow_le_pow_right (by decide) hexp_le
    exact_mod_cast hnat
  -- 3. `1 / extMinGap k ≤ 2 ^ (D ^ 4)`
  have hGapInv_le : 1 / extMinGap k ≤ (2 : ℝ) ^ (D ^ 4) := by
    have hgap_deg_le : extGapDeg k ≤ D ^ 2 := by
      unfold extGapDeg
      calc D * (D - 1) ≤ D * D := Nat.mul_le_mul_left D (Nat.sub_le D 1)
        _ = D ^ 2 := (sq D).symm
    have h6deg : 6 * (extGapDeg k : ℝ) ≤ (2 : ℝ) ^ (3 * K) := by
      have h8 : 6 ≤ 2 ^ K := by omega
      have hnat : 6 * extGapDeg k ≤ 2 ^ K * (2 ^ K * 2 ^ K) :=
        Nat.mul_le_mul h8 (hgap_deg_le.trans_eq (sq (2 ^ K)))
      have hp : 2 ^ K * (2 ^ K * 2 ^ K) = 2 ^ (3 * K) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hp] at hnat
      exact_mod_cast hnat
    have hparam_inv : 1 / extGapParam k ≤ (2 : ℝ) ^ (2 * D) := by
      unfold extGapParam
      rw [one_div, inv_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
      have h3K_le_D : 3 * K ≤ D := by omega
      calc 6 * (extGapDeg k : ℝ) * (2 : ℝ) ^ D
          ≤ (2 : ℝ) ^ (3 * K) * (2 : ℝ) ^ D := mul_le_mul_of_nonneg_right h6deg (by positivity)
        _ ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ D :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h3K_le_D) (by positivity)
        _ = (2 : ℝ) ^ (2 * D) := by rw [← pow_add, two_mul]
    unfold extMinGap
    rw [one_div, inv_div]
    have hnum_le : 2 * (2 * extSpecCap k) ^ (D * D) ≤ (2 : ℝ) ^ ((2 * K + 6) * (D * D) + 1) := by
      calc 2 * (2 * extSpecCap k) ^ (D * D)
          ≤ 2 * ((2 : ℝ) ^ (2 * K + 6)) ^ (D * D) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith only [hRspec_ge1]) h2R_le _) two_pos.le
        _ = (2 : ℝ) ^ ((2 * K + 6) * (D * D) + 1) := by rw [← pow_mul, ← pow_succ']
    have hden_inv : (extGapParam k ^ (extGapDeg k / 2))⁻¹ ≤
        (2 : ℝ) ^ (2 * D * D ^ 2) := by
      rw [← inv_pow, ← one_div]
      calc (1 / extGapParam k) ^ (extGapDeg k / 2)
          ≤ ((2 : ℝ) ^ (2 * D)) ^ (extGapDeg k / 2) :=
            pow_le_pow_left₀ (by positivity) hparam_inv _
        _ ≤ ((2 : ℝ) ^ (2 * D)) ^ (D ^ 2) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
              ((Nat.div_le_self _ 2).trans hgap_deg_le)
        _ = (2 : ℝ) ^ (2 * D * D ^ 2) := (pow_mul 2 (2 * D) (D ^ 2)).symm
    rw [div_eq_mul_inv]
    calc 2 * (2 * extSpecCap k) ^ (D * D) * (extGapParam k ^ (extGapDeg k / 2))⁻¹
        ≤ (2 : ℝ) ^ ((2 * K + 6) * (D * D) + 1) * (2 : ℝ) ^ (2 * D * D ^ 2) :=
          mul_le_mul hnum_le hden_inv (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (((2 * K + 6) * (D * D) + 1) + 2 * D * D ^ 2) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (D ^ 4) := by
          apply pow_le_pow_right₀ (by norm_num)
          have h2K6 : 2 * K + 6 ≤ D := by omega
          have h1 : (2 * K + 6) * (D * D) ≤ D * (D * D) := Nat.mul_le_mul_right _ h2K6
          have h1_pos : 1 ≤ D * (D * D) := Nat.mul_pos hD_pos (Nat.mul_pos hD_pos hD_pos)
          have h2 : 2 * D * D ^ 2 = 2 * (D * (D * D)) := by ring
          have h4_sum : ((2 * K + 6) * (D * D) + 1) + 2 * D * D ^ 2 ≤ 4 * (D * (D * D)) := by
            omega
          have h4_mul : 4 * (D * (D * D)) ≤ D * (D * (D * D)) :=
            Nat.mul_le_mul_right _ (by omega : 4 ≤ D)
          have h4_pow : D * (D * (D * D)) = D ^ 4 := by ring
          exact h4_sum.trans (h4_mul.trans_eq h4_pow)
  -- 4. `tupleSlopeDeg k m ≤ D ^ (m + 2)` and `1 / tupleMinSlope k m ≤ 2 ^ (D ^ (m + 5))`
  have hm_le_D : m ≤ D := hmD
  have hdeg_le : tupleSlopeDeg k m ≤ D ^ (m + 2) := by
    unfold tupleSlopeDeg
    calc D.descFactorial m * (m * (D - 1))
        ≤ D ^ m * (D * D) :=
          Nat.mul_le_mul (descFactorial_le_pow D m) (Nat.mul_le_mul hm_le_D (Nat.sub_le D 1))
      _ = D ^ (m + 2) := by ring
  have hSlpParamInv : 1 / tupleSlopeParam k m ≤ (2 : ℝ) ^ (D ^ (m + 3)) := by
    unfold tupleSlopeParam
    rw [one_div, inv_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
    have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    have hdeg_pow2 : (tupleSlopeDeg k m : ℝ) ≤ (2 : ℝ) ^ (D ^ (m + 2)) := by
      have hnat : tupleSlopeDeg k m ≤ 2 ^ (D ^ (m + 2)) :=
        hdeg_le.trans (Nat.lt_two_pow_self (n := D ^ (m + 2))).le
      exact_mod_cast hnat
    calc 6 * (extModeBound k : ℝ) * (tupleSlopeDeg k m : ℝ) * (2 : ℝ) ^ D
        ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (D ^ 2) * (2 : ℝ) ^ (D ^ (m + 2)) * (2 : ℝ) ^ D := by
          have hm1_step := mul_le_mul h6 hMode_le (Nat.cast_nonneg _) (by positivity)
          have hm2_step := mul_le_mul hm1_step hdeg_pow2 (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hm2_step (by positivity)
      _ = (2 : ℝ) ^ (3 + D ^ 2 + D ^ (m + 2) + D) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (D ^ (m + 3)) := by
          apply pow_le_pow_right₀ (by norm_num)
          have hd2_le : D ^ 2 ≤ D ^ (m + 2) := Nat.pow_le_pow_right hD_pos (by omega)
          have hd1_le : D ≤ D ^ (m + 2) := by
            calc D = D ^ 1 := (pow_one D).symm
              _ ≤ D ^ (m + 2) := Nat.pow_le_pow_right hD_pos (by omega)
          have h3_le : 3 ≤ D ^ (m + 2) := (by omega : 3 ≤ D).trans hd1_le
          have hsum4 : 3 + D ^ 2 + D ^ (m + 2) + D ≤ 4 * D ^ (m + 2) := by omega
          have h4D : 4 * D ^ (m + 2) ≤ D * D ^ (m + 2) :=
            Nat.mul_le_mul_right _ (by omega : 4 ≤ D)
          exact hsum4.trans (h4D.trans_eq (pow_succ' D (m + 2)).symm)
  have hMinSlpInv : 1 / tupleMinSlope k m ≤ (2 : ℝ) ^ (2 * D ^ (2 * m + 5)) := by
    unfold tupleMinSlope
    rw [one_div, inv_div, div_eq_mul_inv]
    have h2R_pow : (2 * extSpecCap k) ^ tupleSlopeDeg k m ≤
        (2 : ℝ) ^ ((2 * K + 6) * D ^ (m + 2)) := by
      calc (2 * extSpecCap k) ^ tupleSlopeDeg k m
          ≤ ((2 : ℝ) ^ (2 * K + 6)) ^ tupleSlopeDeg k m :=
            pow_le_pow_left₀ (by linarith only [hRspec_ge1]) h2R_le _
        _ ≤ ((2 : ℝ) ^ (2 * K + 6)) ^ (D ^ (m + 2)) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hdeg_le
        _ = (2 : ℝ) ^ ((2 * K + 6) * D ^ (m + 2)) := (pow_mul _ _ _).symm
    have h2DM_pow : (2 * ((D : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.descFactorial m - 1) ≤
        (2 : ℝ) ^ ((2 * K + 20) * D ^ m) := by
      unfold extFejerCutoff
      have hbase_nat : 2 * D * (204800 * D) ≤ 2 ^ (2 * K + 20) := by
        have : 409600 ≤ 2 ^ 20 := by decide
        calc 2 * D * (204800 * D) = 409600 * (D * D) := by ring
          _ ≤ 2 ^ 20 * (2 ^ K * 2 ^ K) := Nat.mul_le_mul this (le_rfl)
          _ = 2 ^ (2 * K + 20) := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hbase_r : 2 * ((D : ℕ) : ℝ) * ((204800 * D : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * K + 20) := by
        exact_mod_cast hbase_nat
      have hexp_m : D.descFactorial m - 1 ≤ D ^ m :=
        (Nat.sub_le _ 1).trans (descFactorial_le_pow D m)
      calc (2 * ((D : ℕ) : ℝ) * ((204800 * D : ℕ) : ℝ)) ^ (D.descFactorial m - 1)
          ≤ ((2 : ℝ) ^ (2 * K + 20)) ^ (D.descFactorial m - 1) :=
            pow_le_pow_left₀ (by positivity) hbase_r _
        _ ≤ ((2 : ℝ) ^ (2 * K + 20)) ^ (D ^ m) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hexp_m
        _ = (2 : ℝ) ^ ((2 * K + 20) * D ^ m) := (pow_mul _ _ _).symm
    have hSlp_pow : (tupleSlopeParam k m ^ tupleSlopeDeg k m)⁻¹ ≤
        (2 : ℝ) ^ (D ^ (m + 3) * D ^ (m + 2)) := by
      rw [← inv_pow, ← one_div]
      calc (1 / tupleSlopeParam k m) ^ tupleSlopeDeg k m
          ≤ ((2 : ℝ) ^ (D ^ (m + 3))) ^ tupleSlopeDeg k m :=
            pow_le_pow_left₀ (by positivity) hSlpParamInv _
        _ ≤ ((2 : ℝ) ^ (D ^ (m + 3))) ^ (D ^ (m + 2)) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hdeg_le
        _ = (2 : ℝ) ^ (D ^ (m + 3) * D ^ (m + 2)) := (pow_mul _ _ _).symm
    calc 2 * (2 * extSpecCap k) ^ tupleSlopeDeg k m *
          (2 * ((D : ℕ) : ℝ) * (extFejerCutoff k : ℝ)) ^ (D.descFactorial m - 1) *
          (tupleSlopeParam k m ^ tupleSlopeDeg k m)⁻¹
        ≤ (2 : ℝ) ^ 1 * (2 : ℝ) ^ ((2 * K + 6) * D ^ (m + 2)) *
            (2 : ℝ) ^ ((2 * K + 20) * D ^ m) * (2 : ℝ) ^ (D ^ (m + 3) * D ^ (m + 2)) := by
          have ha := mul_le_mul (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) h2R_pow
            (by positivity) (by positivity)
          have hb := mul_le_mul ha h2DM_pow (by positivity) (by positivity)
          exact mul_le_mul hb hSlp_pow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (1 + (2 * K + 6) * D ^ (m + 2) + (2 * K + 20) * D ^ m +
            D ^ (2 * m + 5)) := by
          have hp_add : D ^ (m + 3) * D ^ (m + 2) = D ^ (2 * m + 5) := by
            rw [← pow_add]; congr 1; omega
          rw [hp_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (2 * D ^ (2 * m + 5)) := by
          apply pow_le_pow_right₀ (by norm_num)
          have h2K20 : 2 * K + 20 ≤ D := by omega
          have hm1_d : (2 * K + 6) * D ^ (m + 2) ≤ D * D ^ (m + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hm2_d : (2 * K + 20) * D ^ m ≤ D * D ^ m :=
            Nat.mul_le_mul_right _ h2K20
          have hd_m3 : D * D ^ (m + 2) = D ^ (m + 3) := (pow_succ' D (m + 2)).symm
          have hd_m1 : D * D ^ m = D ^ (m + 1) := (pow_succ' D m).symm
          have hle1 : D ^ (m + 3) ≤ D ^ (2 * m + 4) := Nat.pow_le_pow_right hD_pos (by omega)
          have hle2 : D ^ (m + 1) ≤ D ^ (2 * m + 4) := Nat.pow_le_pow_right hD_pos (by omega)
          have hle0 : 1 ≤ D ^ (2 * m + 4) := Nat.one_le_pow _ _ hD_pos
          have hsum3 : 1 + (2 * K + 6) * D ^ (m + 2) + (2 * K + 20) * D ^ m ≤
              3 * D ^ (2 * m + 4) := by omega
          have h3D : 3 * D ^ (2 * m + 4) ≤ D * D ^ (2 * m + 4) :=
            Nat.mul_le_mul_right _ (by omega : 3 ≤ D)
          have hd_2m5 : D * D ^ (2 * m + 4) = D ^ (2 * m + 5) := (pow_succ' D (2 * m + 4)).symm
          omega
  have hCurv_le : extCurvCap k ≤ (2 : ℝ) ^ (2 * D ^ 4) := by
    unfold extCurvCap extFejerCutoff
    rw [div_eq_mul_inv, ← one_div]
    have h4DM_nat : 4 * D * (204800 * D) ≤ 2 ^ (2 * K + 20) := by
      have : 819200 ≤ 2 ^ 20 := by decide
      calc 4 * D * (204800 * D) = 819200 * (D * D) := by ring
        _ ≤ 2 ^ 20 * (2 ^ K * 2 ^ K) := Nat.mul_le_mul this (le_rfl)
        _ = 2 ^ (2 * K + 20) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h4DM_r : 4 * ((D : ℕ) : ℝ) * ((204800 * D : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * K + 20) := by
      exact_mod_cast h4DM_nat
    calc 4 * ((D : ℕ) : ℝ) * ((204800 * D : ℕ) : ℝ) * (1 / extMinGap k)
        ≤ (2 : ℝ) ^ (2 * K + 20) * (2 : ℝ) ^ (D ^ 4) :=
          mul_le_mul h4DM_r hGapInv_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((2 * K + 20) + D ^ 4) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * D ^ 4) := by
          apply pow_le_pow_right₀ (by norm_num)
          have h1 : 2 * K + 20 ≤ D := by omega
          have h2 : D ≤ D ^ 4 := by
            calc D = D ^ 1 := (pow_one D).symm
              _ ≤ D ^ 4 := Nat.pow_le_pow_right hD_pos (by decide)
          omega
  have hd4_le_2m5 : D ^ 4 ≤ D ^ (2 * m + 5) := Nat.pow_le_pow_right hD_pos (by omega)
  have hCurvDivSlp_le : extCurvCap k / tupleMinSlope k m ≤ (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) := by
    rw [div_eq_mul_inv, ← one_div]
    calc extCurvCap k * (1 / tupleMinSlope k m)
        ≤ (2 : ℝ) ^ (2 * D ^ 4) * (2 : ℝ) ^ (2 * D ^ (2 * m + 5)) :=
          mul_le_mul hCurv_le hMinSlpInv (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * D ^ 4 + 2 * D ^ (2 * m + 5)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  have hMgrid_le : (tupleMicroGridCount k m : ℝ) ≤ (2 : ℝ) ^ (5 * D ^ (2 * m + 5)) := by
    unfold tupleMicroGridCount
    let X := extBoxRadius k * max (6 / extMinGap k) (2 * extCurvCap k / tupleMinSlope k m)
    have hmax_le : max (6 / extMinGap k) (2 * extCurvCap k / tupleMinSlope k m) ≤
        8 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) := by
      apply max_le
      · rw [div_eq_mul_inv, ← one_div]
        calc 6 * (1 / extMinGap k)
            ≤ 8 * (2 : ℝ) ^ (D ^ 4) :=
              mul_le_mul (by norm_num) hGapInv_le (by positivity) (by positivity)
          _ ≤ 8 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      · rw [mul_div_assoc]
        exact mul_le_mul (by norm_num) hCurvDivSlp_le (by positivity) (by positivity)
    have hX_nn : 0 ≤ X :=
      mul_nonneg (zero_le_one.trans hR0_ge1)
        (le_trans (div_nonneg (by norm_num) hγ_pos.le) (le_max_left _ _))
    have hceil_lt : (Nat.ceil X + 1 : ℝ) ≤ X + 2 := by
      have hc := Nat.ceil_lt_add_one hX_nn
      linarith
    have hX_le : X ≤ (2 : ℝ) ^ (K + 3 + 4 * D ^ (2 * m + 5)) := by
      dsimp only [X]
      unfold extBoxRadius
      calc (2 : ℝ) ^ K * max (6 / extMinGap k) (2 * extCurvCap k / tupleMinSlope k m)
          ≤ (2 : ℝ) ^ K * ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5))) :=
            mul_le_mul_of_nonneg_left (by simpa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] using hmax_le)
              (by positivity)
        _ = (2 : ℝ) ^ (K + 3 + 4 * D ^ (2 * m + 5)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (K + 3 + 4 * D ^ (2 * m + 5)) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (K + 3 + 4 * D ^ (2 * m + 5)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Nat.cast_add, Nat.cast_one]
    calc (Nat.ceil X : ℝ) + 1 ≤ X + 2 := hceil_lt
      _ ≤ 2 * (2 : ℝ) ^ (K + 3 + 4 * D ^ (2 * m + 5)) := by linarith only [hX_le, h2_le]
      _ = (2 : ℝ) ^ (K + 4 + 4 * D ^ (2 * m + 5)) := by rw [← pow_succ']; congr 1; omega
      _ ≤ (2 : ℝ) ^ (5 * D ^ (2 * m + 5)) := by
          apply pow_le_pow_right₀ (by norm_num)
          have h1 : K + 4 ≤ D := by omega
          have h2 : D ≤ D ^ (2 * m + 5) := by
            calc D = D ^ 1 := (pow_one D).symm
              _ ≤ D ^ (2 * m + 5) := Nat.pow_le_pow_right hD_pos (by omega)
          omega
  have hFactor_le : 2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m ≤
      (2 : ℝ) ^ (4 * D ^ (2 * m + 5) + 2) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    rw [mul_div_assoc]
    have h1 : Real.sqrt 2 * (extCurvCap k / tupleMinSlope k m) ≤
        2 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) :=
      mul_le_mul hsqrt2 hCurvDivSlp_le (div_nonneg hκ_nn hm_min_pos.le) two_pos.le
    have h2 : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) :=
      le_mul_of_one_le_right two_pos.le (one_le_pow₀ (by norm_num))
    calc 2 + Real.sqrt 2 * (extCurvCap k / tupleMinSlope k m)
        ≤ 4 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) := by linarith only [h1, h2]
      _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * D ^ (2 * m + 5)) := by norm_num
      _ = (2 : ℝ) ^ (4 * D ^ (2 * m + 5) + 2) := by rw [← pow_add, add_comm]
  unfold explicitTupleModeThreshold
  apply max_le (one_le_pow₀ (by norm_num))
  have hcancel_osc :
      ((tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
        (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m)) /
        (tupleMinSlope k m * extOscBudget k) =
      2 * (tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) *
        (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m) * (1 / tupleMinSlope k m) := by
    unfold extOscBudget
    have h4_ne : ((1 / 4 : ℝ) ^ D) ≠ 0 := pow_ne_zero D (by norm_num)
    have hm_ne : tupleMinSlope k m ≠ 0 := hm_min_pos.ne'
    dsimp only [D, K] at h4_ne ⊢
    field_simp [h4_ne, hm_ne]
  rw [hcancel_osc]
  calc 2 * (tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) *
        (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m) * (1 / tupleMinSlope k m)
      ≤ (2 : ℝ) ^ 1 * (2 : ℝ) ^ (5 * D ^ (2 * m + 5)) * (2 : ℝ) ^ (D ^ 2) *
          (2 : ℝ) ^ (4 * D ^ (2 * m + 5) + 2) * (2 : ℝ) ^ (2 * D ^ (2 * m + 5)) := by
        have ha := mul_le_mul (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) hMgrid_le
          (Nat.cast_nonneg _) (by positivity)
        have hb := mul_le_mul ha hMode_le (Nat.cast_nonneg _) (by positivity)
        have hc := mul_le_mul hb hFactor_le
          (add_nonneg two_pos.le (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hκ_nn) hm_min_pos.le))
          (by positivity)
        exact mul_le_mul hc hMinSlpInv (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (1 + 5 * D ^ (2 * m + 5) + D ^ 2 + (4 * D ^ (2 * m + 5) + 2) +
          2 * D ^ (2 * m + 5)) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ (2 : ℝ) ^ (D ^ (2 * m + 6)) := by
        apply pow_le_pow_right₀ (by norm_num)
        have hd2_le : D ^ 2 ≤ D ^ (2 * m + 5) := Nat.pow_le_pow_right hD_pos (by omega)
        have h1_le : 1 ≤ D ^ (2 * m + 5) := Nat.one_le_pow _ _ hD_pos
        have hsum14 : 1 + 5 * D ^ (2 * m + 5) + D ^ 2 + (4 * D ^ (2 * m + 5) + 2) +
            2 * D ^ (2 * m + 5) ≤ 15 * D ^ (2 * m + 5) := by omega
        have h15D : 15 * D ^ (2 * m + 5) ≤ D * D ^ (2 * m + 5) :=
          Nat.mul_le_mul_right _ (by omega : 15 ≤ D)
        exact hsum14.trans (h15D.trans_eq (pow_succ' D (2 * m + 5)).symm)


private theorem tupleMicroGrid_step_bounds {k m : ℕ} (hk10 : 10 ≤ k) (hm2 : 2 ≤ m)
    (hmD : m ≤ 2 ^ (k + 3)) :
    let τ := extBoxRadius k / (tupleMicroGridCount k m : ℝ)
    0 < τ ∧
    6 * τ ≤ extMinGap k ∧
    2 * extCurvCap k * τ ≤ tupleMinSlope k m := by
  intro τ
  obtain ⟨_, _, _, _, _, hR0_ge1, _, _, _, hγ_pos, _, _, _, _, _, _, _⟩ := extParams_basic hk10
  obtain ⟨_, _, _, hm_min_pos, hMgrid_pos, _⟩ := tupleParams_basic hk10 hm2 hmD
  have hτ_pos : 0 < τ := div_pos (zero_lt_one.trans_le hR0_ge1) (Nat.cast_pos.mpr hMgrid_pos)
  let B_max := max (6 / extMinGap k) (2 * extCurvCap k / tupleMinSlope k m)
  have hMgrid_gt : extBoxRadius k * B_max < (tupleMicroGridCount k m : ℝ) := by
    unfold tupleMicroGridCount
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
  have h2κτ : 2 * extCurvCap k * τ ≤ tupleMinSlope k m := by
    have h1 : τ * (2 * extCurvCap k / tupleMinSlope k m) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ_pos.le).trans hτ_lt_inv.le
    rw [← mul_div_assoc τ (2 * extCurvCap k) (tupleMinSlope k m), div_le_one hm_min_pos] at h1
    linarith only [h1]
  exact ⟨hτ_pos, h6τ, h2κτ⟩

/-- Sub-factorial (`2^{D^{O(m)}}`) `Nat.find`-free exterior threshold for `(m - 1)`-sparse torus modes:
1. For every fixed tuple order `m ≥ 2`, eventually in `k` (`D = 2 ^ (k + 3)`),
   `explicitTupleModeThreshold k m ≤ (2 : ℝ) ^ (D ^ (2 * m + 6))`.
2. Whenever `10 ≤ k`, `2 ≤ m`, and `m ≤ 2 ^ (k + 3)`:
   - the combined bad locus `tupleBadIdx k` has `pathPauliDisorderLaw` measure at most `(1 / 2) ^ D`;
   - on every micro-interval `[a, b]` of width `2 * (extBoxRadius k / tupleMicroGridCount k m)`
     containing a good point `cq` outside `tupleBadIdx k` and obeying `extSpecCap k`, every
     `(m - 1)`-sparse Fejér mode `ν ∈ sparseTorusModes k m` and every observation horizon
     `t_obs ≥ explicitTupleModeThreshold k m` satisfy the explicit Gaussian oscillatory integral
     bound whose aggregate over all `tupleMicroGridCount k m` cells and `extModeBound k` modes at
     amplitude `(1 / 4) ^ D` is at most `extOscBudget k = (1 / 2) * (1 / 4) ^ D`. -/
theorem subfactorial_natFindFree_sparse_torus_threshold :
    (∀ {m : ℕ}, 2 ≤ m → ∀ᶠ k : ℕ in atTop,
      explicitTupleModeThreshold k m ≤ (2 : ℝ) ^ ((2 ^ (k + 3)) ^ (2 * m + 6))) ∧
    (∀ {k m : ℕ} (_hk10 : 10 ≤ k) (hm1 : 1 ≤ m) (_hm2 : 2 ≤ m) (hmD : m ≤ 2 ^ (k + 3)),
      let D : ℕ := 2 ^ (k + 3)
      pathPauliDisorderLaw (extCoordMap k ⁻¹' tupleBadIdx k hm1 hmD) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ D) ∧
      ((tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
        ((2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m) /
          (explicitTupleModeThreshold k m * tupleMinSlope k m)) ≤ extOscBudget k) ∧
      ∀ {η : PathPauliDisorder}, η (terminalCoordinate k) = 0 →
        ∀ {t_obs a b cq : ℝ}, explicitTupleModeThreshold k m ≤ t_obs →
          a ≤ b → b - a = 2 * (extBoxRadius k / (tupleMicroGridCount k m : ℝ)) →
          cq ∈ Icc a b →
          extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉ tupleBadIdx k hm1 hmD →
          (∀ y ∈ Icc a b,
            ‖BoundaryField.boundaryHamiltonian η k y‖ ≤ extSpecCap k ∧
            ∀ b', |BoundaryField.orderedBoundaryEnergy η k y b'| ≤ extSpecCap k) →
          ∀ ν ∈ sparseTorusModes k m,
            ‖∫ y in a..b, (gaussianPDFReal 0 1 y : ℂ) *
              Complex.exp (((t_obs * extPhaseDetuning η k ν y : ℝ) : ℂ) * Complex.I)‖ ≤
              (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m) /
                (explicitTupleModeThreshold k m * tupleMinSlope k m)) := by
  refine ⟨fun hm2 => explicitTupleModeThreshold_doubly_exp_upper hm2, ?_⟩
  intro k m hk10 hm1 hm2 hmD D
  obtain ⟨_, _, _, _, _, _, hRspec_ge1, hr_gap_pos, _, hγ_pos, _, _, _, _, hκ_nn, hε_pos, _⟩ :=
    extParams_basic hk10
  obtain ⟨_, _, _, hm_min_pos, _, hT_one⟩ := tupleParams_basic hk10 hm2 hmD
  obtain ⟨_, h6τ_le, h2κτ_le⟩ := tupleMicroGrid_step_bounds hk10 hm2 hmD
  obtain ⟨_, _, _, hS_l1⟩ := extTorusModes_props k
  refine ⟨(tupleBadIdx_measure_le hk10 hm1 hm2 hmD).2, ?_, ?_⟩
  · have hT_ge : ((tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
        (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m)) /
        (tupleMinSlope k m * extOscBudget k) ≤ explicitTupleModeThreshold k m := le_max_right _ _
    have hrew : (tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
        ((2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m) /
          (explicitTupleModeThreshold k m * tupleMinSlope k m)) =
        ((tupleMicroGridCount k m : ℝ) * (extModeBound k : ℝ) * (1 / 4 : ℝ) ^ D *
          (2 + Real.sqrt 2 * extCurvCap k / tupleMinSlope k m)) /
          (explicitTupleModeThreshold k m * tupleMinSlope k m) := by ring
    rw [hrew, div_le_iff₀ (mul_pos (zero_lt_one.trans_le hT_one) hm_min_pos)]
    have hm_ineq := (div_le_iff₀ (mul_pos hm_min_pos hε_pos)).mp hT_ge
    linarith only [hm_ineq,
      show explicitTupleModeThreshold k m * (tupleMinSlope k m * extOscBudget k) =
        extOscBudget k * (explicitTupleModeThreshold k m * tupleMinSlope k m) by ring]
  · intro η hη_zero t_obs a b cq ht_obs_ge hab hba hc_in_I hc_not_Bad hH_norm ν hν
    let K := k + 3
    let r_anc := extAnchor K
    let τ_frz := extBoxRadius k / (tupleMicroGridCount k m : ℝ)
    let eqv_fin := Fintype.equivFin (Fin K → Bool)
    let H₀ : Reg K := pathHamiltonian (pathPauliDisorderShell η (k + 1))
    let Z_last : Reg K := SpinExtension.lastPauli (k + 2) 2
    have hH₀_herm : H₀.IsHermitian := (isSelfAdjoint_pathHamiltonian _).isHermitian
    have hZ_herm : Z_last.IsHermitian := by
      dsimp only [Z_last]; rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
    have hZ_sq : Z_last * Z_last = 1 := SpinExtension.lastPauli_square (k + 2) 2
    have hH_herm (y : ℝ) : (H₀ + (y : ℂ) • Z_last).IsHermitian :=
      BoundaryField.boundaryHermitian η k y
    have hx_not_Gap : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉ extBadGap k :=
      fun hg => hc_not_Bad (Or.inl (Or.inr hg))
    have hx_not_Slp : extCoordMap k (Function.update η (terminalCoordinate k) cq) ∉
        tupleBadSlp k hm1 hmD :=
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
      have hν_ext : ν ∈ extTorusModes k := (Finset.mem_filter.mp hν).1
      have hl1 : (∑ b' : Fin K → Bool, |(c_cfg b' : ℝ)|) ≤
          2 * (D : ℝ) * (extFejerCutoff k : ℝ) := by
        have h1 := hS_l1 ν hν_ext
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
    have hξ'_cq : 2 * tupleMinSlope k m ≤ |ξ' cq| :=
      tupleOrderedBasis_slope_lower hk10 hm1 hm2 hmD hη_zero hx_not_Slp (hH_norm cq hc_in_I).2
        (hboot cq hc_in_I).1 hν
    have hlo_all (y : ℝ) (hy : y ∈ Icc a b) : tupleMinSlope k m ≤ |ξ' y| := by
      have hmvt_ξ' : |ξ' y - ξ' cq| ≤ extCurvCap k * |y - cq| := by
        rcases le_total cq y with hcy | hyc
        · have hsub_I : Icc cq y ⊆ Icc a b :=
            fun z hz => ⟨hc_in_I.1.trans hz.1, hz.2.trans hy.2⟩
          have hm_c := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun z hz => (hd2 z (hsub_I hz)).hasDerivWithinAt)
            (fun z hz => by rw [Real.norm_eq_abs]; exact hcurv z (hsub_I hz))
            (convex_Icc cq y) (left_mem_Icc.mpr hcy) (right_mem_Icc.mpr hcy)
          simpa [Real.norm_eq_abs] using hm_c
        · have hsub_I : Icc y cq ⊆ Icc a b :=
            fun z hz => ⟨hy.1.trans hz.1, hz.2.trans hc_in_I.2⟩
          have hm_c := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun z hz => (hd2 z (hsub_I hz)).hasDerivWithinAt)
            (fun z hz => by rw [Real.norm_eq_abs]; exact hcurv z (hsub_I hz))
            (convex_Icc y cq) (right_mem_Icc.mpr hyc) (left_mem_Icc.mpr hyc)
          simpa [Real.norm_eq_abs] using hm_c
      have hyc_le : |y - cq| ≤ 2 * τ_frz := by
        rw [abs_le]
        exact ⟨by linarith only [hy.1, hc_in_I.2, hba], by linarith only [hy.2, hc_in_I.1, hba]⟩
      have hdiff_le : |ξ' y - ξ' cq| ≤ tupleMinSlope k m :=
        hmvt_ξ'.trans ((mul_le_mul_of_nonneg_left hyc_le hκ_nn).trans (by linarith only [h2κτ_le]))
      have htri := abs_sub_le (ξ' cq) (ξ' y) 0
      rw [sub_zero, sub_zero, abs_sub_comm (ξ' cq)] at htri
      linarith only [hξ'_cq, hdiff_le, htri]
    have ht_pos : 0 < t_obs := (zero_lt_one.trans_le hT_one).trans_le ht_obs_ge
    have hosc := norm_gaussianPDF_nonstationary_phase_le_aux (φ := 0) hab ht_pos hm_min_pos hκ_nn
      hd1 hc1 hd2 hc2 hlo_all hcurv
    simp only [add_zero] at hosc
    refine hosc.trans ?_
    exact div_le_div_of_nonneg_left
      (add_nonneg two_pos.le (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hκ_nn) hm_min_pos.le))
      (mul_pos (zero_lt_one.trans_le hT_one) hm_min_pos)
      (mul_le_mul_of_nonneg_right ht_obs_ge hm_min_pos.le)

/-! ## Section 4: Unconditional `resolvedContrast` Obstruction, `pairMass` Collapse, and Full-Budget Wait Law -/

/-- Contractive three-level diagonal reading `L` vanishing on `U_H(σ)` and placing equal-sign
weights `1 / 4` on `i₀, i₁` against `-1 / 2` on `i₂`. -/
private def threeLevelCrossingReading {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : selfAdjoint (Matrix I I ℂ)) (σ : ℝ) (i₀ i₁ i₂ : I) : Matrix I I ℂ →L[ℂ] ℂ :=
  let V := H.2.isHermitian.eigenvectorUnitary
  let E := H.2.isHermitian.eigenvalues
  LinearMap.mkContinuous
    { toFun := fun A =>
        (1 / 4 : ℂ) * wave (σ * E i₀) * (star V.val * A * V.val) i₀ i₀ +
        (1 / 4 : ℂ) * wave (σ * E i₁) * (star V.val * A * V.val) i₁ i₁ -
        (1 / 2 : ℂ) * wave (σ * E i₂) * (star V.val * A * V.val) i₂ i₂
      map_add' := fun A B => by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        ring
      map_smul' := fun c A => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
    1
    (fun A => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hconj_norm : ‖star V.val * A * V.val‖ = ‖A‖ := by
        have h := l2_opNorm_unitary_conj_eq (Unitary.star_mem V.2) A
        rwa [star_star] at h
      have hent (i : I) : ‖(star V.val * A * V.val) i i‖ ≤ ‖A‖ :=
        (norm_entry_le_l2_opNorm (star V.val * A * V.val) i i).trans_eq hconj_norm
      have hw (i : I) : ‖wave (σ * E i)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have h1 : ‖(1 / 4 : ℂ) * wave (σ * E i₀) * (star V.val * A * V.val) i₀ i₀‖ ≤
          (1 / 4 : ℝ) * ‖A‖ := by
        rw [norm_mul, norm_mul, hw, mul_one, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (hent i₀) (by norm_num)
      have h2 : ‖(1 / 4 : ℂ) * wave (σ * E i₁) * (star V.val * A * V.val) i₁ i₁‖ ≤
          (1 / 4 : ℝ) * ‖A‖ := by
        rw [norm_mul, norm_mul, hw, mul_one, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (hent i₁) (by norm_num)
      have h3 : ‖(1 / 2 : ℂ) * wave (σ * E i₂) * (star V.val * A * V.val) i₂ i₂‖ ≤
          (1 / 2 : ℝ) * ‖A‖ := by
        rw [norm_mul, norm_mul, hw, mul_one, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (hent i₂) (by norm_num)
      have htri1 := norm_sub_le
        ((1 / 4 : ℂ) * wave (σ * E i₀) * (star V.val * A * V.val) i₀ i₀ +
          (1 / 4 : ℂ) * wave (σ * E i₁) * (star V.val * A * V.val) i₁ i₁)
        ((1 / 2 : ℂ) * wave (σ * E i₂) * (star V.val * A * V.val) i₂ i₂)
      have htri2 := norm_add_le
        ((1 / 4 : ℂ) * wave (σ * E i₀) * (star V.val * A * V.val) i₀ i₀)
        ((1 / 4 : ℂ) * wave (σ * E i₁) * (star V.val * A * V.val) i₁ i₁)
      linarith only [htri1, htri2, h1, h2, h3])

private theorem threeLevelCrossingReading_spec {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : selfAdjoint (Matrix I I ℂ)) (W : unitary (Matrix I I ℂ)) (σ : ℝ)
    {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (q : ℕ) :
    let L := threeLevelCrossingReading H σ i₀ i₁ i₂
    let E := H.2.isHermitian.eigenvalues
    ‖L‖ ≤ 1 ∧
    L (unitaryEvolution H.val σ) = 0 ∧
    (∀ S : ↥((Finset.univ : Finset I).powersetCard q),
      coefficient H W L σ (S, i₀) =
        (1 / 4 : ℂ) * circuitMinor H W S.val * wave (-σ * ∑ k ∈ S.val, E k) ∧
      coefficient H W L σ (S, i₁) =
        (1 / 4 : ℂ) * circuitMinor H W S.val * wave (-σ * ∑ k ∈ S.val, E k)) := by
  intro L E
  let V := H.2.isHermitian.eigenvectorUnitary
  have hstarV_V : star V.val * V.val = 1 := (Unitary.mem_iff.mp V.2).1
  have hdiag_conj (d : I → ℂ) : star V.val * (V.val * Matrix.diagonal d * star V.val) * V.val =
      Matrix.diagonal d := by
    calc star V.val * (V.val * Matrix.diagonal d * star V.val) * V.val
        = (star V.val * V.val) * Matrix.diagonal d * (star V.val * V.val) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hstarV_V, one_mul, mul_one]
  have hwave_cancel (i : I) : wave (σ * E i) * wave (-σ * E i) = 1 := by
    rw [← wave_add, show σ * E i + -σ * E i = 0 by ring, wave, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  have hnorm_L : ‖L‖ ≤ 1 := by
    dsimp only [L, threeLevelCrossingReading]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hzero_L : L (unitaryEvolution H.val σ) = 0 := by
    rw [unitaryEvolution_spectral H.2.isHermitian σ]
    dsimp only [L, threeLevelCrossingReading, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, E, V]
    rw [hdiag_conj]
    simp only [Matrix.diagonal_apply_eq]
    have hexp (i : I) : wave (σ * H.2.isHermitian.eigenvalues i) *
        Complex.exp (-(Complex.I * ((σ : ℂ) * (H.2.isHermitian.eigenvalues i : ℂ)))) = 1 := by
      rw [wave, ← Complex.exp_add]
      have h0 : ((σ * H.2.isHermitian.eigenvalues i : ℝ) : ℂ) * Complex.I +
          -(Complex.I * ((σ : ℂ) * (H.2.isHermitian.eigenvalues i : ℂ))) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    simp only [mul_assoc, hexp, mul_one]
    ring
  have hwt0 : weights V L i₀ = (1 / 4 : ℂ) * wave (σ * E i₀) := by
    unfold weights
    dsimp only [L, threeLevelCrossingReading, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hdiag_conj]
    simp [Matrix.diagonal_apply_eq, Ne.symm h01, Ne.symm h02, E]
  have hwt1 : weights V L i₁ = (1 / 4 : ℂ) * wave (σ * E i₁) := by
    unfold weights
    dsimp only [L, threeLevelCrossingReading, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hdiag_conj]
    simp [Matrix.diagonal_apply_eq, h01, Ne.symm h12, E]
  refine ⟨hnorm_L, hzero_L, fun S => ⟨?_, ?_⟩⟩
  · unfold coefficient frequency
    rw [hwt0]
    have hsplit : wave (-σ * ((∑ i ∈ S.val, E i) + E i₀)) =
        wave (-σ * ∑ i ∈ S.val, E i) * wave (-σ * E i₀) := by
      rw [← wave_add]; congr 1; ring
    rw [hsplit]
    calc (circuitMinor H W S.val * ((1 / 4 : ℂ) * wave (σ * E i₀))) *
          (wave (-σ * ∑ i ∈ S.val, E i) * wave (-σ * E i₀))
        = (1 / 4 : ℂ) * circuitMinor H W S.val * wave (-σ * ∑ i ∈ S.val, E i) *
          (wave (σ * E i₀) * wave (-σ * E i₀)) := by ring
      _ = (1 / 4 : ℂ) * circuitMinor H W S.val * wave (-σ * ∑ i ∈ S.val, E i) := by
          rw [hwave_cancel, mul_one]
  · unfold coefficient frequency
    rw [hwt1]
    have hsplit : wave (-σ * ((∑ i ∈ S.val, E i) + E i₁)) =
        wave (-σ * ∑ i ∈ S.val, E i) * wave (-σ * E i₁) := by
      rw [← wave_add]; congr 1; ring
    rw [hsplit]
    calc (circuitMinor H W S.val * ((1 / 4 : ℂ) * wave (σ * E i₁))) *
          (wave (-σ * ∑ i ∈ S.val, E i) * wave (-σ * E i₁))
        = (1 / 4 : ℂ) * circuitMinor H W S.val * wave (-σ * ∑ i ∈ S.val, E i) *
          (wave (σ * E i₁) * wave (-σ * E i₁)) := by ring
      _ = (1 / 4 : ℂ) * circuitMinor H W S.val * wave (-σ * ∑ i ∈ S.val, E i) := by
          rw [hwave_cancel, mul_one]

private theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [h2] at h
    linarith only [h, hsc]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith only [hcos, hsq]

private theorem resolvedTerm_sub_adjusted_forwardTerm_ge {η : ℝ} (hη0 : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    (z : ℂ) (x : ℝ) :
    0 ≤ resolvedTerm η z x - (forwardTerm z x - η * ‖z‖) ∧
    (‖z‖ - z.re ≤ η * ‖z‖ → 8 ≤ |x| →
      (1 / 2 : ℝ) * ‖z‖ ≤ resolvedTerm η z x - (forwardTerm z x - η * ‖z‖)) := by
  have hη1 : η ≤ 1 := hη8.trans (by norm_num)
  refine ⟨?_, fun halign hx8 => ?_⟩
  · have h := term_le_resolved z x hη0 hη1
    linarith only [h]
  · have hres0 : resolvedTerm η z x = 0 := by
      unfold resolvedTerm
      exact if_neg fun h => h.2.not_ge halign
    rw [hres0, zero_sub]
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hx8; norm_num at hx8
    have hsinc : |Real.sinc x| ≤ 1 / 8 := by
      calc |Real.sinc x| ≤ 1 / |x| := by
            simpa only [one_div] using abs_real_sinc_le_inv_abs hx_ne
        _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx8
    have hodd : |oddWeight x| ≤ 1 / 4 := by
      calc |oddWeight x| ≤ 2 / |x| := (le_min_iff.mp (odd_weight_bounds hx_ne)).2
        _ ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx8
        _ = 1 / 4 := by norm_num
    have hre_ge : (7 / 8 : ℝ) * ‖z‖ ≤ z.re := by nlinarith only [halign, hη8, norm_nonneg z]
    have h1_sinc : 7 / 8 ≤ 1 - Real.sinc x := by linarith only [(abs_le.mp hsinc).2]
    have hre_prod : (7 / 8 : ℝ) * ‖z‖ * (7 / 8) ≤ z.re * (1 - Real.sinc x) :=
      mul_le_mul hre_ge h1_sinc (by norm_num) (by linarith only [hre_ge, norm_nonneg z])
    have him_abs : |z.im * oddWeight x| ≤ (1 / 4 : ℝ) * ‖z‖ := by
      rw [abs_mul]
      calc |z.im| * |oddWeight x| ≤ ‖z‖ * (1 / 4) :=
            mul_le_mul (Complex.abs_im_le_norm z) hodd (abs_nonneg _) (norm_nonneg _)
        _ = (1 / 4 : ℝ) * ‖z‖ := by ring
    have him_ge : -(1 / 4 : ℝ) * ‖z‖ ≤ z.im * oddWeight x := by
      linarith only [(abs_le.mp him_abs).1]
    unfold forwardTerm
    nlinarith only [hre_prod, him_ge, hη0, norm_nonneg z]

private theorem resolvedContrast_threeLevel_deterministic_floor {K : ℕ} (hK4 : 4 ≤ K)
    (H : selfAdjoint (Reg K)) (W : unitary (Reg K)) (σ v w A : ℝ)
    (hfit : v ∈ laboratoryDates H W (1 / 10))
    (hH_le : ‖H.val‖ ≤ A)
    {i₀ i₁ i₂ : Fin K → Bool} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hg_pos : 0 < H.2.isHermitian.eigenvalues i₁ - H.2.isHermitian.eigenvalues i₀)
    (hw_ge : 16 / (H.2.isHermitian.eigenvalues i₁ - H.2.isHermitian.eigenvalues i₀) ≤ w)
    (hη8 : (9 / 10 : ℝ) ^ (2 ^ K : ℕ) ≤ 1 / 8) :
    let D : ℕ := 2 ^ K
    let B : ℝ := (D.choose (D / 2) : ℕ)
    let E := H.2.isHermitian.eigenvalues
    let g := E i₁ - E i₀
    let η := (9 / 10 : ℝ) ^ D
    let N_ang : ℕ := ⌊(10 / 9 : ℝ) ^ (D / 2) * (2 * Real.pi)⌋₊ + 1
    let N_E : ℕ := ⌊(2 / g) * (2 * ((D / 2 : ℕ) : ℝ) * A)⌋₊ + 1
    ∃ L : Reg K →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ L (unitaryEvolution H.val σ) = 0 ∧
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
          (B ^ 2 / ((N_ang : ℝ) * (N_E : ℝ)) - B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D)) -
        2 * B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) - B ^ 2 * η ≤
      resolvedContrast (Finset.univ.powersetCard (D / 2))
        (coefficient H W L σ) (frequency E) w η (D / 4) := by
  classical
  intro D B E g η N_ang N_E
  have hA_nn : 0 ≤ A := (norm_nonneg H.val).trans hH_le
  have hE_abs (i : Fin K → Bool) : |E i| ≤ A :=
    (abs_eigenvalue_le_l2_opNorm H.2.isHermitian i).trans hH_le
  have hD_even : 2 * (D / 2) = D :=
    Nat.mul_div_cancel' ⟨2 ^ (K - 1), by dsimp only [D]; rw [← pow_succ']; congr 1; omega⟩
  have hη0 : 0 ≤ η := by dsimp only [η]; positivity
  let F := (Finset.univ : Finset (Fin K → Bool)).powersetCard (D / 2)
  have hF_card : (F.card : ℝ) = B := by
    simp [F, B, D]
  let L := threeLevelCrossingReading H σ i₀ i₁ i₂
  obtain ⟨hL_norm, hL_zero, hL_coeff⟩ :=
    threeLevelCrossingReading_spec H W σ h01 h02 h12 (D / 2)
  refine ⟨L, hL_norm, hL_zero, ?_⟩
  let u_amp (S : Finset (Fin K → Bool)) : ℂ :=
    circuitMinor H W S * wave (-σ * ∑ k ∈ S, E k)
  have hu_norm_lo (S : Finset (Fin K → Bool)) (hS : S ∈ F) :
      (199 / 200 : ℝ) ^ (D / 2) ≤ ‖u_amp S‖ := by
    dsimp only [u_amp]
    rw [norm_mul, wave, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcard : S.card = D / 2 := (Finset.mem_powersetCard.mp hS).2
    have hp := laboratory_principal_weight H W hfit (by norm_num) S
    simpa only [show (1 : ℝ) - (1 / 10) ^ 2 / 2 = 199 / 200 by norm_num, hcard] using hp
  let θ_ang (S : Finset (Fin K → Bool)) : ℝ := (u_amp S).arg
  have hθ_band (S : Finset (Fin K → Bool)) (_hS : S ∈ F) :
      θ_ang S ∈ Icc (-Real.pi) Real.pi :=
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  let x_E (S : Finset (Fin K → Bool)) : ℝ := ∑ k ∈ S, E k
  have hxE_band (S : Finset (Fin K → Bool)) (hS : S ∈ F) :
      x_E S ∈ Icc (-(((D / 2 : ℕ) : ℝ) * A)) (((D / 2 : ℕ) : ℝ) * A) :=
    subset_mem_band E hE_abs hS
  obtain ⟨j_ang, hj_ang⟩ := frequency_bins F θ_ang (-Real.pi) Real.pi ((10 / 9 : ℝ) ^ (D / 2))
    (by positivity) hθ_band
  obtain ⟨j_E, hj_E⟩ := frequency_bins F x_E (-(((D / 2 : ℕ) : ℝ) * A))
    (((D / 2 : ℕ) : ℝ) * A) (2 / g) (div_nonneg two_pos.le hg_pos.le) hxE_band
  have hN_ang_eq : ⌊(10 / 9 : ℝ) ^ (D / 2) * (Real.pi - -Real.pi)⌋₊ + 1 = N_ang := by
    dsimp only [N_ang]; rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hN_E_eq : ⌊(2 / g) * ((((D / 2 : ℕ) : ℝ) * A) - -(((D / 2 : ℕ) : ℝ) * A))⌋₊ + 1 = N_E := by
    dsimp only [N_E]; rw [show (((D / 2 : ℕ) : ℝ) * A) - -(((D / 2 : ℕ) : ℝ) * A) =
      2 * ((D / 2 : ℕ) : ℝ) * A by ring]
  let p_good (S T : Finset (Fin K → Bool)) : Prop :=
    |(10 / 9 : ℝ) ^ (D / 2) * (θ_ang S - θ_ang T)| ≤ 1 ∧ |(2 / g) * (x_E S - x_E T)| ≤ 1
  let b_joint (S : Finset (Fin K → Bool)) := (j_ang S, j_E S)
  have hpart := partition_floor F (D / 4) b_joint p_good (fun S hS T hT hEq =>
    ⟨hj_ang S hS T hT (Prod.mk.inj hEq).1, hj_E S hS T hT (Prod.mk.inj hEq).2⟩)
  have hcard_joint : (Fintype.card (Fin (⌊(10 / 9 : ℝ) ^ (D / 2) * (Real.pi - -Real.pi)⌋₊ + 1) ×
      Fin (⌊(2 / g) * ((((D / 2 : ℕ) : ℝ) * A) - -(((D / 2 : ℕ) : ℝ) * A))⌋₊ + 1)) : ℝ) =
      (N_ang : ℝ) * (N_E : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hN_ang_eq, hN_E_eq, Nat.cast_mul]
  have hdim_I : Fintype.card (Fin K → Bool) = D := by simp [D]
  rw [hF_card, hcard_joint, hdim_I] at hpart
  have hN_prod_pos : 0 < (N_ang : ℝ) * (N_E : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hcount_ge : B ^ 2 / ((N_ang : ℝ) * (N_E : ℝ)) - B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) ≤
      (pairCount F (D / 4) p_good : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hN_prod_pos, mul_comm _ ((N_ang : ℝ) * (N_E : ℝ))]
    exact hpart
  -- Relate `resolvedContrast` to `forwardContrast` and `pairCount F (D / 4) p_good`.
  let c := coefficient H W L σ (q := D / 2)
  have hc_sum_le (S : ↥F) : (∑ i : Fin K → Bool, ‖c (S, i)‖) ≤ 1 := by
    have hmS : ‖circuitMinor H W S.val‖ ≤ 1 :=
      principal_weight_le (H.2.isHermitian.eigenvectorUnitary⁻¹ * W *
        H.2.isHermitian.eigenvectorUnitary)⁻¹ S.val
    have hwL : (∑ i : Fin K → Bool, ‖weights H.2.isHermitian.eigenvectorUnitary L i‖) ≤ 1 :=
      weights_norm _ L hL_norm
    have hterm (i : Fin K → Bool) :
        ‖c (S, i)‖ ≤ ‖weights H.2.isHermitian.eigenvectorUnitary L i‖ := by
      dsimp only [c, coefficient]
      rw [norm_mul, norm_mul, wave, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) hmS
    exact (Finset.sum_le_sum fun i _ => hterm i).trans hwL
  have hfc_nonneg : 0 ≤ forwardContrast c (frequency E) w := by
    have hp0 := packet_at H W L (D / 2) σ 0
    dsimp only at hp0
    have hsum0 : (∑ u : ↥F × (Fin K → Bool), c u) = 0 := by
      have hp_zero : packet c (frequency E) 0 = ∑ u, c u := by
        simp [packet, wave]
      rw [← hp_zero, hp0, add_zero, hL_zero, mul_zero]
    have hmean := forward_mean c (frequency E) w
    rw [hsum0, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hmean
    rw [← hmean]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  let z_pair (S T : ↥F) (i j : Fin K → Bool) := c (S, i) * conj (c (T, j))
  let x_pair (S T : ↥F) (i j : Fin K → Bool) := w * (frequency E (T, j) - frequency E (S, i))
  have hgood_gain (S T : ↥F) (hp : p_good S.val T.val) :
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D ≤
        ∑ i : Fin K → Bool, ∑ j : Fin K → Bool,
          (resolvedTerm η (z_pair S T i j) (x_pair S T i j) -
            (forwardTerm (z_pair S T i j) (x_pair S T i j) - η * ‖z_pair S T i j‖)) := by
    have hnonneg_all (i j : Fin K → Bool) :
        0 ≤ resolvedTerm η (z_pair S T i j) (x_pair S T i j) -
          (forwardTerm (z_pair S T i j) (x_pair S T i j) - η * ‖z_pair S T i j‖) :=
      (resolvedTerm_sub_adjusted_forwardTerm_ge hη0 hη8 _ _).1
    have hsingle : resolvedTerm η (z_pair S T i₀ i₁) (x_pair S T i₀ i₁) -
          (forwardTerm (z_pair S T i₀ i₁) (x_pair S T i₀ i₁) - η * ‖z_pair S T i₀ i₁‖) ≤
        ∑ i : Fin K → Bool, ∑ j : Fin K → Bool,
          (resolvedTerm η (z_pair S T i j) (x_pair S T i j) -
            (forwardTerm (z_pair S T i j) (x_pair S T i j) - η * ‖z_pair S T i j‖)) := by
      have h1 : resolvedTerm η (z_pair S T i₀ i₁) (x_pair S T i₀ i₁) -
            (forwardTerm (z_pair S T i₀ i₁) (x_pair S T i₀ i₁) - η * ‖z_pair S T i₀ i₁‖) ≤
          ∑ j : Fin K → Bool,
            (resolvedTerm η (z_pair S T i₀ j) (x_pair S T i₀ j) -
              (forwardTerm (z_pair S T i₀ j) (x_pair S T i₀ j) - η * ‖z_pair S T i₀ j‖)) :=
        Finset.single_le_sum (fun j _ => hnonneg_all i₀ j) (Finset.mem_univ i₁)
      exact h1.trans (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => hnonneg_all i j) (Finset.mem_univ i₀))
    refine le_trans ?_ hsingle
    -- Check alignment and detuning of `(S, i₀)` vs `(T, i₁)`:
    have hcS0 := (hL_coeff S).1
    have hcT1 := (hL_coeff T).2
    have hz_eq : z_pair S T i₀ i₁ =
        ((1 / 16 : ℝ) : ℂ) * (u_amp S.val * conj (u_amp T.val)) := by
      dsimp only [z_pair, c, u_amp, E]
      rw [hcS0, hcT1]
      simp only [map_mul, map_div₀, map_one, map_ofNat]
      push_cast
      ring
    have huS_polar : u_amp S.val = (‖u_amp S.val‖ : ℂ) * Complex.exp ((θ_ang S.val : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (u_amp S.val)).symm
    have huT_polar : u_amp T.val = (‖u_amp T.val‖ : ℂ) * Complex.exp ((θ_ang T.val : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (u_amp T.val)).symm
    have hz_polar : z_pair S T i₀ i₁ =
        ((‖z_pair S T i₀ i₁‖ : ℝ) : ℂ) *
          Complex.exp (((θ_ang S.val - θ_ang T.val : ℝ) : ℂ) * Complex.I) := by
      have hnorm_z : ‖z_pair S T i₀ i₁‖ = (1 / 16 : ℝ) * ‖u_amp S.val‖ * ‖u_amp T.val‖ := by
        rw [hz_eq, norm_mul, norm_mul, Complex.norm_conj,
          show ‖((1 / 16 : ℝ) : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
        ring
      rw [hnorm_z, hz_eq]
      conv_lhs => rw [huS_polar, huT_polar]
      have hconj_exp : conj (Complex.exp ((θ_ang T.val : ℂ) * Complex.I)) =
          Complex.exp (((-θ_ang T.val : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [map_mul, Complex.conj_ofReal, hconj_exp]
      have hexp_sub : Complex.exp ((θ_ang S.val : ℂ) * Complex.I) *
          Complex.exp (((-θ_ang T.val : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((θ_ang S.val - θ_ang T.val : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have h16_cast : (((1 / 16 : ℝ) * ‖u_amp S.val‖ * ‖u_amp T.val‖ : ℝ) : ℂ) =
          ((1 / 16 : ℝ) : ℂ) * (‖u_amp S.val‖ : ℂ) * (‖u_amp T.val‖ : ℂ) := by
        push_cast; ring
      rw [h16_cast]
      calc ((1 / 16 : ℝ) : ℂ) * ((‖u_amp S.val‖ : ℂ) * Complex.exp ((θ_ang S.val : ℂ) * Complex.I) *
            ((‖u_amp T.val‖ : ℂ) * Complex.exp (((-θ_ang T.val : ℝ) : ℂ) * Complex.I)))
          = ((1 / 16 : ℝ) : ℂ) * (‖u_amp S.val‖ : ℂ) * (‖u_amp T.val‖ : ℂ) *
            (Complex.exp ((θ_ang S.val : ℂ) * Complex.I) *
              Complex.exp (((-θ_ang T.val : ℝ) : ℂ) * Complex.I)) := by ring
        _ = ((1 / 16 : ℝ) : ℂ) * (‖u_amp S.val‖ : ℂ) * (‖u_amp T.val‖ : ℂ) *
            Complex.exp (((θ_ang S.val - θ_ang T.val : ℝ) : ℂ) * Complex.I) := by rw [hexp_sub]
    have hnorm_z_ge : (1 / 16 : ℝ) * (199 / 200 : ℝ) ^ D ≤ ‖z_pair S T i₀ i₁‖ := by
      rw [hz_eq, norm_mul, norm_mul, Complex.norm_conj,
        show ‖((1 / 16 : ℝ) : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
      have hp_prod : (199 / 200 : ℝ) ^ D ≤ ‖u_amp S.val‖ * ‖u_amp T.val‖ := by
        calc (199 / 200 : ℝ) ^ D
            = (199 / 200 : ℝ) ^ (D / 2) * (199 / 200 : ℝ) ^ (D / 2) := by
              rw [← pow_add, show D / 2 + D / 2 = 2 * (D / 2) by ring, hD_even]
          _ ≤ ‖u_amp S.val‖ * ‖u_amp T.val‖ :=
              mul_le_mul (hu_norm_lo S.val S.2) (hu_norm_lo T.val T.2)
                (by positivity) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hp_prod (by norm_num)
    have halign : ‖z_pair S T i₀ i₁‖ - (z_pair S T i₀ i₁).re ≤ η * ‖z_pair S T i₀ i₁‖ := by
      have hre_z : (z_pair S T i₀ i₁).re =
          ‖z_pair S T i₀ i₁‖ * Real.cos (θ_ang S.val - θ_ang T.val) := by
        conv_lhs => rw [hz_polar]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
      rw [hre_z]
      have hang_le : |θ_ang S.val - θ_ang T.val| ≤ (9 / 10 : ℝ) ^ (D / 2) := by
        have h1 := hp.1
        rw [abs_mul, abs_of_pos (by positivity : 0 < (10 / 9 : ℝ) ^ (D / 2))] at h1
        have hinv : ((10 / 9 : ℝ) ^ (D / 2))⁻¹ = (9 / 10 : ℝ) ^ (D / 2) := by
          rw [← inv_pow]; norm_num
        have h2 := (le_inv_mul_iff₀ (by positivity : 0 < (10 / 9 : ℝ) ^ (D / 2))).mpr
          (by simpa [mul_one] using h1)
        simpa [hinv] using h2
      have hsq_ang : (θ_ang S.val - θ_ang T.val) ^ 2 ≤ η := by
        rw [← sq_abs]
        calc |θ_ang S.val - θ_ang T.val| ^ 2
            ≤ ((9 / 10 : ℝ) ^ (D / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hang_le 2
          _ = η := by rw [← pow_mul, mul_comm _ 2, hD_even]
      have hcos_le : 1 - Real.cos (θ_ang S.val - θ_ang T.val) ≤ η :=
        (one_sub_cos_le_sq_div_two _).trans (by linarith only [hsq_ang, hη0])
      calc ‖z_pair S T i₀ i₁‖ - ‖z_pair S T i₀ i₁‖ * Real.cos (θ_ang S.val - θ_ang T.val)
          = ‖z_pair S T i₀ i₁‖ * (1 - Real.cos (θ_ang S.val - θ_ang T.val)) := by ring
        _ ≤ ‖z_pair S T i₀ i₁‖ * η := mul_le_mul_of_nonneg_left hcos_le (norm_nonneg _)
        _ = η * ‖z_pair S T i₀ i₁‖ := mul_comm _ _
    have hx_ge8 : 8 ≤ |x_pair S T i₀ i₁| := by
      have hdE_le : |x_E S.val - x_E T.val| ≤ g / 2 := by
        have h1 := hp.2
        rw [abs_mul, abs_of_pos (div_pos two_pos hg_pos)] at h1
        have h2 := (div_le_iff₀ hg_pos).mp (by
          simpa [div_mul_eq_mul_div] using h1 : 2 * |x_E S.val - x_E T.val| / g ≤ 1)
        linarith only [h2]
      have hfreq_diff : frequency E (T, i₁) - frequency E (S, i₀) =
          (x_E T.val - x_E S.val) + g := by
        dsimp only [frequency, x_E, g]; ring
      have hfg_ge : g / 2 ≤ frequency E (T, i₁) - frequency E (S, i₀) := by
        rw [hfreq_diff]
        have hlo := (abs_le.mp (abs_sub_comm (x_E S.val) (x_E T.val) ▸ hdE_le)).1
        linarith only [hlo]
      have hw_pos : 0 ≤ w := (div_pos (by norm_num) hg_pos).le.trans hw_ge
      have hwx_ge : 8 ≤ w * (frequency E (T, i₁) - frequency E (S, i₀)) := by
        have hg_ne : g ≠ 0 := hg_pos.ne'
        calc (8 : ℝ) = (16 / g) * (g / 2) := by field_simp [hg_ne]; norm_num
          _ ≤ w * (frequency E (T, i₁) - frequency E (S, i₀)) :=
              mul_le_mul hw_ge hfg_ge (half_pos hg_pos).le hw_pos
      dsimp only [x_pair]
      exact hwx_ge.trans (le_abs_self _)
    have hgain := (resolvedTerm_sub_adjusted_forwardTerm_ge hη0 hη8 _ _).2 halign hx_ge8
    calc (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D
        = (1 / 2 : ℝ) * ((1 / 16 : ℝ) * (199 / 200 : ℝ) ^ D) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖z_pair S T i₀ i₁‖ := mul_le_mul_of_nonneg_left hnorm_z_ge (by norm_num)
      _ ≤ _ := hgain
  -- Sum over all pairs `(S, T) : ↥F × ↥F`.
  let A_ft (S T : ↥F) := ∑ i, ∑ j, forwardTerm (z_pair S T i j) (x_pair S T i j)
  let R_rt (S T : ↥F) := if D / 4 < (S.val ∆ T.val).card then
      ∑ i, ∑ j, resolvedTerm η (z_pair S T i j) (x_pair S T i j) else 0
  let G_ind (S T : ↥F) : ℝ :=
    if D / 4 < (S.val ∆ T.val).card ∧ p_good S.val T.val then
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D else 0
  have hm_pair (S T : ↥F) : (∑ i, ∑ j, ‖z_pair S T i j‖) ≤ 1 := by
    simp only [z_pair, norm_mul, Complex.norm_conj, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_one₀ (hc_sum_le S) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hc_sum_le T)
  have hpair_ineq (S T : ↥F) :
      A_ft S T - η - (if (S.val ∆ T.val).card ≤ D / 4 then (2 : ℝ) else 0) + G_ind S T ≤
        R_rt S T := by
    by_cases hnear : (S.val ∆ T.val).card ≤ D / 4
    · have hnot_lt : ¬ D / 4 < (S.val ∆ T.val).card := not_lt.mpr hnear
      simp only [R_rt, G_ind, hnot_lt, false_and, if_false, hnear, if_true, add_zero]
      have hA_le2 : A_ft S T ≤ 2 := by
        calc A_ft S T ≤ ∑ i, ∑ j, 2 * ‖z_pair S T i j‖ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term_le_diameter _ _
          _ ≤ 2 := by
              simp_rw [← Finset.mul_sum]
              simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm_pair S T) (by norm_num)
      linarith only [hA_le2, hη0]
    · have hlt_far : D / 4 < (S.val ∆ T.val).card := lt_of_not_ge hnear
      simp only [R_rt, hlt_far, if_true, hnear, if_false, sub_zero]
      have hdiff_sum :
          (∑ i, ∑ j, (resolvedTerm η (z_pair S T i j) (x_pair S T i j) -
            (forwardTerm (z_pair S T i j) (x_pair S T i j) - η * ‖z_pair S T i j‖))) =
          (∑ i, ∑ j, resolvedTerm η (z_pair S T i j) (x_pair S T i j)) - A_ft S T +
            η * ∑ i, ∑ j, ‖z_pair S T i j‖ := by
        simp only [Finset.sum_sub_distrib, sub_sub_eq_add_sub, Finset.sum_add_distrib,
          ← Finset.mul_sum, A_ft]
        ring
      have hη_le : η * (∑ i, ∑ j, ‖z_pair S T i j‖) ≤ η :=
        (mul_le_mul_of_nonneg_left (hm_pair S T) hη0).trans_eq (mul_one η)
      by_cases hp : p_good S.val T.val
      · simp only [G_ind, hlt_far, hp, and_self, if_true]
        have hg := hgood_gain S T hp
        rw [hdiff_sum] at hg
        linarith only [hg, hη_le]
      · simp only [G_ind, hlt_far, hp, and_false, if_false, add_zero]
        have hg0 : 0 ≤ ∑ i, ∑ j, (resolvedTerm η (z_pair S T i j) (x_pair S T i j) -
            (forwardTerm (z_pair S T i j) (x_pair S T i j) - η * ‖z_pair S T i j‖)) :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            (resolvedTerm_sub_adjusted_forwardTerm_ge hη0 hη8 _ _).1
        rw [hdiff_sum] at hg0
        linarith only [hg0, hη_le]
  have hsum_A : (∑ S : ↥F, ∑ T : ↥F, A_ft S T) = forwardContrast c (frequency E) w := by
    simp only [forwardContrast, Fintype.sum_prod_type, A_ft, z_pair, x_pair]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).symm
  have hsum_near : (∑ S : ↥F, ∑ T : ↥F,
      if (S.val ∆ T.val).card ≤ D / 4 then (2 : ℝ) else 0) ≤
      2 * B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) := by
    have hrow (S : ↥F) : (∑ T : ↥F, if (S.val ∆ T.val).card ≤ D / 4 then (2 : ℝ) else 0) ≤
        2 * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) := by
      calc (∑ T : ↥F, if (S.val ∆ T.val).card ≤ D / 4 then (2 : ℝ) else 0)
          = ∑ T ∈ F, if (S.val ∆ T).card ≤ D / 4 then (2 : ℝ) else 0 :=
            Finset.sum_coe_sort F (fun T => if (S.val ∆ T).card ≤ D / 4 then (2 : ℝ) else 0)
        _ = 2 * ((F.filter fun T => (S.val ∆ T).card ≤ D / 4).card : ℝ) := by
            rw [← Finset.sum_filter]; simp [mul_comm]
        _ ≤ 2 * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) := by
            have hs := small_support_count F S.val (D / 4)
            rw [hdim_I] at hs
            exact mul_le_mul_of_nonneg_left hs (by norm_num)
    calc (∑ S : ↥F, ∑ T : ↥F, if (S.val ∆ T.val).card ≤ D / 4 then (2 : ℝ) else 0)
        ≤ ∑ _S : ↥F, (2 * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D)) :=
          Finset.sum_le_sum fun S _ => hrow S
      _ = 2 * B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hF_card]
          ring
  have hsum_G : (∑ S : ↥F, ∑ T : ↥F, G_ind S T) =
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * (pairCount F (D / 4) p_good : ℝ) := by
    have hrow (S : ↥F) : (∑ T : ↥F, G_ind S T) =
        (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
          ((F.filter fun T => D / 4 < (S.val ∆ T).card ∧ p_good S.val T).card : ℝ) := by
      calc (∑ T : ↥F, G_ind S T)
          = ∑ T ∈ F, if D / 4 < (S.val ∆ T).card ∧ p_good S.val T then
              (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D else 0 :=
            Finset.sum_coe_sort F (fun T =>
              if D / 4 < (S.val ∆ T).card ∧ p_good S.val T then
                (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D else 0)
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hrow]
    calc (∑ S : ↥F, (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
          ((F.filter fun T => D / 4 < (S.val ∆ T).card ∧ p_good S.val T).card : ℝ))
        = ∑ S ∈ F, (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
            ((F.filter fun T => D / 4 < (S ∆ T).card ∧ p_good S T).card : ℝ) :=
          Finset.sum_coe_sort F (fun S =>
            (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
              ((F.filter fun T => D / 4 < (S ∆ T).card ∧ p_good S T).card : ℝ))
      _ = (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * (pairCount F (D / 4) p_good : ℝ) := by
          rw [← Finset.mul_sum, pairCount, Nat.cast_sum]
  have hsum_η : (∑ _S : ↥F, ∑ _T : ↥F, η) = B ^ 2 * η := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hF_card]
    ring
  have hsum_R : (∑ S : ↥F, ∑ T : ↥F, R_rt S T) =
      resolvedContrast F c (frequency E) w η (D / 4) := rfl
  have htot := Finset.sum_le_sum (s := Finset.univ) fun S _ =>
    Finset.sum_le_sum (s := Finset.univ) fun T _ => hpair_ineq S T
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at htot
  rw [hsum_A, hsum_η, hsum_G, hsum_R] at htot
  have hg_mono : (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
        (B ^ 2 / ((N_ang : ℝ) * (N_E : ℝ)) - B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D)) ≤
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * (pairCount F (D / 4) p_good : ℝ) :=
    mul_le_mul_of_nonneg_left hcount_ge (by positivity)
  linarith only [htot, hfc_nonneg, hsum_near, hg_mono]

private theorem rk3_spectral_spread_lower (k : ℕ) {x : PrefixIndex (k + 1) → ℝ} {η : ℝ}
    (hη : 0 < η) (hx : x ∈ bondRankThreeFieldEvent (k + 1) η) :
    let K := k + 3
    let u : PathShell (k + 1) := WithLp.toLp 2 (fun l => x ((pathCoeffEquiv (k + 1)).symm l))
    let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u, isSelfAdjoint_pathHamiltonian u⟩
    let E := H.2.isHermitian.eigenvalues
    ∃ i₀ i₁ i₂ : Fin K → Bool,
      i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      η / 2 ≤ E i₁ - E i₀ := by
  intro K u H E
  have honsite := (hx.2 0)
  have hex_dir : ∃ a : Fin 3, η / 2 ≤ |u (.inl (0, a))| := by
    by_contra! hall
    have hlt (a : Fin 3) : (onsiteVecOfPrefix (k + 1) x 0 a) ^ 2 < (η / 2) ^ 2 := by
      have ha : |u (.inl (0, a))| < η / 2 := hall a
      have heq : onsiteVecOfPrefix (k + 1) x 0 a = u (.inl (0, a)) := by
        simp [onsiteVecOfPrefix, u]
      rw [heq]
      exact sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hη)])
    have hsum : onsiteNormSq (onsiteVecOfPrefix (k + 1) x 0) < 3 * (η / 2) ^ 2 := by
      simp only [onsiteNormSq, Fin.sum_univ_three]
      linarith only [hlt 0, hlt 1, hlt 2]
    have h34 : 3 * (η / 2) ^ 2 < η ^ 2 := by nlinarith [sq_pos_of_pos hη]
    exact (hsum.trans h34).not_ge honsite
  obtain ⟨a_dir, ha_ge⟩ := hex_dir
  have hH_num : H.val = numberedGenerator (k + 1) x := by
    change pathHamiltonian u = numberedGenerator (k + 1) x
    rw [← numberedGenerator_shell u]
    congr 1
    funext i
    simp [u]
  -- Lower-bound `‖H.val‖` via Pauli Hilbert–Schmidt trace orthogonality.
  let P_word := pathWord (n := k + 1) (.inl (0, a_dir))
  let W_p := finitePauliMatrix P_word
  have hW_unit : W_p ∈ unitary (Reg K) := finitePauliMatrix_mem_unitary _
  have hW_norm : ‖star W_p‖ = 1 := by
    rw [norm_star]; exact CStarRing.norm_of_mem_unitary hW_unit
  have htr_eq : Matrix.trace (star W_p * H.val) =
      ((2 ^ K : ℕ) : ℂ) * ((u (.inl (0, a_dir)) : ℝ) : ℂ) := by
    rw [hH_num]
    unfold numberedGenerator
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single (.inl (0, a_dir))]
    · rw [Matrix.mul_smul, Matrix.trace_smul]
      have h1 : star W_p * W_p = 1 := (Unitary.mem_iff.mp hW_unit).1
      rw [h1, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        smul_eq_mul, mul_comm]
    · intro l _ hl_ne
      rw [Matrix.mul_smul, Matrix.trace_smul]
      have hne_w : P_word ≠ pathWord l := fun hw_eq => hl_ne (pathWord_injective hw_eq).symm
      rw [finitePauliMatrix_trace_star_mul_eq_zero_of_ne _ _ hne_w, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have htr_le : ‖Matrix.trace (star W_p * H.val)‖ ≤
      (Fintype.card (Fin K → Bool) : ℝ) * ‖star W_p * H.val‖ := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => norm_entry_le_l2_opNorm (star W_p * H.val) b b).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_K : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by simp
  rw [htr_eq, norm_mul, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat,
    Complex.norm_real, Real.norm_eq_abs, hcard_K] at htr_le
  have hmul_le : ‖star W_p * H.val‖ ≤ ‖H.val‖ :=
    (norm_mul_le _ _).trans (by rw [hW_norm, one_mul])
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos two_pos K
  have hH_ge : η / 2 ≤ ‖H.val‖ :=
    ha_ge.trans (le_of_mul_le_mul_left
      (htr_le.trans (mul_le_mul_of_nonneg_left hmul_le h2K_pos.le)) h2K_pos)
  -- `tr(H) = 0` gives `∑ E_i = 0`, while `‖H‖ ≤ max_i |E_i|`.
  have htr_H : H.val.trace = 0 := by
    rw [hH_num]
    unfold numberedGenerator
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Matrix.trace_smul,
      finitePauliMatrix_trace_eq_zero_of_ne_identity _ (pathWord_ne_identity l), smul_zero]
  have hsum_E : (∑ i : Fin K → Bool, E i) = 0 := by
    have hp1 := sum_pow_eigenvalues_eq_trace_pow_re' H.2.isHermitian 1
    simpa [htr_H] using hp1
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ E Finset.univ_nonempty
  have hE_min_nonpos : E i_min ≤ 0 := by
    by_contra! hpos
    have hsum_pos : 0 < ∑ i : Fin K → Bool, E i :=
      Finset.sum_pos (fun i _ => hpos.trans_le (hi_min i (Finset.mem_univ i))) Finset.univ_nonempty
    exact hsum_pos.ne' hsum_E
  have hE_max_nonneg : 0 ≤ E i_max := by
    by_contra! hneg
    have hsum_neg : (∑ i : Fin K → Bool, E i) < 0 :=
      Finset.sum_neg (fun i _ => (hi_max i (Finset.mem_univ i)).trans_lt hneg) Finset.univ_nonempty
    exact hsum_neg.ne hsum_E
  have hH_le_max : ‖H.val‖ ≤ max (-E i_min) (E i_max) := by
    let V := H.2.isHermitian.eigenvectorUnitary
    have hspec : H.val = V.val * Matrix.diagonal (fun i => (E i : ℂ)) * star V.val :=
      H.2.isHermitian.spectral_theorem
    have hiso : ‖H.val‖ = ‖Matrix.diagonal (fun i => (E i : ℂ))‖ := by
      conv_lhs => rw [hspec]
      exact l2_opNorm_unitary_conj_eq V.2 _
    rw [hiso, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right hE_max_nonneg)).mpr fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hi_min i (Finset.mem_univ i), le_max_left (-E i_min) (E i_max)],
      (hi_max i (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  have hspread : η / 2 ≤ E i_max - E i_min := by
    have hm := hH_ge.trans hH_le_max
    rcases max_choice (-E i_min) (E i_max) with h1 | h2
    · rw [h1] at hm; linarith only [hm, hE_max_nonneg]
    · rw [h2] at hm; linarith only [hm, hE_min_nonpos]
  have h01 : i_min ≠ i_max := by
    intro heq; rw [heq, sub_self] at hspread; linarith only [hspread, hη]
  have hcard_gt2 : ({i_min, i_max} : Finset (Fin K → Bool)).card <
      (Finset.univ : Finset (Fin K → Bool)).card := by
    have hle2 : ({i_min, i_max} : Finset (Fin K → Bool)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have h8 : 8 ≤ (Finset.univ : Finset (Fin K → Bool)).card := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact show 2 ^ 3 ≤ 2 ^ K from Nat.pow_le_pow_right two_pos (by omega)
    omega
  obtain ⟨i₂, _, hi₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_gt2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₂_not
  exact ⟨i_min, i_max, i₂, h01, Ne.symm hi₂_not.1, Ne.symm hi₂_not.2, hspread⟩

/-- Near-resonant subset-pair set where at least one of the three shifted detunings
`E_T - E_S`, `E_T - E_S + (E_j - E_i)`, `E_T - E_S - (E_j - E_i)` has magnitude at most `δ`. -/
def shiftedResonantSubsetPairs {I : Type*} [Fintype I] [DecidableEq I]
    (H : selfAdjoint (Matrix I I ℂ)) (q : ℕ) (i j : I) (δ : ℝ) :
    Finset (Finset I × Finset I) :=
  let F := (Finset.univ : Finset I).powersetCard q
  let E := H.2.isHermitian.eigenvalues
  let g := E j - E i
  (F ×ˢ F).filter fun ST =>
    |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k)| ≤ δ ∨
    |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) + g| ≤ δ ∨
    |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) - g| ≤ δ

private theorem pairMass_shifted_resolution_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : selfAdjoint (Matrix I I ℂ)) (W : unitary (Matrix I I ℂ)) (q : ℕ)
    (σ : ℝ) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (i j : I) :
    let F := (Finset.univ : Finset I).powersetCard q
    pairMass H W q σ w i j ≤
      8 * ((shiftedResonantSubsetPairs H q i j δ).card : ℝ) +
        12 * (F.card : ℝ) ^ 2 / (w * δ) := by
  classical
  intro F
  rw [pairMass_eq_shifted H W q σ w i j]
  unfold shiftedModes
  let E := H.2.isHermitian.eigenvalues
  let g := E j - E i
  let osc (z : ℂ) (x : ℝ) : ℝ := z.re * Real.sinc x - z.im * oddWeight x
  have hterm_id (z : ℂ) (d : ℝ) :
      2 * forwardTerm z (w * d) - forwardTerm z (w * (d + g)) - forwardTerm z (w * (d - g)) =
        2 * osc z (w * d) - osc z (w * (d + g)) - osc z (w * (d - g)) := by
    simp only [forwardTerm, osc]
    ring
  have hosc_le2 (z : ℂ) (x : ℝ) : |osc z x| ≤ 2 * ‖z‖ := by
    have h1 : |z.re * Real.sinc x| ≤ ‖z‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_real_sinc_le_one x)).trans
        (Complex.abs_re_le_norm z)
    have h2 : |z.im * oddWeight x| ≤ ‖z‖ := by
      rw [abs_mul, oddWeight, abs_mul]
      have ho : |Real.sin (x / 2)| * |Real.sinc (x / 2)| ≤ 1 :=
        mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (abs_real_sinc_le_one _)
      exact (mul_le_of_le_one_right (abs_nonneg _) ho).trans (Complex.abs_im_le_norm z)
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  have hosc_decay (z : ℂ) {x : ℝ} (hx : w * δ ≤ |x|) :
      |osc z x| ≤ 3 * ‖z‖ / (w * δ) := by
    have hwd : 0 < w * δ := mul_pos hw hδ
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hx; exact hwd.not_ge hx
    have hsinc : |Real.sinc x| ≤ 1 / (w * δ) := by
      calc |Real.sinc x| ≤ 1 / |x| := by
            simpa only [one_div] using abs_real_sinc_le_inv_abs hx_ne
        _ ≤ 1 / (w * δ) := one_div_le_one_div_of_le hwd hx
    have hodd : |oddWeight x| ≤ 2 / (w * δ) := by
      calc |oddWeight x| ≤ 2 / |x| := (le_min_iff.mp (odd_weight_bounds hx_ne)).2
        _ ≤ 2 / (w * δ) := div_le_div_of_nonneg_left two_pos.le hwd hx
    have h1 : |z.re * Real.sinc x| ≤ ‖z‖ * (1 / (w * δ)) := by
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm z) hsinc (abs_nonneg _) (norm_nonneg _)
    have h2 : |z.im * oddWeight x| ≤ ‖z‖ * (2 / (w * δ)) := by
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_im_le_norm z) hodd (abs_nonneg _) (norm_nonneg _)
    refine (abs_sub _ _).trans ?_
    calc |z.re * Real.sinc x| + |z.im * oddWeight x|
        ≤ ‖z‖ * (1 / (w * δ)) + ‖z‖ * (2 / (w * δ)) := add_le_add h1 h2
      _ = 3 * ‖z‖ / (w * δ) := by ring
  let K_term (S T : Finset I) : ℝ :=
    let z := (circuitMinor H W S * wave (-σ * ∑ k ∈ S, E k)) *
      conj (circuitMinor H W T * wave (-σ * ∑ k ∈ T, E k))
    let d := (∑ k ∈ T, E k) - (∑ k ∈ S, E k)
    2 * forwardTerm z (w * d) - forwardTerm z (w * (d + g)) - forwardTerm z (w * (d - g))
  have hcoe_sum : (∑ S : ↥F, ∑ T : ↥F, K_term S.val T.val) =
      ∑ ST ∈ F ×ˢ F, K_term ST.1 ST.2 := by
    calc (∑ S : ↥F, ∑ T : ↥F, K_term S.val T.val)
        = ∑ S ∈ F, ∑ T ∈ F, K_term S T := by
          rw [Finset.sum_coe_sort F (fun S => ∑ T : ↥F, K_term S T.val)]
          exact Finset.sum_congr rfl fun S _ => Finset.sum_coe_sort F (fun T => K_term S T)
      _ = ∑ ST ∈ F ×ˢ F, K_term ST.1 ST.2 := (Finset.sum_product' F F K_term).symm
  change (∑ S : ↥F, ∑ T : ↥F, K_term S.val T.val) ≤ _
  rw [hcoe_sum]
  let p_res (ST : Finset I × Finset I) : Prop :=
    |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k)| ≤ δ ∨
    |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) + g| ≤ δ ∨
    |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) - g| ≤ δ
  have hsplit := (Finset.sum_filter_add_sum_filter_not (F ×ˢ F) p_res
    (fun ST => K_term ST.1 ST.2)).symm
  rw [hsplit]
  have hz_le1 (S T : Finset I) :
      ‖(circuitMinor H W S * wave (-σ * ∑ k ∈ S, E k)) *
        conj (circuitMinor H W T * wave (-σ * ∑ k ∈ T, E k))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, wave, wave,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    exact mul_le_one₀
      (principal_weight_le (H.2.isHermitian.eigenvectorUnitary⁻¹ * W *
        H.2.isHermitian.eigenvectorUnitary)⁻¹ S)
      (norm_nonneg _)
      (principal_weight_le (H.2.isHermitian.eigenvectorUnitary⁻¹ * W *
        H.2.isHermitian.eigenvectorUnitary)⁻¹ T)
  have hres_bound : (∑ ST ∈ (F ×ˢ F).filter p_res, K_term ST.1 ST.2) ≤
      8 * ((shiftedResonantSubsetPairs H q i j δ).card : ℝ) := by
    have hterm_8 (ST : Finset I × Finset I) : K_term ST.1 ST.2 ≤ 8 := by
      dsimp only [K_term]
      rw [hterm_id]
      let z := (circuitMinor H W ST.1 * wave (-σ * ∑ k ∈ ST.1, E k)) *
        conj (circuitMinor H W ST.2 * wave (-σ * ∑ k ∈ ST.2, E k))
      let d := (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k)
      have h1 := le_abs_self (2 * osc z (w * d) - osc z (w * (d + g)) - osc z (w * (d - g)))
      have htri_a := abs_sub (2 * osc z (w * d) - osc z (w * (d + g))) (osc z (w * (d - g)))
      have htri_b := abs_sub (2 * osc z (w * d)) (osc z (w * (d + g)))
      have h2_osc : |2 * osc z (w * d)| = 2 * |osc z (w * d)| := by
        rw [abs_mul, abs_of_pos two_pos]
      rw [h2_osc] at htri_b
      have ho1 := hosc_le2 z (w * d)
      have ho2 := hosc_le2 z (w * (d + g))
      have ho3 := hosc_le2 z (w * (d - g))
      have hz1 : ‖z‖ ≤ 1 := hz_le1 ST.1 ST.2
      linarith only [h1, htri_a, htri_b, ho1, ho2, ho3, hz1]
    refine (Finset.sum_le_sum fun ST _ => hterm_8 ST).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hfar_bound : (∑ ST ∈ (F ×ˢ F).filter (fun ST => ¬ p_res ST), K_term ST.1 ST.2) ≤
      12 * (F.card : ℝ) ^ 2 / (w * δ) := by
    have hterm_12 (ST : Finset I × Finset I)
        (hST : ST ∈ (F ×ˢ F).filter (fun ST => ¬ p_res ST)) :
        K_term ST.1 ST.2 ≤ 12 / (w * δ) := by
      have hnot : ¬ p_res ST := (Finset.mem_filter.mp hST).2
      dsimp only [p_res] at hnot
      push Not at hnot
      obtain ⟨hd1, hd2, hd3⟩ := hnot
      dsimp only [K_term]
      rw [hterm_id]
      let z := (circuitMinor H W ST.1 * wave (-σ * ∑ k ∈ ST.1, E k)) *
        conj (circuitMinor H W ST.2 * wave (-σ * ∑ k ∈ ST.2, E k))
      let d := (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k)
      have hw1 : w * δ ≤ |w * d| := by
        rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left hd1.le hw.le
      have hw2 : w * δ ≤ |w * (d + g)| := by
        rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left hd2.le hw.le
      have hw3 : w * δ ≤ |w * (d - g)| := by
        rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left hd3.le hw.le
      have ho1 := hosc_decay z hw1
      have ho2 := hosc_decay z hw2
      have ho3 := hosc_decay z hw3
      have hz1 : ‖z‖ ≤ 1 := hz_le1 ST.1 ST.2
      have hwd_pos : 0 < w * δ := mul_pos hw hδ
      have h3_le : 3 * ‖z‖ / (w * δ) ≤ 3 / (w * δ) :=
        div_le_div_of_nonneg_right (by linarith only [hz1]) hwd_pos.le
      have h1 := le_abs_self (2 * osc z (w * d) - osc z (w * (d + g)) - osc z (w * (d - g)))
      have htri_a := abs_sub (2 * osc z (w * d) - osc z (w * (d + g))) (osc z (w * (d - g)))
      have htri_b := abs_sub (2 * osc z (w * d)) (osc z (w * (d + g)))
      have h2_osc : |2 * osc z (w * d)| = 2 * |osc z (w * d)| := by
        rw [abs_mul, abs_of_pos two_pos]
      rw [h2_osc] at htri_b
      linarith only [h1, htri_a, htri_b, ho1.trans h3_le, ho2.trans h3_le, ho3.trans h3_le,
        show 2 * (3 / (w * δ)) + 3 / (w * δ) + 3 / (w * δ) = 12 / (w * δ) by ring]
    have hcard_le : (((F ×ˢ F).filter (fun ST => ¬ p_res ST)).card : ℝ) ≤ (F.card : ℝ) ^ 2 := by
      have hc : ((F ×ˢ F).filter (fun ST => ¬ p_res ST)).card ≤ F.card * F.card :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_product F F)
      simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hc
    calc (∑ ST ∈ (F ×ˢ F).filter (fun ST => ¬ p_res ST), K_term ST.1 ST.2)
        ≤ ∑ _ST ∈ (F ×ˢ F).filter (fun ST => ¬ p_res ST), (12 / (w * δ)) :=
          Finset.sum_le_sum fun ST hST => hterm_12 ST hST
      _ = (((F ×ˢ F).filter (fun ST => ¬ p_res ST)).card : ℝ) * (12 / (w * δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F.card : ℝ) ^ 2 * (12 / (w * δ)) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg (by norm_num) (mul_pos hw hδ).le)
      _ = 12 * (F.card : ℝ) ^ 2 / (w * δ) := by ring
  exact add_le_add hres_bound hfar_bound

private theorem card_exact_shifted_subset_collisions_le {I : Type*} [Fintype I] [DecidableEq I]
    {E : I → ℝ} (hmax : MaximallyProjectiveEnergy E) (q : ℕ) (r₀ : ℝ) :
    let F := (Finset.univ : Finset I).powersetCard q
    ((F ×ˢ F).filter fun ST => (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) = r₀).card ≤ F.card := by
  classical
  intro F
  let S_eq := (F ×ˢ F).filter fun ST => (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) = r₀
  have hinj : Set.InjOn Prod.fst (S_eq : Set (Finset I × Finset I)) := by
    rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 hS_eq
    dsimp only at hS_eq
    subst hS_eq
    simp only [Finset.mem_coe, S_eq, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hT_sum : (∑ k ∈ T₁, E k) = ∑ k ∈ T₂, E k := by linarith only [h1.2, h2.2]
    have hcard1 : T₁.card = q := (Finset.mem_powersetCard.mp h1.1.2).2
    have hcard2 : T₂.card = q := (Finset.mem_powersetCard.mp h2.1.2).2
    let m_diff (k : I) : ℤ := (if k ∈ T₁ then 1 else 0) - (if k ∈ T₂ then 1 else 0)
    have hm_bal : (∑ k : I, m_diff k) = 0 := by
      simp only [m_diff, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hcard1, hcard2, sub_self]
    have hm_E : (∑ k : I, (m_diff k : ℝ) * E k) = 0 := by
      have hexp : ∀ k : I, (m_diff k : ℝ) * E k =
          (if k ∈ T₁ then E k else 0) - (if k ∈ T₂ then E k else 0) := by
        intro k; dsimp only [m_diff]; split_ifs <;> simp
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hT_sum, sub_self]
    have hm0 := hmax m_diff hm_bal hm_E
    have hT_eq : T₁ = T₂ := by
      ext k
      have hk := congrFun hm0 k
      dsimp only [m_diff, Pi.zero_apply] at hk
      by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂ <;> simp [hk1, hk2] at hk ⊢
    exact Prod.ext rfl hT_eq
  have hsub : S_eq.image Prod.fst ⊆ F := by
    intro S hS
    obtain ⟨⟨S', _T'⟩, hmem, rfl⟩ := Finset.mem_image.mp hS
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  calc S_eq.card = (S_eq.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ F.card := Finset.card_le_card hsub

private theorem exists_subset_resolution_horizon {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : selfAdjoint (Matrix I I ℂ))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (q : ℕ) :
    let B : ℝ := ((Fintype.card I).choose q : ℕ)
    ∃ W_sub : ℝ, 0 < W_sub ∧
      ∀ {w : ℝ}, W_sub ≤ w →
        ∀ (W : unitary (Matrix I I ℂ)) (σ : ℝ) (i j : I),
          pairMass H W q σ w i j ≤ 25 * B ∧
          ∀ (L : Matrix I I ℂ →L[ℂ] ℂ), ‖L‖ ≤ 1 → L (unitaryEvolution H.val σ) = 0 →
            forwardContrast (coefficient H W L σ (q := q))
              (frequency H.2.isHermitian.eigenvalues) w ≤ 25 * B := by
  classical
  intro B
  let F := (Finset.univ : Finset I).powersetCard q
  have hF_card : (F.card : ℝ) = B := by simp [F, B]
  by_cases hB0 : F.card = 0
  · refine ⟨1, zero_lt_one, fun {w} _hw W σ i j => ?_⟩
    have hF_empty : F = ∅ := Finset.card_eq_zero.mp hB0
    have hB_zero : B = 0 := by rw [← hF_card, hB0, Nat.cast_zero]
    have hpm_any (i₁ i₂ : I) : pairMass H W q σ w i₁ i₂ = 0 := by
      rw [pairMass_eq_shifted]
      haveI : IsEmpty ↥F := ⟨fun x => by
        have hx : x.val ∈ (∅ : Finset (Finset I)) := hF_empty ▸ x.2
        exact Finset.notMem_empty _ hx⟩
      simp [shiftedModes]
    refine ⟨by rw [hpm_any i j, hB_zero, mul_zero], fun L hL hz => ?_⟩
    obtain ⟨i', hi'⟩ := pair_dominates_contrast H W L hL q σ w hz j
    exact hi'.trans (by rw [hpm_any i' j, hB_zero, mul_zero])
  have hB_pos : 0 < B := by rw [← hF_card]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
  let E := H.2.isHermitian.eigenvalues
  let AllVals : Finset ℝ :=
    (((F ×ˢ F) ×ˢ (Finset.univ ×ˢ Finset.univ)).biUnion fun p =>
      let d := (∑ k ∈ p.1.2, E k) - (∑ k ∈ p.1.1, E k)
      let g := E p.2.2 - E p.2.1
      {|d|, |d + g|, |d - g|}).filter (fun v => 0 < v)
  let δ : ℝ := if hne : AllVals.Nonempty then (AllVals.min' hne) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · exact half_pos (Finset.mem_filter.mp (AllVals.min'_mem hne)).2
    · exact zero_lt_one
  have hno_small (ST : Finset I × Finset I) (hST : ST ∈ F ×ˢ F) (i j : I)
      {v : ℝ} (hv_in : v ∈ ({|(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k)|,
        |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) + (E j - E i)|,
        |(∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) - (E j - E i)|} : Finset ℝ))
      (hv_le : v ≤ δ) : v = 0 := by
    have hv_nn : 0 ≤ v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with rfl | rfl | rfl <;> exact abs_nonneg _
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    have hv_mem : v ∈ AllVals := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨(ST, (i, j)), Finset.mem_product.mpr ⟨hST, Finset.mem_product.mpr
          ⟨Finset.mem_univ i, Finset.mem_univ j⟩⟩, hv_in⟩, hv_pos⟩
    have hne : AllVals.Nonempty := ⟨v, hv_mem⟩
    have hmin_le : AllVals.min' hne ≤ v := AllVals.min'_le v hv_mem
    have hmin_pos : 0 < AllVals.min' hne := (Finset.mem_filter.mp (AllVals.min'_mem hne)).2
    have hδ_eq : δ = AllVals.min' hne / 2 := dif_pos hne
    linarith only [hv_le, hmin_le, hmin_pos, hδ_eq]
  have hcard_Rδ (i j : I) : (shiftedResonantSubsetPairs H q i j δ).card ≤ 3 * F.card := by
    let g := E j - E i
    let S₀ := (F ×ˢ F).filter fun ST => (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) = 0
    let S₁ := (F ×ˢ F).filter fun ST => (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) = -g
    let S₂ := (F ×ˢ F).filter fun ST => (∑ k ∈ ST.2, E k) - (∑ k ∈ ST.1, E k) = g
    have hsub : shiftedResonantSubsetPairs H q i j δ ⊆ (S₀ ∪ S₁) ∪ S₂ := by
      intro ST hST
      obtain ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hST
      rcases hdisj with h0 | h1 | h2
      · have hz := abs_eq_zero.mp (hno_small ST hprod i j (by dsimp only [E]; simp) h0)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hprod, hz⟩))
      · have hz := abs_eq_zero.mp (hno_small ST hprod i j (by dsimp only [E]; simp) h1)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hprod, by linarith only [hz]⟩))
      · have hz := abs_eq_zero.mp (hno_small ST hprod i j (by dsimp only [E]; simp) h2)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hprod, by linarith only [hz]⟩)
    calc (shiftedResonantSubsetPairs H q i j δ).card
        ≤ ((S₀ ∪ S₁) ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ (S₀ ∪ S₁).card + S₂.card := Finset.card_union_le _ _
      _ ≤ S₀.card + S₁.card + S₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ F.card + F.card + F.card := Nat.add_le_add
          (Nat.add_le_add (card_exact_shifted_subset_collisions_le hmax q 0)
            (card_exact_shifted_subset_collisions_le hmax q (-g)))
          (card_exact_shifted_subset_collisions_le hmax q g)
      _ = 3 * F.card := by omega
  let W_sub : ℝ := max 1 (12 * B / δ)
  have hW_pos : 0 < W_sub := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨W_sub, hW_pos, fun {w} hw W σ i j => ?_⟩
  have hw_pos : 0 < w := hW_pos.trans_le hw
  have hpm_le := pairMass_shifted_resolution_le H W q σ hw_pos hδ_pos i j
  dsimp only at hpm_le
  have h12_le : 12 * (F.card : ℝ) ^ 2 / (w * δ) ≤ B := by
    rw [hF_card, div_le_iff₀ (mul_pos hw_pos hδ_pos)]
    have hw_ge : 12 * B / δ ≤ w := (le_max_right 1 _).trans hw
    have hmul := (div_le_iff₀ hδ_pos).mp hw_ge
    nlinarith only [hmul, hB_pos]
  have h8_le : 8 * ((shiftedResonantSubsetPairs H q i j δ).card : ℝ) ≤ 24 * B := by
    have hc : ((shiftedResonantSubsetPairs H q i j δ).card : ℝ) ≤ 3 * B := by
      rw [← hF_card]; exact_mod_cast hcard_Rδ i j
    linarith only [hc]
  have hpm25 : pairMass H W q σ w i j ≤ 25 * B := by linarith only [hpm_le, h8_le, h12_le]
  refine ⟨hpm25, fun L hL hz => ?_⟩
  obtain ⟨i', hi'⟩ := pair_dominates_contrast H W L hL q σ w hz j
  -- Apply the same bound to `(i', j)`!
  have hpm_i' := pairMass_shifted_resolution_le H W q σ hw_pos hδ_pos i' j
  dsimp only at hpm_i'
  have h8_i' : 8 * ((shiftedResonantSubsetPairs H q i' j δ).card : ℝ) ≤ 24 * B := by
    have hc : ((shiftedResonantSubsetPairs H q i' j δ).card : ℝ) ≤ 3 * B := by
      rw [← hF_card]; exact_mod_cast hcard_Rδ i' j
    linarith only [hc]
  exact hi'.trans (by linarith only [hpm_i', h8_i', h12_le])

private theorem asymptotic_resolved_vs_pairMass_growth (C_norm M_mult : ℝ)
    (hC : 0 < C_norm) (_hM : 0 ≤ M_mult) :
    ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let D : ℕ := 2 ^ K
      let B : ℝ := (D.choose (D / 2) : ℕ)
      25 * B < B ^ 2 * (9 / 10 : ℝ) ^ D ∧
      M_mult * B ^ 2 * (9 / 10 : ℝ) ^ D < B ^ 2 * (94 / 100 : ℝ) ^ D ∧
      (∀ (A g : ℝ), 0 ≤ A → A ≤ C_norm * (K : ℝ) → ((K : ℝ)⁻¹ ^ 2) / 2 ≤ g →
        let η := (9 / 10 : ℝ) ^ D
        let N_ang : ℕ := ⌊(10 / 9 : ℝ) ^ (D / 2) * (2 * Real.pi)⌋₊ + 1
        let N_E : ℕ := ⌊(2 / g) * (2 * ((D / 2 : ℕ) : ℝ) * A)⌋₊ + 1
        16 / g ≤ (11 / 10 : ℝ) ^ D ∧
        η ≤ 1 / 8 ∧
        B ^ 2 * (94 / 100 : ℝ) ^ D ≤
          (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
              (B ^ 2 / ((N_ang : ℝ) * (N_E : ℝ)) - B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D)) -
            2 * B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) - B ^ 2 * η) := by
  have hD_tendsto : Tendsto (fun k : ℕ => (2 : ℕ) ^ (k + 3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 3)
  have hn_tendsto : Tendsto (fun k : ℕ => (2 : ℕ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 1)
  have hquarter := hn_tendsto.eventually
    (quarter_price_of_base (c := 9 / 10) (by norm_num))
  have hquarter_small := hn_tendsto.eventually
    (quarter_price_of_base (c := 895 / 1000) (by norm_num))
  have hM_ratio : ∀ᶠ k : ℕ in atTop,
      (M_mult + 1) * ((9 / 10 : ℝ) / (94 / 100 : ℝ)) ^ (2 ^ (k + 3) : ℕ) < 1 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (9 / 10 : ℝ) / (94 / 100 : ℝ) < 1)
    have h0 := (hlim.const_mul (M_mult + 1)).comp hD_tendsto
    rw [mul_zero] at h0
    exact h0.eventually_lt_const zero_lt_one
  have hpoly_decay : ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let D : ℕ := 2 ^ K
      (5120 * (C_norm + 1) * (D : ℝ) ^ 2) *
        ((941 / 1000 : ℝ) ^ 2 / ((199 / 200 : ℝ) ^ 2 * (9 / 10))) ^ (D / 2) < 1 ∧
      4 * ((94 / 100 : ℝ) / (941 / 1000 : ℝ)) ^ D < 1 ∧
      50 * ((895 / 1000 : ℝ) / (9 / 10 : ℝ)) ^ D < 1 := by
    have hr2 : (94 / 100 : ℝ) / (941 / 1000 : ℝ) < 1 := by norm_num
    have hr3 : (895 / 1000 : ℝ) / (9 / 10 : ℝ) < 1 := by norm_num
    have hD2_tendsto : Tendsto (fun k : ℕ => (2 : ℕ) ^ (k + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 2)
    have h_inv_gt1 : 1 < (((199 / 200 : ℝ) ^ 2 * (9 / 10)) / (941 / 1000 : ℝ) ^ 2) := by norm_num
    have ht1 := ((tendsto_pow_const_div_const_pow_of_one_lt 2 h_inv_gt1).const_mul
      (20480 * (C_norm + 1))).comp hD2_tendsto
    rw [mul_zero] at ht1
    have ht2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr2).const_mul 4).comp hD_tendsto
    rw [mul_zero] at ht2
    have ht3 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr3).const_mul 50).comp hD_tendsto
    rw [mul_zero] at ht3
    filter_upwards [ht1.eventually_lt_const zero_lt_one,
      ht2.eventually_lt_const zero_lt_one,
      ht3.eventually_lt_const zero_lt_one] with k hk1 hk2 hk3
    refine ⟨?_, hk2, hk3⟩
    have hD_div2 : 2 ^ (k + 3) / 2 = 2 ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ two_pos]
    have hD_sq : ((2 ^ (k + 3) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ (k + 2) : ℕ) : ℝ) ^ 2 := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; push_cast; ring
    dsimp only [Function.comp_apply] at hk1
    rw [hD_div2, hD_sq]
    have hrew : (5120 * (C_norm + 1) * (4 * ((2 ^ (k + 2) : ℕ) : ℝ) ^ 2)) *
        ((941 / 1000 : ℝ) ^ 2 / ((199 / 200 : ℝ) ^ 2 * (9 / 10))) ^ (2 ^ (k + 2) : ℕ) =
        20480 * (C_norm + 1) * (((2 ^ (k + 2) : ℕ) : ℝ) ^ 2 /
          (((199 / 200 : ℝ) ^ 2 * (9 / 10)) / (941 / 1000 : ℝ) ^ 2) ^ (2 ^ (k + 2) : ℕ)) := by
      rw [← inv_div (((199 / 200 : ℝ) ^ 2 * (9 / 10))) ((941 / 1000 : ℝ) ^ 2), inv_pow]
      ring
    rwa [hrew]
  filter_upwards [eventually_ge_atTop 24, hquarter, hquarter_small, hM_ratio, hpoly_decay] with
    k hk20 hqp hqp85 hMr ⟨hpd1, hpd2, hpd3⟩
  intro K D B
  let n := 2 ^ (k + 1)
  have hd_4n : D = 4 * n := by
    dsimp only [D, K, n]; rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
  have hd_2n : D / 2 = 2 * n := by omega
  have hd_n : D / 4 = n := by omega
  have hB_pos : 0 < B := by
    dsimp only [B]; exact_mod_cast Nat.choose_pos (Nat.div_le_self D 2)
  have hB85_ge2 : 2 ≤ B * (895 / 1000 : ℝ) ^ D := by
    have h1 : (1 : ℝ) ≤ 2 ^ n * (3 / 2 : ℝ) ^ (4 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    change 2 ^ n * (3 / 2 : ℝ) ^ (4 * n) ≤
      (1 / 2 : ℝ) * (((4 * n).choose (2 * n) : ℕ) : ℝ) * (895 / 1000 : ℝ) ^ (4 * n) at hqp85
    have hB_eq : (((4 * n).choose (2 * n) : ℕ) : ℝ) = B := by dsimp only [B]; rw [hd_2n, hd_4n]
    rw [hB_eq, ← hd_4n] at hqp85
    rw [← hd_4n] at h1
    linarith only [h1, hqp85]
  have h25B_lt : 25 * B < B ^ 2 * (9 / 10 : ℝ) ^ D := by
    have hdiv : 50 * (895 / 1000 : ℝ) ^ D < (9 / 10 : ℝ) ^ D := by
      have hp9 : 0 < (9 / 10 : ℝ) ^ D := by positivity
      rwa [div_pow, ← mul_div_assoc, div_lt_one hp9] at hpd3
    have h25 : 25 < B * (9 / 10 : ℝ) ^ D := by
      have hm := mul_lt_mul_of_pos_left hdiv hB_pos
      have hm2 := mul_le_mul_of_nonneg_left hB85_ge2 (by norm_num : (0 : ℝ) ≤ 50)
      nlinarith only [hm, hm2]
    nlinarith only [mul_lt_mul_of_pos_left h25 hB_pos]
  have hMB_lt : M_mult * B ^ 2 * (9 / 10 : ℝ) ^ D < B ^ 2 * (94 / 100 : ℝ) ^ D := by
    have hp94 : 0 < (94 / 100 : ℝ) ^ D := by positivity
    rw [div_pow, ← mul_div_assoc, div_lt_one hp94] at hMr
    have hlt_pow : M_mult * (9 / 10 : ℝ) ^ D < (94 / 100 : ℝ) ^ D := by
      have h90_pos : 0 < (9 / 10 : ℝ) ^ D := by positivity
      linarith only [hMr, h90_pos]
    nlinarith only [mul_lt_mul_of_pos_left hlt_pow (sq_pos_of_pos hB_pos)]
  refine ⟨h25B_lt, hMB_lt, fun A g hA0 hAC hg_lo => ?_⟩
  intro η N_ang N_E
  have hg_pos : 0 < g := (div_pos (pow_pos (inv_pos.mpr (by positivity)) 2) two_pos).trans_le hg_lo
  have h16g_le : 16 / g ≤ (11 / 10 : ℝ) ^ D := by
    have h16g_upper : 16 / g ≤ 32 * (K : ℝ) ^ 2 := by
      rw [div_le_iff₀ hg_pos]
      have hm := mul_le_mul_of_nonneg_left hg_lo (by norm_num : (0 : ℝ) ≤ 32 * (K : ℝ) ^ 2)
      have hcancel : (32 * (K : ℝ) ^ 2) * (((K : ℝ)⁻¹ ^ 2) / 2) = 16 := by
        have hKne : (K : ℝ) ≠ 0 := by positivity
        field_simp [hKne]; ring
      linarith only [hm, hcancel]
    have h11_ge : 32 * (K : ℝ) ^ 2 ≤ (11 / 10 : ℝ) ^ D := by
      have h11_8 : (2 : ℝ) ≤ (11 / 10 : ℝ) ^ 8 := by norm_num
      have hD_div8 : 3 * K ≤ D / 8 := by
        have hlt2 : k - 2 + 1 ≤ 2 ^ (k - 2) := Nat.lt_two_pow_self (n := k - 2)
        have h4 : 4 * (k - 2 + 1) ≤ 2 ^ k := by
          calc 4 * (k - 2 + 1) ≤ 2 ^ 2 * 2 ^ (k - 2) := Nat.mul_le_mul_left 4 hlt2
            _ = 2 ^ k := by rw [← pow_add]; congr 1; omega
        have hdiv_eq : D / 8 = 2 ^ k := by
          dsimp only [D, K]
          rw [pow_add, show 2 ^ 3 = 8 from rfl, Nat.mul_div_cancel _ (by decide)]
        rw [hdiv_eq]
        dsimp only [K]
        omega
      have hK_le_2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
      calc 32 * (K : ℝ) ^ 2
          ≤ (2 : ℝ) ^ 5 * ((2 : ℝ) ^ K) ^ 2 := by
            rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le_2K 2) (by positivity)
        _ ≤ (2 : ℝ) ^ (3 * K) := by
            rw [← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (2 : ℝ) ^ (D / 8) := pow_le_pow_right₀ (by norm_num) hD_div8
        _ ≤ ((11 / 10 : ℝ) ^ 8) ^ (D / 8) := pow_le_pow_left₀ (by norm_num) h11_8 _
        _ = (11 / 10 : ℝ) ^ (8 * (D / 8)) := (pow_mul _ _ _).symm
        _ ≤ (11 / 10 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le D 8)
    exact h16g_upper.trans h11_ge
  -- `η ≤ 1 / 8`
  have hη8 : η ≤ 1 / 8 := by
    dsimp only [η]
    have h20 : 20 ≤ D := by dsimp only [D, K]; have := Nat.lt_two_pow_self (n := k + 3); omega
    calc (9 / 10 : ℝ) ^ D ≤ (9 / 10 : ℝ) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h20
      _ ≤ 1 / 8 := by norm_num
  refine ⟨h16g_le, hη8, ?_⟩
  -- Bound `N_ang * N_E` from above:
  have hN_ang_le : (N_ang : ℝ) ≤ 10 * (10 / 9 : ℝ) ^ (D / 2) := by
    dsimp only [N_ang]
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hfl : (⌊(10 / 9 : ℝ) ^ (D / 2) * (2 * Real.pi)⌋₊ : ℝ) ≤
        8 * (10 / 9 : ℝ) ^ (D / 2) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      linarith [mul_le_mul_of_nonneg_left hpi (by positivity : 0 ≤ (10 / 9 : ℝ) ^ (D / 2))]
    have h1_le : (2 : ℝ) ≤ 2 * (10 / 9 : ℝ) ^ (D / 2) :=
      le_mul_of_one_le_right two_pos.le (one_le_pow₀ (by norm_num))
    push_cast
    linarith only [hfl, h1_le]
  have hN_E_le : (N_E : ℝ) ≤ 8 * (C_norm + 1) * (D : ℝ) ^ 2 := by
    dsimp only [N_E]
    have h2g : 2 / g ≤ 4 * (K : ℝ) ^ 2 := by
      rw [div_le_iff₀ hg_pos]
      have hm := mul_le_mul_of_nonneg_left hg_lo (by norm_num : (0 : ℝ) ≤ 4 * (K : ℝ) ^ 2)
      have hcancel : (4 * (K : ℝ) ^ 2) * (((K : ℝ)⁻¹ ^ 2) / 2) = 2 := by
        have hKne : (K : ℝ) ≠ 0 := by positivity
        field_simp [hKne]; ring
      linarith only [hm, hcancel]
    have hD2_le : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast Nat.mul_div_le D 2
    have hprod_E : (2 / g) * (2 * ((D / 2 : ℕ) : ℝ) * A) ≤
        4 * C_norm * (D : ℝ) * (K : ℝ) ^ 3 := by
      have ha1 : 2 * ((D / 2 : ℕ) : ℝ) * A ≤ (D : ℝ) * (C_norm * (K : ℝ)) :=
        mul_le_mul hD2_le hAC hA0 (by positivity)
      calc (2 / g) * (2 * ((D / 2 : ℕ) : ℝ) * A)
          ≤ (4 * (K : ℝ) ^ 2) * ((D : ℝ) * (C_norm * (K : ℝ))) :=
            mul_le_mul h2g ha1 (by positivity) (by positivity)
        _ = 4 * C_norm * (D : ℝ) * (K : ℝ) ^ 3 := by ring
    have hK3_le_D : (K : ℝ) ^ 3 ≤ (D : ℝ) := by
      have hnat : K ^ 3 ≤ 2 ^ K := by
        have hlt4 : K / 4 + 1 ≤ 2 ^ (K / 4) := Nat.lt_two_pow_self (n := K / 4)
        have hK_le4 : K ≤ 2 ^ (K / 4 + 2) := by
          have hdiv4 : K ≤ 4 * (K / 4 + 1) := by omega
          calc K ≤ 4 * (K / 4 + 1) := hdiv4
            _ ≤ 4 * 2 ^ (K / 4) := Nat.mul_le_mul_left 4 hlt4
            _ = 2 ^ (K / 4 + 2) := by rw [pow_add, mul_comm]; rfl
        have hexp4 : (K / 4 + 2) * 3 ≤ K := by dsimp only [K]; omega
        calc K ^ 3 ≤ (2 ^ (K / 4 + 2)) ^ 3 := Nat.pow_le_pow_left hK_le4 3
          _ = 2 ^ ((K / 4 + 2) * 3) := (pow_mul 2 (K / 4 + 2) 3).symm
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hexp4
      exact_mod_cast hnat
    have hfl_E : (⌊(2 / g) * (2 * ((D / 2 : ℕ) : ℝ) * A)⌋₊ : ℝ) ≤
        4 * C_norm * (D : ℝ) ^ 2 := by
      refine (Nat.floor_le (by positivity)).trans (hprod_E.trans ?_)
      calc 4 * C_norm * (D : ℝ) * (K : ℝ) ^ 3
          ≤ 4 * C_norm * (D : ℝ) * (D : ℝ) :=
            mul_le_mul_of_nonneg_left hK3_le_D (by positivity)
        _ = 4 * C_norm * (D : ℝ) ^ 2 := by ring
    have h2_le : (2 : ℝ) ≤ 4 * (D : ℝ) ^ 2 := by
      have h1D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.two_pow_pos K
      nlinarith
    push_cast
    nlinarith only [hfl_E, h2_le, hC]
  have hN_prod_le : (N_ang : ℝ) * (N_E : ℝ) ≤
      80 * (C_norm + 1) * (D : ℝ) ^ 2 * (10 / 9 : ℝ) ^ (D / 2) := by
    calc (N_ang : ℝ) * (N_E : ℝ)
        ≤ (10 * (10 / 9 : ℝ) ^ (D / 2)) * (8 * (C_norm + 1) * (D : ℝ) ^ 2) :=
          mul_le_mul hN_ang_le hN_E_le (Nat.cast_nonneg _) (by positivity)
      _ = 80 * (C_norm + 1) * (D : ℝ) ^ 2 * (10 / 9 : ℝ) ^ (D / 2) := by ring
  -- Now lower-bound the main gain term `(1/32) * (199/200)^D * B^2 / (N_ang * N_E)`:
  have hgain_main : 2 * B ^ 2 * (941 / 1000 : ℝ) ^ D ≤
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * (B ^ 2 / ((N_ang : ℝ) * (N_E : ℝ))) := by
    have hN_pos : 0 < (N_ang : ℝ) * (N_E : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
    have hbase_even : 2 * (D / 2) = D := by omega
    have h199_even : (199 / 200 : ℝ) ^ D = ((199 / 200 : ℝ) ^ 2) ^ (D / 2) := by
      rw [← pow_mul, hbase_even]
    have h941_even : (941 / 1000 : ℝ) ^ D = ((941 / 1000 : ℝ) ^ 2) ^ (D / 2) := by
      rw [← pow_mul, hbase_even]
    have hpd1_rew : (5120 * (C_norm + 1) * (D : ℝ) ^ 2) * (941 / 1000 : ℝ) ^ D ≤
        (199 / 200 : ℝ) ^ D * (9 / 10 : ℝ) ^ (D / 2) := by
      rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity), mul_pow] at hpd1
      rw [h941_even, h199_even]
      exact hpd1.le
    have hstep1 : 2 * B ^ 2 * (941 / 1000 : ℝ) ^ D ≤
        (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D *
          (B ^ 2 / (80 * (C_norm + 1) * (D : ℝ) ^ 2 * (10 / 9 : ℝ) ^ (D / 2))) := by
      have hden80_pos : 0 < 80 * (C_norm + 1) * (D : ℝ) ^ 2 * (10 / 9 : ℝ) ^ (D / 2) := by
        positivity
      rw [← mul_div_assoc, le_div_iff₀ hden80_pos]
      have hinv109 : (10 / 9 : ℝ) ^ (D / 2) * (9 / 10 : ℝ) ^ (D / 2) = 1 := by
        rw [← mul_pow]; norm_num
      have hm := mul_le_mul_of_nonneg_left hpd1_rew (by positivity : 0 ≤ (1 / 32 : ℝ) * B ^ 2 * (10 / 9 : ℝ) ^ (D / 2))
      have hL_id : ((1 / 32 : ℝ) * B ^ 2 * (10 / 9 : ℝ) ^ (D / 2)) *
          ((5120 * (C_norm + 1) * (D : ℝ) ^ 2) * (941 / 1000 : ℝ) ^ D) =
          2 * B ^ 2 * (941 / 1000 : ℝ) ^ D *
            (80 * (C_norm + 1) * (D : ℝ) ^ 2 * (10 / 9 : ℝ) ^ (D / 2)) := by ring
      have hR_id : ((1 / 32 : ℝ) * B ^ 2 * (10 / 9 : ℝ) ^ (D / 2)) *
          ((199 / 200 : ℝ) ^ D * (9 / 10 : ℝ) ^ (D / 2)) =
          (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * B ^ 2 *
            ((10 / 9 : ℝ) ^ (D / 2) * (9 / 10 : ℝ) ^ (D / 2)) := by ring
      rw [hL_id, hR_id, hinv109, mul_one] at hm
      exact hm
    exact hstep1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg B) hN_pos hN_prod_le) (by positivity))
  -- Bound the small Hamming-near and `η` error terms by `B ^ 2 * (941 / 1000) ^ D`!
  have hnear_le : B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) ≤ (1 / 2 : ℝ) * B ^ 2 * η := by
    change 2 ^ n * (3 / 2 : ℝ) ^ (4 * n) ≤
      (1 / 2 : ℝ) * (((4 * n).choose (2 * n) : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (4 * n) at hqp
    have hB_eq : (((4 * n).choose (2 * n) : ℕ) : ℝ) = B := by dsimp only [B]; rw [hd_2n, hd_4n]
    rw [hB_eq, ← hd_4n, ← hd_n] at hqp
    have hm := mul_le_mul_of_nonneg_left hqp hB_pos.le
    dsimp only [η]
    linarith only [hm, show B * ((1 / 2 : ℝ) * B * (9 / 10 : ℝ) ^ D) =
      (1 / 2 : ℝ) * B ^ 2 * (9 / 10 : ℝ) ^ D by ring]
  have hη_le_941 : 3 * B ^ 2 * η ≤ B ^ 2 * (941 / 1000 : ℝ) ^ D := by
    dsimp only [η]
    have h90_le_94 : (9 / 10 : ℝ) ^ D ≤ (94 / 100 : ℝ) ^ D :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) D
    have h4_94 : 4 * (94 / 100 : ℝ) ^ D ≤ (941 / 1000 : ℝ) ^ D := by
      have hp : 0 < (941 / 1000 : ℝ) ^ D := by positivity
      rw [div_pow, ← mul_div_assoc, div_lt_one hp] at hpd2
      exact hpd2.le
    have h3_90 : 3 * (9 / 10 : ℝ) ^ D ≤ (941 / 1000 : ℝ) ^ D := by
      have h94_nn : 0 ≤ (94 / 100 : ℝ) ^ D := by positivity
      linarith [mul_le_mul_of_nonneg_left h90_le_94 (by norm_num : (0 : ℝ) ≤ 3), h4_94]
    have hm := mul_le_mul_of_nonneg_left h3_90 (sq_nonneg B)
    linarith only [hm]
  have h199_le1 : (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D ≤ 1 := by
    have h1 : (199 / 200 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [h1]
  have hsub1 : (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * (B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D)) ≤
      (1 / 2 : ℝ) * (B ^ 2 * η) :=
    ((mul_le_of_le_one_left (by positivity) h199_le1).trans hnear_le).trans_eq (by ring)
  have h2_near : 2 * B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) ≤ B ^ 2 * η := by
    have hm := mul_le_mul_of_nonneg_left hnear_le two_pos.le
    linarith only [hm, show 2 * (B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D)) =
      2 * B * (2 ^ (D / 4) * (3 / 2 : ℝ) ^ D) by ring,
      show 2 * ((1 / 2 : ℝ) * B ^ 2 * η) = B ^ 2 * η by ring]
  have hη_sum_le : (1 / 2 : ℝ) * (B ^ 2 * η) + (B ^ 2 * η) + (B ^ 2 * η) ≤
      B ^ 2 * (941 / 1000 : ℝ) ^ D := by
    have hnn : 0 ≤ B ^ 2 * η := mul_nonneg (sq_nonneg B) (by dsimp only [η]; positivity)
    linarith only [hnn, hη_le_941, show 3 * B ^ 2 * η = 3 * (B ^ 2 * η) by ring]
  have hgain_2 : 2 * (B ^ 2 * (941 / 1000 : ℝ) ^ D) ≤
      (1 / 32 : ℝ) * (199 / 200 : ℝ) ^ D * (B ^ 2 / ((N_ang : ℝ) * (N_E : ℝ))) := by
    linarith only [hgain_main, show 2 * B ^ 2 * (941 / 1000 : ℝ) ^ D =
      2 * (B ^ 2 * (941 / 1000 : ℝ) ^ D) by ring]
  have h94_le_941 : B ^ 2 * (94 / 100 : ℝ) ^ D ≤ B ^ 2 * (941 / 1000 : ℝ) ^ D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) D) (sq_nonneg B)
  rw [mul_sub]
  linarith only [hgain_2, hsub1, h2_near, hη_sum_le, h94_le_941]

/-- Complete resolution of Prong 2 (`resolvedContrast` vs. `pairMass` and full-budget wait law):
1. **Unconditional `(94 / 100) ^ D` Spurious Floor on `resolvedContrast`:** Almost surely under
   `pathPauliDisorderLaw`, for every `M ≥ 0`, eventually in `k` (`K = k + 3`, `D = 2 ^ K`,
   `B = D.choose (D / 2)`), for every origin `σ ∈ ℝ`, every window `w ≥ (11 / 10) ^ D`, every
   circuit `C : TwoQubitCircuit K`, and every `v ∈ laboratoryDates H C.eval (1 / 10)` (regardless of
   `C.gateCount` and regardless of `v - σ`), there exists a contractive reading `L` vanishing on
   `U_H(σ)` with `resolvedContrast ≥ B ^ 2 * (94 / 100) ^ D > M * B ^ 2 * (9 / 10) ^ D`.
2. **Contrasting Finite-Window & Asymptotic Collapse of `pairMass` and `forwardContrast`:**
   `pairMass` obeys the deterministic shifted-mode resolution bound
   `pairMass H W q σ w i j ≤ 8 * |shiftedResonantSubsetPairs H q i j δ| + 12 * |F_q| ^ 2 / (w * δ)`,
   and almost surely under `pathPauliDisorderLaw`, eventually in `k`, there exists `W_sub > 0` such
   that for all `w ≥ W_sub`, all unitaries `W`, all `σ ∈ ℝ`, all `i, j`, and all contractive `L`
   vanishing on `U_H(σ)`, both `pairMass` and `forwardContrast` are `≤ 25 * B < B ^ 2 * (9 / 10) ^ D`.
3. **Full-Budget `s ≤ P` Wait Floor, Linear-Slack HHKL Exponential Wait, and Gaussian Short-Wait Tail:**
   Almost surely eventually, every `s ≤ P` satisfies `(1 / 80) / ‖H.val‖ ≤ firstVisit H σ s (1 / 10) - σ`,
   every `s ≤ P` with `2 * K * 2 ^ (5 * K.sqrt + 17) ≤ P - s` satisfies
   `(P - s) / (2 * K * 2 ^ (5 * K.sqrt + 17)) < firstVisit H σ s (1 / 10) - σ`, and eventually in `k`
   the full-budget short-wait probability `ℙ(∃ s ≤ P, firstVisit H σ s (1 / 10) - σ ≤ t)` is at most
   `2 * (12 * k + 27) * exp (-1 / (12800 * (12 * k + 27) ^ 2 * t ^ 2))`. -/
theorem resolvedContrast_unconditional_obstruction_and_pairMass_dichotomy :
    (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (M : ℝ), 0 ≤ M → ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let D : ℕ := 2 ^ K
      let B : ℝ := (D.choose (D / 2) : ℕ)
      let H := generator (pathPauliDisorderShell ω (k + 1))
      let E := H.2.isHermitian.eigenvalues
      ∀ (σ w : ℝ), (11 / 10 : ℝ) ^ D ≤ w →
        ∀ (C : TwoQubitCircuit K) (v : ℝ), v ∈ laboratoryDates H C.eval (1 / 10) →
          ∃ L : Reg K →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ L (unitaryEvolution H.val σ) = 0 ∧
            B ^ 2 * (94 / 100 : ℝ) ^ D ≤
              resolvedContrast (Finset.univ.powersetCard (D / 2))
                (coefficient H C.eval L σ) (frequency E) w ((9 / 10 : ℝ) ^ D) (D / 4) ∧
            M * B ^ 2 * (9 / 10 : ℝ) ^ D <
              resolvedContrast (Finset.univ.powersetCard (D / 2))
                (coefficient H C.eval L σ) (frequency E) w ((9 / 10 : ℝ) ^ D) (D / 4)) ∧
    ((∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (H : selfAdjoint (Matrix I I ℂ)) (W : unitary (Matrix I I ℂ)) (q : ℕ)
        (σ : ℝ) {w δ : ℝ}, 0 < w → 0 < δ → ∀ (i j : I),
        pairMass H W q σ w i j ≤
          8 * ((shiftedResonantSubsetPairs H q i j δ).card : ℝ) +
            12 * (((Finset.univ : Finset I).powersetCard q).card : ℝ) ^ 2 / (w * δ)) ∧
      (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k + 3
        let D : ℕ := 2 ^ K
        let B : ℝ := (D.choose (D / 2) : ℕ)
        let H := generator (pathPauliDisorderShell ω (k + 1))
        let E := H.2.isHermitian.eigenvalues
        25 * B < B ^ 2 * (9 / 10 : ℝ) ^ D ∧
        ∃ W_sub : ℝ, 0 < W_sub ∧ ∀ {w : ℝ}, W_sub ≤ w →
          ∀ (W : unitary (Reg K)) (σ : ℝ) (i j : Fin K → Bool),
            pairMass H W (D / 2) σ w i j ≤ 25 * B ∧
            ∀ (L : Reg K →L[ℂ] ℂ), ‖L‖ ≤ 1 → L (unitaryEvolution H.val σ) = 0 →
              forwardContrast (coefficient H W L σ (q := D / 2)) (frequency E) w ≤ 25 * B)) ∧
    ((∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k + 3
        let P := nearHilbertContinuousCircuitBudget K
        let H := generator (pathPauliDisorderShell ω (k + 1))
        let σ := prefixCrossing k ω
        (∀ s ≤ P, (1 / 80 : ℝ) ≤ (firstVisit H σ s (1 / 10) - σ) * ‖H.val‖) ∧
        (∀ s ≤ P, 2 * (K : ℝ) * (2 : ℝ) ^ (5 * K.sqrt + 17) ≤ ((P - s : ℕ) : ℝ) →
          ((P - s : ℕ) : ℝ) / (2 * (K : ℝ) * (2 : ℝ) ^ (5 * K.sqrt + 17)) <
            firstVisit H σ s (1 / 10) - σ)) ∧
      (∀ᶠ k : ℕ in atTop, ∀ {t : ℝ}, 0 < t →
        let K := k + 3
        let P := nearHilbertContinuousCircuitBudget K
        pathPauliDisorderLaw.real
          {ω | ∃ s ≤ P,
            firstVisit (generator (pathPauliDisorderShell ω (k + 1)))
              (prefixCrossing k ω) s (1 / 10) - prefixCrossing k ω ≤ t} ≤
          2 * ((12 * k + 27 : ℕ) : ℝ) *
            Real.exp (-1 / (12800 * ((12 * k + 27 : ℕ) : ℝ) ^ 2 * t ^ 2)))) := by
  refine ⟨?_, ⟨by intro I _ _ _ H W q σ w δ hw hδ i j; exact pairMass_shifted_resolution_le H W q σ hw hδ i j, ?_⟩,
    ⟨?_, ?_⟩⟩
  · -- Part 1: Unconditional `(94 / 100) ^ D` floor on `resolvedContrast`
    obtain ⟨C_norm, hC_pos, hω_norm⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
    filter_upwards [hω_norm, rk3_summable_crossing_onset_and_choi_regime_separation.2.2] with
      ω hnorm hrk3
    intro M hM
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hnorm, hrk3,
      eventually_ge_atTop 4, asymptotic_resolved_vs_pairMass_growth C_norm M hC_pos hM] with
      k hk_norm hk_rk3 hk4 ⟨_, hMB_lt, hk_asymp⟩
    intro K D B H E σ w hw C v hfit
    have hH_le : ‖H.val‖ ≤ C_norm * (K : ℝ) := hk_norm
    have hη_pos : 0 < ((K : ℝ)⁻¹ ^ 2) := by positivity
    obtain ⟨i₀, i₁, i₂, h01, h02, h12, hg_ge⟩ := rk3_spectral_spread_lower k hη_pos hk_rk3.1
    have hH_eq : (⟨pathHamiltonian
        (WithLp.toLp 2 (fun l => prefixPoint k ω ((pathCoeffEquiv (k + 1)).symm l))),
        isSelfAdjoint_pathHamiltonian _⟩ : selfAdjoint (Reg K)) = H := by
      apply Subtype.ext
      change pathHamiltonian
        (WithLp.toLp 2 (fun l => prefixPoint k ω ((pathCoeffEquiv (k + 1)).symm l))) =
        pathHamiltonian (pathPauliDisorderShell ω (k + 1))
      congr 1
      ext l
      simp [prefixPoint]
    rw [hH_eq] at hg_ge
    have hg_pos : 0 < E i₁ - E i₀ := (half_pos hη_pos).trans_le hg_ge
    obtain ⟨h16g, hη8, h94_le⟩ := hk_asymp (C_norm * (K : ℝ)) (E i₁ - E i₀)
      (by positivity) le_rfl hg_ge
    obtain ⟨L, hL_norm, hL_zero, hdet_floor⟩ :=
      resolvedContrast_threeLevel_deterministic_floor (by omega)
        H C.eval σ v w (C_norm * (K : ℝ)) hfit hH_le h01 h02 h12 hg_pos (h16g.trans hw) hη8
    have h94_rc : B ^ 2 * (94 / 100 : ℝ) ^ D ≤
        resolvedContrast (Finset.univ.powersetCard (D / 2))
          (coefficient H C.eval L σ) (frequency E) w ((9 / 10 : ℝ) ^ D) (D / 4) :=
      h94_le.trans hdet_floor
    exact ⟨L, hL_norm, hL_zero, h94_rc, hMB_lt.trans_le h94_rc⟩
  · -- Part 2b: Asymptotic collapse of `pairMass` and `forwardContrast`
    filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hmax
    filter_upwards [asymptotic_resolved_vs_pairMass_growth 1 0 zero_lt_one le_rfl] with
      k ⟨h25B_lt, _, _⟩
    intro K D B H E
    obtain ⟨W_sub, hW_pos, hW_spec⟩ := exists_subset_resolution_horizon H (hmax k) (D / 2)
    have hcard_B : (((Fintype.card (PhaseBoundary.Bits (k + 1 + 2))).choose (D / 2) : ℕ) : ℝ) = B := by
      simp [PhaseBoundary.Bits, B, D, K]
    refine ⟨h25B_lt, W_sub, hW_pos, fun {w} hw W σ i j => ?_⟩
    obtain ⟨hpm, hfc⟩ := hW_spec hw W σ i j
    rw [hcard_B] at hpm
    refine ⟨hpm, fun L hL hz => ?_⟩
    have hfcL := hfc L hL hz
    rwa [hcard_B] at hfcL
  · -- Part 3a: Full-budget `s ≤ P` Lipschitz floor + linear-in-`(P - s)` HHKL exponential wait
    filter_upwards [LocalPatches.gaussian_first_crossing_local_width,
      gaussian_path_spacetime_upper] with ω hcw hsp
    filter_upwards [hcw, (tendsto_add_atTop_nat 1).eventually hsp] with k hk_cw hk_sp
    intro K P H σ
    obtain ⟨σ', hσ'_gt, hσ'_dist, hσ'_prior, _⟩ := hk_cw
    -- Identify `σ'` with `Iterated.crossing H P 0 = prefixCrossing k ω`.
    have hσ'_pos : 0 < σ' := (show (0 : ℝ) ≤ localCrossingWidth K by
      unfold localCrossingWidth; positivity).trans_lt hσ'_gt
    have hσ'_eq_iter : σ' = Iterated.crossing H P 0 := by
      apply le_antisymm
      · by_contra! hlt
        have hmem : Iterated.crossing H P 0 ∈ {t : ℝ | 0 ≤ t ∧ 9 / 80 ≤ orbitCircuitDistance H P t} := by
          have hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ 9 / 80 ≤ orbitCircuitDistance H P t} :=
            (isClosed_le continuous_const continuous_id).inter
              (isClosed_le continuous_const (orbitCircuitDistance_lipschitz H P).continuous)
          exact hclosed.csInf_mem ⟨σ', hσ'_pos.le, hσ'_dist.ge⟩ ⟨0, fun _ ht => ht.1⟩
        exact (hσ'_prior _ ⟨hmem.1, hlt⟩).not_ge hmem.2
      · exact csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨hσ'_pos.le, hσ'_dist.ge⟩
    have hσ_eq : σ' = σ := hσ'_eq_iter.trans (iterated_crossing_zero_eq_prefixCrossing ω k)
    rw [hσ_eq] at hσ'_dist
    have hlip_all : ∀ s ≤ P, (1 / 80 : ℝ) ≤ (firstVisit H σ s (1 / 10) - σ) * ‖H.val‖ := by
      intro s hs
      let v := firstVisit H σ s (1 / 10)
      have hv := (firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)).1
      obtain ⟨z, hz, C, hC, hfit⟩ := hv.2
      have hsep : 9 / 80 ≤ ‖unitaryEvolution H.val σ - z • C.eval.val‖ := by
        rw [← hσ'_dist]
        exact (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp ⟨z, hz, C, hC.trans hs, le_rfl⟩
      have hstep := norm_unitaryEvolution_time_sub_le H.2 v σ
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1), mul_comm] at hstep
      have htri := norm_sub_le_norm_sub_add_norm_sub (unitaryEvolution H.val σ)
        (unitaryEvolution H.val v) (z • C.eval.val)
      rw [norm_sub_rev (unitaryEvolution H.val σ) (unitaryEvolution H.val v)] at htri
      linarith only [hsep, hfit, hstep, htri]
    refine ⟨hlip_all, fun s hs hslack => ?_⟩
    let v := firstVisit H σ s (1 / 10)
    have hv := (firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)).1
    by_contra! hnear
    let F_pow : ℝ := (2 : ℝ) ^ (5 * K.sqrt + 17)
    have hF_pos : 0 < F_pow := by dsimp only [F_pow]; positivity
    have hF_ge1 : 1 ≤ F_pow := one_le_pow₀ (by norm_num)
    have hK_pos : 0 < (K : ℝ) := by dsimp only [K]; positivity
    have h2KF_pos : 0 < 2 * (K : ℝ) * F_pow := mul_pos (mul_pos two_pos hK_pos) hF_pos
    have h1_le_half : 1 ≤ ((P - s : ℕ) : ℝ) / (2 * (K : ℝ) * F_pow) :=
      (one_le_div h2KF_pos).mpr hslack
    have h1_add_le : 1 + (v - σ) ≤ ((P - s : ℕ) : ℝ) / ((K : ℝ) * F_pow) := by
      have hsum : 1 + (v - σ) ≤ 2 * (((P - s : ℕ) : ℝ) / (2 * (K : ℝ) * F_pow)) := by
        linarith only [h1_le_half, hnear]
      refine hsum.trans_eq ?_
      field_simp [hK_pos.ne', hF_pos.ne']
    have hKF_le : (K : ℝ) * (1 + (v - σ)) * F_pow ≤ ((P - s : ℕ) : ℝ) := by
      have hm := (le_div_iff₀ (mul_pos hK_pos hF_pos)).mp h1_add_le
      linarith only [hm, show (1 + (v - σ)) * ((K : ℝ) * F_pow) =
        (K : ℝ) * (1 + (v - σ)) * F_pow by ring]
    have hP_le_2K : ((P - s : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
      have h1 : P - s ≤ 2 ^ K := (Nat.sub_le P s).trans (Nat.div_le_self _ _)
      exact_mod_cast h1
    have hvol : (K : ℝ) * (1 + |σ - v|) ≤ (2 : ℝ) ^ K := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      calc (K : ℝ) * (1 + (v - σ))
          ≤ (K : ℝ) * (1 + (v - σ)) * F_pow :=
            le_mul_of_one_le_right
              (mul_nonneg hK_pos.le (add_nonneg zero_le_one (sub_nonneg.mpr hv.1))) hF_ge1
        _ ≤ ((P - s : ℕ) : ℝ) := hKF_le
        _ ≤ (2 : ℝ) ^ K := hP_le_2K
    obtain ⟨j, hj_approx, hj_cost⟩ := hk_sp (σ - v) K hvol
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.1)] at hj_cost
    have hj_le_Ps : j ≤ P - s := by
      exact_mod_cast hj_cost.trans hKF_le
    have hsep_P : ProjectiveCircuitSeparated K (1 / 10 + 1 / 100) P (unitaryEvolution H.val σ) := by
      intro z hz C hC
      by_contra! he
      have hd : orbitCircuitDistance H P σ ≤ 1 / 10 + 1 / 100 :=
        (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mp ⟨z, hz, C, hC, he⟩
      linarith only [hσ'_dist, hd]
    have hback := projectiveCircuitSeparated_unitaryEvolution_backward_cone H
      (show j ≤ P by omega) hsep_P hj_approx le_rfl
    rw [show σ - (σ - v) = v by ring] at hback
    obtain ⟨z, hz, C, hC, herr⟩ := hv.2
    exact (hback z hz C (hC.trans (by omega))).not_ge herr
  · -- Part 3b: Full-budget `0 ≤ s ≤ P` Gaussian short-wait tail
    have hN_ent := (tendsto_add_atTop_nat 3).eventually
      eventually_nearHilbertContinuousCircuitEntropy_lt_projectiveBooleanCarrier
    filter_upwards [hN_ent, eventually_ge_atTop (128 * 128)] with k hent hk_large t ht
    let K := k + 3
    let P := nearHilbertContinuousCircuitBudget K
    let I_idx := PrefixIndex (k + 1)
    let μ := pathPauliDisorderLaw
    letI : IsProbabilityMeasure μ := by dsimp [μ, pathPauliDisorderLaw]; infer_instance
    let R_thr : ℝ := 1 / (80 * ((12 * k + 27 : ℕ) : ℝ) * t)
    have hR_pos : 0 < R_thr := by dsimp only [R_thr]; positivity
    let A_coord (i : I_idx) : Set PathPauliDisorder := {ω | R_thr ≤ |prefixPoint k ω i|}
    have hm_coord (i : I_idx) : μ.real (A_coord i) ≤ 2 * Real.exp (-R_thr ^ 2 / 2) := by
      have hmap := (measurePreserving_eval (fun _ : I_idx => gaussianReal 0 1) i).comp
        (gaussian_pauli_prefix_coordinates_law (k + 1))
      exact measureReal_abs_ge_le_of_standardGaussian hmap.measurable.aemeasurable hmap.map_eq hR_pos.le
    have hae_sub : {ω | ∃ s ≤ P,
        firstVisit (generator (pathPauliDisorderShell ω (k + 1)))
          (prefixCrossing k ω) s (1 / 10) - prefixCrossing k ω ≤ t} ≤ᶠ[ae μ]
        ⋃ i : I_idx, A_coord i := by
      filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec
      rintro ⟨s, hs, hwait_le⟩
      by_contra hnot_union
      have hcap (i : I_idx) : |prefixPoint k ω i| ≤ R_thr :=
        le_of_lt (lt_of_not_ge fun hi => hnot_union (mem_iUnion.mpr ⟨i, hi⟩))
      let u := pathPauliDisorderShell ω (k + 1)
      let H := generator u
      let T_inc := travelProduct K / R_thr
      have hT_pos : 0 ≤ T_inc := by dsimp only [T_inc, travelProduct, localCrossingWidth]; positivity
      have hgen : numberedGenerator (k + 1) (prefixPoint k ω) = H.val := numberedGenerator_shell u
      have hd (j_b) (t') : pathGateDistance (k + 1) j_b (prefixPoint k ω) t' =
          orbitCircuitDistance H j_b t' := by
        unfold pathGateDistance orbitCircuitDistance; rw [hgen]
      have hinc (t' : ℝ) (ht' : |t'| ≤ T_inc) : HasProjectiveCircuitApproximation K (1 / 100 : ℝ)
          (P / 2) (unitaryEvolution H.val t') := by
        apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
        apply (hd _ _).symm.trans_le
        apply capped_increment (prefixPoint k ω) t' (Nat.le_sqrt.mpr (by omega))
          hR_pos hcap
        exact (mul_comm R_thr _).trans_le ((le_div_iff₀ hR_pos).mp ht')
      let d_dim := 2 ^ K - 1
      let e_cfg : (Fin K → Bool) ≃ Fin (d_dim + 1) := (Fintype.equivFin _).trans
        (finCongr (by
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          have hpos : 0 < (2 : ℕ) ^ K := by positivity
          dsimp only [d_dim]; omega))
      obtain ⟨σ_w, hσ_w, he_w, hprior_w, _, _⟩ := first_circuit_threshold_of_increment e_cfg H
        ((hspec k).comp_equiv e_cfg.symm) hent T_inc hT_pos (by omega : 2 * (P / 2) ≤ P) hinc
      have hor := crossingOrigin_eq_of_first (hT_pos.trans hσ_w.le) ((hd _ σ_w).trans he_w)
        (fun v' hv' => (hd _ v').trans_lt (hprior_w v' hv'))
      have hσ_eq : σ_w = prefixCrossing k ω := hor.symm
      rw [hσ_eq] at he_w
      -- Now use `1 / 80 ≤ (firstVisit - σ) * ‖H.val‖`!
      let σ := prefixCrossing k ω
      let v := firstVisit H σ s (1 / 10)
      have hv := (firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)).1
      obtain ⟨z, hz, C, hC, hfit⟩ := hv.2
      have hsep : 9 / 80 ≤ ‖unitaryEvolution H.val σ - z • C.eval.val‖ := by
        rw [← he_w]
        exact (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp ⟨z, hz, C, hC.trans hs, le_rfl⟩
      have hstep := norm_unitaryEvolution_time_sub_le H.2 v σ
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1), mul_comm] at hstep
      have htri := norm_sub_le_norm_sub_add_norm_sub (unitaryEvolution H.val σ)
        (unitaryEvolution H.val v) (z • C.eval.val)
      rw [norm_sub_rev (unitaryEvolution H.val σ) (unitaryEvolution H.val v)] at htri
      have h180 : (1 / 80 : ℝ) ≤ (v - σ) * ‖H.val‖ := by linarith only [hsep, hfit, hstep, htri]
      have hlt_cap (i : I_idx) : |prefixPoint k ω i| < R_thr :=
        lt_of_not_ge fun hi => hnot_union (mem_iUnion.mpr ⟨i, hi⟩)
      have hH_lt : ‖H.val‖ < ((12 * k + 27 : ℕ) : ℝ) * R_thr := by
        rw [← hgen, numberedGenerator]
        refine (norm_sum_le _ _).trans_lt ?_
        have hterm_lt (l : PathLabel (k + 1)) :
            ‖(prefixPoint k ω ((pathCoeffEquiv (k + 1)).symm l) : ℂ) •
              finitePauliMatrix (pathWord l)‖ < R_thr := by
          rw [norm_smul, norm_finitePauliMatrix, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hlt_cap _
        have hne_pl : (Finset.univ : Finset (PathLabel (k + 1))).Nonempty := Finset.univ_nonempty
        refine (Finset.sum_lt_sum_of_nonempty hne_pl fun l _ => hterm_lt l).trans_eq ?_
        have hcard_pl : Fintype.card (PathLabel (k + 1)) = 12 * k + 27 := by
          rw [← Fintype.card_congr (pathCoeffEquiv (k + 1)), card_prefixIndex (k + 1)]
          omega
        simp [hcard_pl]
      have hprod_lt : (v - σ) * ‖H.val‖ < 1 / 80 := by
        have h1 : (v - σ) * ‖H.val‖ ≤ t * ‖H.val‖ :=
          mul_le_mul_of_nonneg_right hwait_le (norm_nonneg _)
        have h2 : t * ‖H.val‖ < t * (((12 * k + 27 : ℕ) : ℝ) * R_thr) :=
          mul_lt_mul_of_pos_left hH_lt ht
        have h3 : t * (((12 * k + 27 : ℕ) : ℝ) * R_thr) = 1 / 80 := by
          dsimp only [R_thr]
          have h12_ne : ((12 * k + 27 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ht.ne', h12_ne]
        linarith only [h1, h2, h3]
      exact hprod_lt.not_ge h180
    calc μ.real {ω | ∃ s ≤ P,
          firstVisit (generator (pathPauliDisorderShell ω (k + 1)))
            (prefixCrossing k ω) s (1 / 10) - prefixCrossing k ω ≤ t}
        ≤ μ.real (⋃ i : I_idx, A_coord i) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
      _ ≤ ∑ i : I_idx, μ.real (A_coord i) := measureReal_iUnion_fintype_le A_coord
      _ ≤ ∑ _i : I_idx, (2 * Real.exp (-R_thr ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ => hm_coord i
      _ = 2 * ((12 * k + 27 : ℕ) : ℝ) *
            Real.exp (-1 / (12800 * ((12 * k + 27 : ℕ) : ℝ) ^ 2 * t ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I_idx,
            card_prefixIndex (k + 1)]
          have h12_eq : 12 * (k + 1) + 15 = 12 * k + 27 := by omega
          have hexp_eq : -R_thr ^ 2 / 2 =
              -1 / (12800 * ((12 * k + 27 : ℕ) : ℝ) ^ 2 * t ^ 2) := by
            dsimp only [R_thr]
            have h12_ne : ((12 * k + 27 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [ht.ne', h12_ne]
            ring
          rw [h12_eq, hexp_eq]
          ring

#print axioms vandermonde_torus_majorant_sparsity_obstruction
#print axioms pauliTupleSlopePolynomial_integrality_degree_and_sublevel
#print axioms subfactorial_natFindFree_sparse_torus_threshold
#print axioms resolvedContrast_unconditional_obstruction_and_pairMass_dichotomy

end

end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
