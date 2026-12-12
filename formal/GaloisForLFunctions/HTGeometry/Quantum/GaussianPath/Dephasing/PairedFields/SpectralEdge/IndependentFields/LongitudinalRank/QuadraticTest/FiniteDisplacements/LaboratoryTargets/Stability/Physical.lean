import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability.Drift
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient

/-! # A simultaneous floor on the couplings along one infinite chain

Each new row is tested once at its own inverse-square scale. The
finitely many older rows also exceed the shrinking floor eventually. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
noncomputable section
open Set MeasureTheory Filter
open SpectralJets.MomentResponse.FiniteDates SpectralJets.MomentResponse.LinearSections.Retimed

private def coordinate (k i : ℕ) (d : PathPauliDirections) : PathLabel (k+1) :=
  match d with
  | .inl a => .inl (⟨min k i, by omega⟩,a)
  | .inr ab => .inr (⟨min k i, by omega⟩,ab)

private theorem coordinate_price {n : ℕ} (j : PathLabel n) {δ : ℝ} (hd : 0 ≤ δ) :
    (fieldLaw n).real {x | |x j| < δ} ≤ δ := by
  classical
  let A : Coeff n := fun l => if j=l then 1 else 0
  have he : A j=1 := if_pos rfl
  have h := affine_price A 0 j hd (by rw [he]; norm_num)
    (show δ ≤ δ*|A j| by rw [he,abs_one,mul_one])
  simpa only [A,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true,zero_add] using h

private theorem rows {C : ℝ} (hc : 0 ≤ C) (i : ℕ → ℕ) (d : PathPauliDirections) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      C/((k+3:ℕ):ℝ)^2 ≤ |ω (min k (i k),d)| := by
  let A k := {x : Coeff (k+1) | |x (coordinate k (i k) d)| < C/((k+3:ℕ):ℝ)^2}
  have hp : ∀ k, (fieldLaw (k+1)).real (A k) ≤ C*(1/((k+3:ℕ):ℝ)^2) := by
    intro k
    rw [←mul_div_assoc,mul_one]
    exact coordinate_price _ (by positivity)
  filter_upwards [prefix_exclusion A C (Eventually.of_forall hp)] with ω h
  filter_upwards [h] with k hk
  apply le_of_not_gt
  cases d <;> exact hk

theorem all_coefficients {C : ℝ} (hc : 0 ≤ C) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ j : PathLabel n,
      C/((n+2:ℕ):ℝ)^2 ≤ |pathPauliDisorderShell ω n j| := by
  have hp : 0 ≤ 4*C := by positivity
  filter_upwards [ae_all_iff.mpr (rows hp id),
    ae_all_iff.mpr (fun i : ℕ => ae_all_iff.mpr (rows hp (fun _ => i)))] with ω h h'
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_all.mpr h)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range M, ∀ d,
      4*C/((n+3:ℕ):ℝ)^2 ≤ |ω (min n i,d)| :=
    (eventually_all_finset _).mpr fun i _ => eventually_all.mpr (h' i)
  filter_upwards [hs,eventually_ge_atTop M] with n hn hm j
  have hrow (i : ℕ) (hi : i < n+2) (d : PathPauliDirections) :
      C/((n+2:ℕ):ℝ)^2 ≤ |ω (i,d)| := by
    have ha (k : ℕ) (hkn : k < n+2) : C/((n+2:ℕ):ℝ)^2 ≤ 4*C/((k+3:ℕ):ℝ)^2 := by
      have hb : ((k+3:ℕ):ℝ) ≤ 2*((n+2:ℕ):ℝ) := by exact_mod_cast (by omega : k+3 ≤ 2*(n+2))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) hc).trans_eq
        (by ring)
    by_cases hmi : M ≤ i
    · have hv := hM i hmi d
      simpa only [id,min_self] using (ha i hi).trans hv
    have hv := hn i (Finset.mem_range.mpr (by omega)) d
    rw [min_eq_right (by omega : i ≤ n)] at hv
    exact (ha n (by omega)).trans hv
  rcases j with ⟨i,a⟩ | ⟨i,ab⟩
  · exact hrow i i.isLt (.inl a)
  exact hrow i (by omega) (.inr ab)
end

/-! ## Sensitivity of the same circuit at every sufficiently late date

A single static displacement on any chosen site or bond separates
the new endpoint from every old fit, even allowing a fresh global
phase and a larger error. The origin and date may be selected
after seeing the whole unperturbed chain. -/

noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}
variable {n : ℕ}

def pulse (j : PathLabel n) (a : ℝ) : selfAdjoint (Mat (n+2)) :=
  ⟨a • finitePauliMatrix (pathWord j),
    (show IsSelfAdjoint (finitePauliMatrix (pathWord j)) from
      finitePauliMatrix_isHermitian _).smul (IsSelfAdjoint.all a)⟩

private theorem overlap (u : PathShell n) (j : PathLabel n) :
    avg (pathHamiltonian u * finitePauliMatrix (pathWord j)) = ((u j:ℝ):ℂ) := by
  classical
  rw [avg_eq,regTrace,pathHamiltonian_eq_sum,Matrix.sum_mul,Matrix.trace_sum,
    Finset.sum_eq_single j]
  · rw [Matrix.smul_mul,Matrix.trace_smul,trace_pauli_mul,if_pos rfl,Fintype.card_fin,
      smul_eq_mul,mul_div_cancel_right₀ _ (by positivity)]
  · intro i _ h
    rw [Matrix.smul_mul,Matrix.trace_smul,trace_pauli_mul,if_neg (pathWord_injective.ne h),
      smul_zero]
  exact fun h => (h (Finset.mem_univ _)).elim

private theorem signed (u : PathShell n) (j : PathLabel n) {a : ℝ} (ha : |a|=1) :
    ‖(pulse j a).val‖=1 ∧ ‖avg (pathHamiltonian u * (pulse j a).val)‖=|u j| := by
  have hs (M : Mat (n+2)) : avg (a • M) = a • avg M :=
    map_smul ((avg (N:=n+2)).restrictScalars ℝ) a M
  change ‖a • finitePauliMatrix (pathWord j)‖=1 ∧
    ‖avg (pathHamiltonian u * (a • finitePauliMatrix (pathWord j)))‖=_
  rw [norm_smul,Real.norm_eq_abs,ha,one_mul,norm_finitePauliMatrix,Matrix.mul_smul,hs,
    overlap,norm_smul,Real.norm_eq_abs,ha,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨rfl,rfl⟩

/-- Almost surely on one chain the same conclusion holds at all
t ≥ K⁸, for both signs of every one of the 12K−9 coefficients.
The displacement, of size at most K³/t, is common to every fit. -/
theorem gaussian_sensitivity :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K := n+2
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ j : PathLabel n, ∀ a : ℝ, |a|=1 →
      ∀ t ≥ (K:ℝ)^8, ∃ x ∈ Icc (0:ℝ) ((K:ℝ)^3/t),
        ∀ V : Mat K, ∀ z : ℂ, ‖z‖=1 → ‖unitaryEvolution H t-z • V‖ ≤ 1/10 →
        ∀ w : ℂ, ‖w‖=1 →
          3/20 < ‖unitaryEvolution (H+(x*a) • finitePauliMatrix (pathWord j)) t-w • V‖ := by
  obtain ⟨L,hL,h⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  let C := 1+L
  have hc : 1 ≤ C := le_add_of_nonneg_right hL.le
  have he : ∀ᶠ n : ℕ in atTop, ((n+2:ℕ):ℝ)^3 ≤ 2^(n+2) := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3
      (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [(tendsto_add_atTop_nat 2).eventually ht] with n hn
    exact ((div_lt_one (by positivity : (0:ℝ) < 2^(n+2))).mp hn).le
  filter_upwards [all_coefficients (C:=16*C) (by positivity),h] with ω hp hn
  filter_upwards [hp,hn,he] with n h₀ h₁ h₂ K H j a ha t ht
  let u := pathPauliDisorderShell ω n
  let J : selfAdjoint (Mat K) := ⟨H,isSelfAdjoint_pathHamiltonian u⟩
  have hz : avg H=0 := by rw [avg_eq,regTrace,trace_pathHamiltonian_zero,zero_div]
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (by unfold K; omega : 1 ≤ K)
  obtain ⟨hs,hr⟩ := signed u j ha
  obtain ⟨x,hx,hv⟩ := loses J (pulse j a) hz hs.le hc
    (h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)))
    ((h₀ j).trans_eq hr.symm) hk h₂ ht
  refine ⟨x,hx,?_⟩
  rw [mul_smul]
  exact hv
end

#print axioms all_coefficients
#print axioms gaussian_sensitivity
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
