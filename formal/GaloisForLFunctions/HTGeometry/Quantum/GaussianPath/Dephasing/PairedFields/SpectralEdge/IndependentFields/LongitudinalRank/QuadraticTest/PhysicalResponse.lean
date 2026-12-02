import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FrozenTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.SpectralTable

/-! # All-site longitudinal response after removing exponentially many levels -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
open FirstGate.ResponseWeights
noncomputable section

private theorem energy_bound {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (h : H.IsHermitian) (j : I) : |h.eigenvalues j|≤‖H‖ := by
  letI : Nonempty I := ⟨j⟩
  have he : ‖H‖=‖fun i => (h.eigenvalues i:ℂ)‖ := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal h]
    rw [l2_opNorm_unitary_conj_eq h.eigenvectorUnitary.2,Matrix.l2_opNorm_diagonal]
  rw [he]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_le_pi_norm (fun i => (h.eigenvalues i:ℂ)) j

/-- On one Gaussian draw all longitudinal fields retain a polynomial
mean absolute response after deleting any D/K¹⁷ energies and correcting
the scalar and clock by arbitrary complex multiples. -/
theorem gaussian_trimmed_field_response :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let u := pathPauliDisorderShell ω n
      let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
      ∀ (v : Fin (n+2)) (T : Finset (Fin (n+2)→Bool)), (T.card:ℝ)≤D/K^17 →
        ∀ b c : ℂ, D/K^17≤∑ j∈Tᶜ, ‖(localMean u (.inl (v,2)) j:ℂ)-b-c*(E j:ℂ)‖ := by
  obtain ⟨C,hC,hnorm⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  have htop : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  filter_upwards [frozen_site_tests,hnorm] with ω hw hω
  filter_upwards [hw,hω,htop.eventually (eventually_ge_atTop (24*C^4))] with n hn hH hlarge
  intro K D u E v T hT b c
  let h : Coeff n := fun i => u i
  let q : PathLabel n := .inl (v,2)
  let z := localMean u q
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have hD : 0<D := pow_pos (by norm_num) _
  have hR := mul_pos hC hK
  have he (j) : |(generator h).2.isHermitian.eigenvalues j|≤C*K :=
    (energy_bound (isSelfAdjoint_pathHamiltonian u).isHermitian j).trans hH
  have hh := physical_deletion_price h q (C*K) hR he T b.re c.re
  let L := ∑ j∈Tᶜ, ‖(z j:ℂ)-b-c*(E j:ℂ)‖
  have hreal : (∑ j∈Tᶜ, |z j-b.re-c.re*E j|)≤L := by
    apply sum_le_sum
    intro j _
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using Complex.abs_re_le_norm ((z j:ℂ)-b-c*(E j:ℂ))
  change |fieldTest h q|≤(C*K)^4*(18*(T.card:ℝ)+6*∑ j∈Tᶜ, |z j-b.re-c.re*E j|) at hh
  change D/K^17≤L
  by_contra! hlow
  have ht : 2*D/K^12 ≤ |fieldTest h q| := hn v
  have hupper := ht.trans (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num))
      (mul_le_mul_of_nonneg_left (hreal.trans hlow.le) (by norm_num))) (pow_nonneg hR.le 4)))
  have hsmall : (C*K)^4*(18*(D/K^17)+6*(D/K^17))=(D/K^12)*(24*C^4/K) := by
    field_simp [hK.ne']
    ring
  rw [hsmall] at hupper
  have hratio : 24*C^4/K≤1 := (div_le_one hK).mpr hlarge
  have habs := hupper.trans ((mul_le_mul_of_nonneg_left hratio (div_nonneg hD.le (pow_nonneg hK.le 12))).trans_eq (mul_one _))
  have hp : 0<D/K^12 := div_pos hD (pow_pos hK 12)
  rw [mul_div_assoc,two_mul] at habs
  exact (lt_add_of_pos_left _ hp).not_ge habs

/-- Every scalar and clock fit misses more than D/K¹⁷ eigenlevels by
at least 1/(2K¹⁷), simultaneously for all longitudinal fields. -/
theorem gaussian_many_detecting_levels :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let u := pathPauliDisorderShell ω n
      let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
      ∀ (v : Fin (n+2)) (b c : ℂ), D/K^17 <
        ((univ.filter fun j => 1/(2*K^17) ≤
          ‖(localMean u (.inl (v,2)) j:ℂ)-b-c*(E j:ℂ)‖).card:ℝ) := by
  classical
  filter_upwards [gaussian_trimmed_field_response] with ω hω
  filter_upwards [hω] with n hn
  intro K D u E v b c
  let f (j : Fin (n+2)→Bool) := ‖(localMean u (.inl (v,2)) j:ℂ)-b-c*(E j:ℂ)‖
  let T := univ.filter fun j => 1/(2*K^17)≤f j
  change D/K^17<(T.card:ℝ)
  by_contra! hT
  have hh : D/K^17 ≤ ∑ j∈Tᶜ, f j := hn v T hT b c
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have hD : 0<D := pow_pos (by norm_num) _
  have hc : (Tᶜ.card:ℝ)≤D := by
    have h := Tᶜ.card_le_univ
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
    dsimp only [D]
    exact_mod_cast h
  have bound (j) (hj : j∈Tᶜ) : f j≤1/(2*K^17) :=
    (lt_of_not_ge fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩)).le
  have hs := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at hs
  have he := hh.trans (hs.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
  have hr : D*(1/(2*K^17)) < D/K^17 := by
    rw [mul_one_div]
    exact div_lt_div_of_pos_left hD (pow_pos hK _) (by linarith only [pow_pos hK 17])
  exact hr.not_ge he

#print axioms gaussian_trimmed_field_response
#print axioms gaussian_many_detecting_levels
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
