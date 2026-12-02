import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.PhysicalResponse
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.Forecasts.PhysicalWindows

/-! # Width of the physical spectrum after deleting a small set of levels -/

open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ReturnExcursions.SpectralShape
open private energy_bound from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.PhysicalResponse
noncomputable section

/-- After deleting D/K¹⁷ energies, every surviving energy still has
another survivor at distance at least one. -/
theorem gaussian_trimmed_width :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let u := pathPauliDisorderShell ω n
      let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
      ∀ T : Finset (Fin (n+2)→Bool), (T.card:ℝ)≤D/K^17 →
        Tᶜ.Nonempty ∧ ∀ j, ∃ i∈Tᶜ, 1≤|E i-E j| := by
  classical
  obtain ⟨C,hC,hnorm⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  have htop : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  filter_upwards [regular_shells,hnorm] with ω hvar hω
  filter_upwards [hvar,hω,htop.eventually (eventually_ge_atTop (4*C^2+3))] with n hv hH hl
  intro K D u E T hT
  have hK : 2<K := by linarith only [hl,sq_nonneg C]
  have hK₀ : 0<K := (by norm_num : (0:ℝ)<2).trans hK
  have hK₁ : 1≤K := by linarith only [hK]
  have hD : 0<D := pow_pos (by norm_num) _
  have hcard : (Fintype.card (Fin (n+2)→Bool):ℝ)=D := by simp [D]
  have hfrac : D/K^17<D := div_lt_self hD (one_lt_pow₀ (by linarith only [hK]) (by decide))
  have hcap : (T.card:ℝ)*(2*(C*K))^2≤D := by
    apply (mul_le_mul_of_nonneg_right hT (sq_nonneg _)).trans
    have hs : 4*C^2≤K^15 := (by linarith only [hl] : 4*C^2≤K).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hK₁ (by decide : 1≤15))
    calc
      D/K^17*(2*(C*K))^2 = D*(4*C^2/K^15) := by field_simp [hK₀.ne']; ring
      _ ≤ D := (mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hK₀ 15)).mpr hs) hD.le).trans_eq (mul_one _)
  constructor
  · by_contra! he
    have he' : T=univ := (Finset.compl_eq_empty_iff T).mp he
    rw [he',card_univ,hcard] at hT
    exact hfrac.not_ge hT
  intro j
  by_contra! hlow
  obtain ⟨he,h₂⟩ := FluxOccupation.path_spectral_moments u
  change (∑ i, E i)=0 at he
  change (∑ i, E i^2)=((2^(n+2):ℕ):ℝ)*(∑ i, u i^2) at h₂
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h₂
  have hv' : K≤∑ i, u i^2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq] using hv.1
  have hsum : D*K≤∑ i, (E i-E j)^2 := by
    simp_rw [show ∀ i, (E i-E j)^2=E i^2-E i*(2*E j)+E j^2 from fun i => by ring,
      sum_add_distrib,sum_sub_distrib,←sum_mul,he,zero_mul,sub_zero,sum_const,card_univ,nsmul_eq_mul,hcard]
    exact (mul_le_mul_of_nonneg_left hv' hD.le).trans (h₂ ▸ le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _)))
  have heBound (i) := (energy_bound (isSelfAdjoint_pathHamiltonian u).isHermitian i).trans hH
  have hbad (i) (_ : i∈T) : (E i-E j)^2≤(2*(C*K))^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans ((add_le_add (heBound i) (heBound j)).trans_eq (two_mul _).symm)) 2
  have hgood (i) (hi : i∈Tᶜ) : (E i-E j)^2≤1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hlow i hi).le
  have hb := sum_le_sum hbad
  have hg := sum_le_sum hgood
  simp only [sum_const,nsmul_eq_mul,mul_one] at hb hg
  have hc : (Tᶜ.card:ℝ)≤D := hcard ▸ (by exact_mod_cast Tᶜ.card_le_univ)
  rw [←sum_add_sum_compl T] at hsum
  exact (show D+D<D*K from (by rw [←mul_two]; exact mul_lt_mul_of_pos_left hK hD)).not_ge
    (hsum.trans (add_le_add (hb.trans hcap) (hg.trans hc)))

#print axioms gaussian_trimmed_width
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
