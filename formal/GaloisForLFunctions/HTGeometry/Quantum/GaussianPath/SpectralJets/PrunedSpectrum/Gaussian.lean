import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Probability
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.PhaseClock

/-! # Simultaneous detuning on nearly all physical energy levels -/

open MeasureTheory Filter Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open IsospectralFrames

private theorem typical_box :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∀ i,
      |sample k ω i| ≤ (((2^(k+3):ℕ):ℝ)^2) := by
  obtain ⟨_,b,_,_,hμ⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨m,hm⟩ := exists_nat_gt (12+b)
  filter_upwards [hμ] with ω hω
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hω,eventually_ge_atTop m] with k hk hkm
  intro i
  let u := pathPauliDisorderShell ω (k+1)
  have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun l => |u l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (pathCoeffEquiv (k+1) i))
  have h₂ := path_pauli_coefficient_mass_le u b hk.2
  have hn : 12+b ≤ ((k+3:ℕ):ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ k+3 by omega))
  have h₃ : (12+b)*((k+3:ℕ):ℝ) ≤ ((k+3:ℕ):ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
  exact (h₁.trans (h₂.trans h₃)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr Nat.lt_two_pow_self.le) _)

private theorem sorted_separation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Separated (k+3) (2^(k+3)) (levels (k+3) (sample k ω)) := by
  let F k := if 4 ≤ k+3 then sample k ⁻¹' bad (k+3) else ∅
  have hp (k : ℕ) : pathPauliDisorderLaw (F k) ≤ (1/2:ℝ≥0∞)^k := by
    by_cases hk : 4 ≤ k+3
    · rw [show F k = sample k ⁻¹' bad (k+3) by simp only [F,if_pos hk]]
      have hm := gaussian_pauli_prefix_coordinates_law (k+1)
      apply (Measure.le_map_apply hm.measurable.aemeasurable (bad (k+3))).trans
      rw [hm.map_eq]
      apply (bad_mass _ hk).trans
      have hd : 0 < ((2^(k+3):ℕ):ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h : (((2^(k+3):ℕ):ℝ))⁻¹ + (((2^(k+3):ℕ):ℝ))⁻¹ ≤ (1/2:ℝ)^k := by
        rw [←two_mul,←div_eq_mul_inv,one_div,inv_pow,div_le_iff₀ hd,Nat.cast_pow,
          Nat.cast_ofNat,pow_add,←mul_assoc,inv_mul_cancel₀ (by positivity)]
        norm_num
      apply (ENNReal.ofReal_le_ofReal h).trans_eq
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    · simp only [F,if_neg hk,measure_empty]
      exact bot_le
  have hev : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ F k := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hp)
    simp only [one_div,ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [hev,typical_box,simple_prefix] with ω hw hb hs
  filter_upwards [hw,hb,eventually_ge_atTop 1] with k hk hbox hk1
  by_contra h
  apply hk
  rw [show F k = sample k ⁻¹' bad (k+3) by simp only [F,if_pos (show 4 ≤ k+3 by omega)]]
  exact ⟨hbox,hs k,h⟩

theorem Separated.relabel {I J : Type} [Fintype I] [Fintype J] {K D : ℕ}
    {E : I → ℝ} (h : Separated K D E) (e : J ≃ I) :
    Separated K D (E ∘ e) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S.map e.symm.toEmbedding,by simpa,?_⟩
  intro m hm hz hb ht
  let q := m ∘ e.symm
  have hn : q ≠ 0 := by
    intro hq
    apply hm
    funext i
    simpa only [q,Function.comp_apply,e.symm_apply_apply,Pi.zero_apply] using congrFun hq (e i)
  have hq (j) (hj : j ∈ S) : q j = 0 :=
    hz _ (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  have hh := hs q hn hq ((Equiv.sum_comp e.symm m).trans hb) (fun j => ht (e.symm j))
  rw [←Equiv.sum_comp e (fun i => (q i:ℝ)*E i)] at hh
  simpa only [q,Function.comp_apply,e.symm_apply_apply] using hh

/-- On all large prefixes of a single frozen chain, every balanced
nonzero integer combination of height ≤ D^K avoiding a common set of
at most D/(4K) levels is at least 2^(-1088 K³ D) in absolute value. -/
theorem gaussian_separation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let E := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian.eigenvalues
      Separated (k+3) (2^(k+3)) E := by
  filter_upwards [sorted_separation,gaussian_path_all_prefixes_maximally_projective] with ω hw hs
  filter_upwards [hw] with k hk
  obtain ⟨p,hp⟩ := physical_sorted_order k ω (hs k).injective
  intro E
  rw [show E = levels (k+3) (sample k ω) ∘ p from funext hp]
  exact hk.relabel p

#print axioms gaussian_separation
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
