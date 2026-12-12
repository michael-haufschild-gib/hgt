import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Occupation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.Timeline

/-! # Explicit deadlines for the original excursion -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open ReturnExcursions.Iterated SharpOccupation

/-- Even in the worst position the initial cheap interval is contained
in the time charged to the affordable part of one record. -/
theorem crossing_deadline {K P : ℕ} (H : selfAdjoint (SharpOccupation.Register K))
    {W p : ℝ} (hw : 0 < W) (hp : p < 1)
    (h : ∀ u, volume.real (visitSet H P (9/80) ∩ Icc u (u+W)) ≤ p*W)
    (u : ℝ) :
    IsLeast {v : ℝ | u ≤ v ∧ 9/80 ≤ orbitCircuitDistance H P v} (crossing H P u) ∧
      crossing H P u - u ≤ p*W := by
  have hex : ∃ t ∈ Icc u (u+W), 9/80 ≤ orbitCircuitDistance H P t := by
    by_contra! hn
    have hsub : Icc u (u+W) ⊆ visitSet H P (9/80) :=
      fun t ht => (hasProjectiveCircuitApproximation_iff_infDist ..).mpr (hn t ht).le
    have hh := h u
    rw [inter_eq_right.mpr hsub,Real.volume_real_Icc_of_le (le_add_of_nonneg_right hw.le),
      add_sub_cancel_left] at hh
    exact (mul_lt_of_lt_one_left hw hp).not_ge hh
  obtain ⟨t,ht,he⟩ := hex
  let A := {v : ℝ | u ≤ v ∧ 9/80 ≤ orbitCircuitDistance H P v}
  have htA : t ∈ A := ⟨ht.1,he⟩
  have hclosed : IsClosed A := isClosed_Ici.inter
    (isClosed_le continuous_const (orbitCircuitDistance_lipschitz H P).continuous)
  have hl : IsLeast A (crossing H P u) :=
    ⟨hclosed.csInf_mem ⟨t,htA⟩ ⟨u,fun _ hv => hv.1⟩,fun _ hv => csInf_le ⟨u,fun _ hx => hx.1⟩ hv⟩
  have hsub : Ico u (crossing H P u) ⊆ visitSet H P (9/80) ∩ Icc u (u+W) := by
    intro v hv
    refine ⟨(hasProjectiveCircuitApproximation_iff_infDist ..).mpr ?_,hv.1,
      hv.2.le.trans ((hl.2 htA).trans ht.2)⟩
    exact (lt_of_not_ge (fun hv' => hv.2.not_ge (hl.2 ⟨hv.1,hv'⟩))).le
  have hh := (measureReal_mono hsub
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)).trans (h u)
  rw [Real.volume_real_Ico_of_le hl.1.1] at hh
  exact ⟨hl,hh⟩

theorem gaussian_crossing_deadline :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ P ≤ D/(32*(K+1)), ∀ u : ℝ,
        IsLeast {v : ℝ | u ≤ v ∧ 9/80 ≤ orbitCircuitDistance H P v} (crossing H P u) ∧
          crossing H P u - u ≤ (1/2:ℝ)^D * window K := by
  filter_upwards [gaussian_early_occupation] with ω hw
  filter_upwards [hw] with k hk
  intro K D H P hP u
  exact crossing_deadline H (window_pos K)
    (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.two_pow_pos K).ne')
    (fun a => hk P hP _ (by norm_num) a _ le_rfl) u

#print axioms gaussian_crossing_deadline
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
