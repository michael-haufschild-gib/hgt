import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.CentreOrbit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.PairedCatalogue

/-! # The original crossing filters the physical scalar winding catalogue -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open PrescribedTimes Set Real Filter MeasureTheory SharpOccupation

/-- Exclude cells whose reference evolution stays affordable before its decoded
horizon. Each remaining winding has a centre which attains one-tenth distance,
and the finite list still covers every actual return following the robust crossing. -/
theorem gaussian_filtered_winding_catalogues :
    ∃ F : (n T : ℕ) → Finset (Bits (n+2)→ℤ),
      (∀ n T, let p := Fintype.card (PrefixIndex n)
        (F n T).card ≤ 2^(n+2)*(T*(1024*(p+1)*(n+2+1))+1)*(2*(n+2)*(1024*(p+1)*(T+1))+1)^p) ∧
      (∀ n T, ∀ q∈F n T, ∃ y : PrefixIndex n→ℝ, ∃ s : ℝ, ∃ a : Bits (n+2),
        let J := prefixGenerator n y
        let E := J.2.isHermitian.eigenvalues
        (∃ ζ∈Icc (0:ℝ) (2*π*s), 1/10 ≤ orbitCircuitDistance J (nearHilbertContinuousCircuitBudget (n+2)) ζ) ∧
        (q=fun j => ⌊s*(E a-E j)+1/2⌋) ∧
        (n+1≤nearHilbertContinuousCircuitBudget (n+2) → ∀ u : PathShell n,
          (∀ l : PathLabel n, ¬IsDiagLabel l → u l=0) → ∀ δ : ℝ,
          (∀ i, |y i-u (pathCoeffEquiv n i)|≤δ) → 1/10 ≤ (2*π*s)*(Fintype.card (PrefixIndex n)*δ))) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
        let H : selfAdjoint (SharpOccupation.Register N) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let E := H.2.isHermitian.eigenvalues
        let P := nearHilbertContinuousCircuitBudget N
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          ∀ T : ℕ, ∀ t ≥ σ, t/(2*π) ≤ T → t∈SharpOccupation.visitSet H 0 (1/10) →
            ∀ a, ∃ q∈F (k+1) T, ∀ j, |t/(2*π)*(E a-E j)-q j| ≤ physicalArc (1/10) := by
  let keep (n : ℕ) (y : PrefixIndex n→ℝ) (s : ℝ) :=
    ∃ ζ∈Icc (0:ℝ) (2*π*s), 1/10 ≤ orbitCircuitDistance (prefixGenerator n y) (nearHilbertContinuousCircuitBudget (n+2)) ζ
  choose F hcard hmark hcover using fun n T => shell_catalogue n (n+2) T (keep n)
  refine ⟨F,hcard,fun n T q hq => ?_,?_⟩
  · obtain ⟨y,s,a,hm,hq'⟩ := hmark n T q hq
    obtain ⟨ζ,hζ,he⟩ := hm
    exact ⟨y,s,a,⟨ζ,hζ,he⟩,hq',fun hP u hu _ hnear => crossed_diagonal_tube n y _ hP hζ he u hu hnear⟩
  obtain ⟨_,hc⟩ := IncrementClocks.gaussian_path_first_crossing_near_dimension_wait
  obtain ⟨_,B,_,_,hmass⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨m,hm⟩ := exists_nat_gt B
  filter_upwards [hc,hmass] with ω hω hx
  filter_upwards [hω,(tendsto_add_atTop_nat 1).eventually hx,eventually_ge_atTop m] with k hk hk' hkm
  intro N H E P
  let u := pathPauliDisorderShell ω (k+1)
  let x := fun i => u (pathCoeffEquiv (k+1) i)
  have hH : prefixGenerator (k+1) x=H := Subtype.ext (numberedGenerator_shell u)
  have hBN : B ≤ (N:ℝ) := hm.le.trans (by exact_mod_cast (by dsimp only [N]; omega : m ≤ N))
  have hB' := mul_le_mul_of_nonneg_right hBN (Nat.cast_nonneg N)
  have hu : ‖u‖ ≤ (N:ℝ) := by nlinarith only [hk'.2,hB',norm_nonneg u,Nat.cast_nonneg (α:=ℝ) N]
  have hbound (l) : |u l| ≤ (N:ℝ) := (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u l : |u l| ≤ ‖u‖).trans hu
  obtain ⟨σ,hσ,_,he,hpre,_,_⟩ := hk
  have hσ' : 0<σ := (zero_lt_one.trans_le (one_le_pow₀ (by norm_num) : 1 ≤ IncrementClocks.crossingWidth N)).trans hσ
  refine ⟨σ,hσ',he,hpre,?_⟩
  intro T t ht hT hf a
  apply hcover (k+1) T u hbound t ⟨div_nonneg (hσ'.le.trans ht) two_pi_pos.le,hT⟩ _ hf a
  intro y s hs hst hs' hy
  obtain ⟨ζ,hζ,hd⟩ := prefix_shadow (k+1) N T x y (fun i => hbound _) hT ⟨hσ'.le,ht⟩ hs hst hs' hy
  rw [hH] at hd
  exact ⟨ζ,hζ,centre_reaches H (prefixGenerator (k+1) y) P he hd⟩

#print axioms gaussian_filtered_winding_catalogues
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
