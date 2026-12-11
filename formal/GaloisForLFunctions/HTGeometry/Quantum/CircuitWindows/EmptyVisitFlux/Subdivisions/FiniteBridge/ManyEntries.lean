import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.SignWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.ExactMidpoint

/-! # Distinct scalar returns with long midpoint excursions by a finite deadline -/

open Filter Set MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnExcursions ReturnSpacing.PhysicalComponents
noncomputable section

/-- Every interval of length 1+2G contains at least half of 2^(D−1)
distinct scalar entry dates whose shifted midpoint windows lie entirely
inside return excursions, simultaneously at every budget up to P. -/
theorem gaussian_many_scalar_entry_excursions :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let G := (2:ℝ)^(D^q)
      let R := (2:ℝ)^(14*(D/64))
      let P := nearHilbertContinuousCircuitBudget K
      ∀ a b : ℝ, ∃ S : Finset ℝ, 2^(D-1) ≤ 2*S.card ∧
        2^(15*(D/64))*(2^(D-1)-S.card) ≤ 2^(D-1) ∧ ∀ t ∈ S,
        t ∈ Icc a (a+1+2*G) ∧ Entry (visitSet H 0 (1/10)) t ∧
        IsExcursionWindow H P (t/2+b-R) (2*R) G := by
  classical
  obtain ⟨q₁,hentries⟩ := gaussian_sign_at_scalar_entry
  obtain ⟨q₂,hdeadline⟩ := gaussian_full_budget_robust_windows
  refine ⟨max q₁ q₂,?_⟩
  filter_upwards [hentries,hdeadline,gaussian_midpoint_window_radius] with ω he hd hr
  filter_upwards [he,hd,hr,eventually_ge_atTop 64] with k heK hdK hrK hk
  intro K D H G R P a b
  have hD : 0 < D := Nat.two_pow_pos K
  have hg (j : ℕ) (hj : j ≤ max q₁ q₂) : (2:ℝ)^(D^j) ≤ G :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hD hj)
  have hvisit (c : ℝ) : ∃ t ∈ Icc c (c+G), HasProjectiveCircuitApproximation K
      (1/10) 0 (unitaryEvolution H.val t) := by
    obtain ⟨t,ht,hfit⟩ := hdK.1 c
    exact ⟨t,⟨ht.1,ht.2.trans (add_le_add le_rfl (hg _ (le_max_right ..)))⟩,hfit⟩
  obtain ⟨e,hreach⟩ := heK
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨X,hsize,hmiss,hwin⟩ := many_sign_excursion_windows (by dsimp only [K]; omega : 64≤K)
    H e V hR hrK b hvisit
  have reach (x : Fin (D-1) → Bool) : ∃ t : ℝ, t ∈ Icc a (a+1+2*(2:ℝ)^(D^q₁)) ∧
      Entry (visitSet H 0 (1/10)) t ∧ ∃ z : ℂ, ‖z‖=1 ∧
        ‖unitaryEvolution H.val (t/2)-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/12 := by
    obtain ⟨t,_,ht,hentry,_,_,hs⟩ := hreach a x
    exact ⟨t,ht,hentry,hs⟩
  choose t ht hent z hz hclose using reach
  have hinj : Set.InjOn t (↑X : Set (Fin (D-1) → Bool)) := by
    intro x _ y _ hxy
    have hy := hclose y
    rw [←hxy] at hy
    exact same_sign_of_common_midpoint e V _ x y (z x) (z y) (hz x) (hz y)
      ((hclose x).trans (by norm_num)) (hy.trans (by norm_num))
  refine ⟨X.image t,?_,?_,?_⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · rwa [Finset.card_image_of_injOn hinj]
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨⟨(ht x).1,(ht x).2.trans ?_⟩,hent x,
      hwin x hx _ _ (hz x) ((hclose x).trans (by norm_num))⟩
    linarith only [hg _ (le_max_left q₁ q₂)]

#print axioms gaussian_many_scalar_entry_excursions
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
