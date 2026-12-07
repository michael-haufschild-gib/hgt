import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.ChainMoments
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPathCoefficientMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CubicMass

/-! # Expensive dates of the Gaussian chain at every time

On almost every infinite Gaussian sample the longitudinal fields have mean
square bounded below and the couplings have mean fourth power bounded
above, eventually in the length K of the prefix. The chain law then gives
deterministic constants c, ℓ, ε such that every window of length at least ℓ,
anywhere on the time axis, contains dates of measure at least c times its
length at which exp(-itH) has no circuit of cK gates at error ε. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
noncomputable section

/-- A fixed share of every window of fixed length carries an extensive gate
floor, with no bound on the position of the window. -/
theorem gaussian_expensive_share : ∃ c ℓ ε : ℝ, 0<c ∧ 0<ℓ ∧ 0<ε ∧
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, ℓ ≤ b-a → ∀ s : ℕ,
      (s:ℝ) ≤ c*(n+2:ℕ) →
        c*(b-a) ≤ volume.real ({t | ¬HasProjectiveCircuitApproximation (n+2) ε s
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ∩ Set.Icc a b) := by
  obtain ⟨a₀,_,ha₀,_,hmass⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨B,hB,hfour⟩ := LocalPatches.gaussian_power_mass 4
  obtain ⟨κ,hκdef⟩ : ∃ κ : ℝ, κ=min 1 ((a₀^2)^2/(296352*B)) := ⟨_,rfl⟩
  have hκ0 : 0<κ := by
    rw [hκdef]
    exact lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := by
    rw [hκdef]
    exact min_le_left _ _
  have hκ : κ*(296352*B) ≤ (a₀^2)^2 := by
    have h := min_le_right 1 ((a₀^2)^2/(296352*B))
    rw [←hκdef,le_div_iff₀ (by positivity)] at h
    exact h
  have hℓ : 0<4/√(2*a₀^2) := div_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨κ/96,4/√(2*a₀^2),√(κ/48),by positivity,hℓ,Real.sqrt_pos.mpr (by positivity),?_⟩
  filter_upwards [hmass,hfour] with ω hω hω4
  filter_upwards [hω,hω4] with n hn hn4
  intro a b hab s hs
  have hN : (0:ℝ)<((n+2:ℕ):ℝ) := by positivity
  -- mean square of the longitudinal fields from their mean absolute value
  have hlow : a₀^2*(n+2:ℕ) ≤ ∑ v : Fin (n+2), pathPauliDisorderShell ω n (.inl (v,2))^2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (Fin (n+2))))
      (f:=fun v => |pathPauliDisorderShell ω n (.inl (v,2))|)
    simp only [sq_abs,card_univ,Fintype.card_fin] at hcs
    have h1 : (a₀*(n+2:ℕ))^2 ≤ (∑ v : Fin (n+2), |pathPauliDisorderShell ω n (.inl (v,2))|)^2 :=
      pow_le_pow_left₀ (by positivity) hn.1 2
    have h2 : ((n+2:ℕ):ℝ)*(a₀^2*(n+2:ℕ)) ≤
        ((n+2:ℕ):ℝ)*∑ v : Fin (n+2), pathPauliDisorderShell ω n (.inl (v,2))^2 := by
      linarith only [h1.trans hcs]
    exact le_of_mul_le_mul_left h2 hN
  have hup : ∑ l : PathLabel n, pathPauliDisorderShell ω n l^4 ≤ B*(n+2:ℕ) := by
    refine le_trans (le_of_eq ?_) hn4
    exact sum_congr rfl fun l _ => (Even.pow_abs (by decide) _).symm
  have hθ : 12*(s:ℝ)+6*√(κ/48)^2*(n+2:ℕ) ≤ κ*(n+2:ℕ)/4 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith only [hs]
  have h := path_expensive_share (pathPauliDisorderShell ω n) (by positivity) hB hlow hup hκ1 hκ
    s hab hθ
  have hba : 0 ≤ b-a := hℓ.le.trans hab
  exact (mul_le_mul_of_nonneg_right (by linarith only [hκ0]) hba).trans h

#print axioms gaussian_expensive_share
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
