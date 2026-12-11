import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.MovingWindows.MarkedCount
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.PhysicalMarks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.EntryFlux

/-! # Rayleigh collision speeds on finite moving physical windows -/
open Set Filter MeasureTheory Real Finset
open scoped Classical Topology
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.MovingWindows
open SharpOccupation SpectralGapMass.Bulk
open private fast_pair_ratio from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.PhysicalMarks
noncomputable section

private theorem scaled_discrepancy {c R D L v : ℝ} (hD : 0<D) (hL : 0<L) (hv : 0<v)
    (h : |c-L*R| ≤ D^2) :
    |c/(D^2*(L*v))-R/(D^2*v)| ≤ 1/(L*v) := by
  have he : c/(D^2*(L*v))-R/(D^2*v)=(c-L*R)/(D^2*(L*v)) := by field_simp
  rw [he,abs_div,abs_of_pos (by positivity : 0<D^2*(L*v))]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by field_simp)

/-- On every frozen Gaussian path in a common full-measure set, any moving
window much longer than the inverse-root time has the bulk collision flux.
The fraction with energy difference above a√K tends to exp(−a²/48). -/
theorem gaussian_moving_collision_speeds :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ a ≥ (0:ℝ), ∀ o L : ℕ→ℝ,
      (∀ k, 0 ≤ o k) → (∀ k, 0<L k) →
      Tendsto (fun k => L k*sqrt (k+3:ℕ)) atTop atTop →
      let u (k) := pathPauliDisorderShell ω (k+1)
      let E (k) := fun i => -(isSelfAdjoint_pathHamiltonian (u k)).isHermitian.eigenvalues i
      let F (k) := Maximum.collisionWindow (E k) (o k) (o k+L k)
      let D (k : ℕ) := (2:ℝ)^(k+3)
      Tendsto (fun k => ((F k).card:ℝ)/((D k)^2*(L k*sqrt (k+3:ℕ)))) atTop
        (𝓝 (12/(π*sqrt (48*π)))) ∧
      Tendsto (fun k => ((markedWindow (E k) (fastPairs (u k) a) (o k) (o k+L k)).card:ℝ)/(F k).card)
        atTop (𝓝 (exp (-(a^2/48)))) := by
  filter_upwards [gaussian_size_biased_gap,gaussian_entry_flux_prefactor,
    gaussian_path_all_prefixes_maximally_projective] with ω hgap hflux hspec
  intro a ha o L ho hL hscale u E F D
  let v (k : ℕ) := sqrt (k+3:ℕ)
  let κ : ℝ := 12/(π*sqrt (48*π))
  have hκ : 0<κ := by dsimp only [κ]; positivity
  have hi (k) : MaximallyProjectiveEnergy (E k) := maximallyProjectiveEnergy_neg (hspec k)
  have hR : Tendsto (fun k => pairTurnRate (E k)/((D k)^2*v k)) atTop (𝓝 κ) :=
    hflux.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun k => selectedRate (E k) (fastPairs (u k) a)/pairTurnRate (E k))
      atTop (𝓝 (exp (-(a^2/48)))) :=
    ((hgap a ha).comp (tendsto_add_atTop_nat 1)).congr (fun k => (fast_pair_ratio (u k) ha).symm)
  have transfer (S : (k : ℕ)→Finset ((Fin (k+3)→Bool)×(Fin (k+3)→Bool))) (c : ℝ)
      (hr : Tendsto (fun k => selectedRate (E k) (S k)/pairTurnRate (E k)) atTop (𝓝 c)) :
      Tendsto (fun k => ((markedWindow (E k) (S k) (o k) (o k+L k)).card:ℝ)/
        ((D k)^2*(L k*v k))) atTop (𝓝 (c*κ)) := by
    let C (k) := ((markedWindow (E k) (S k) (o k) (o k+L k)).card:ℝ)
    let R (k) := selectedRate (E k) (S k)
    have hs : Tendsto (fun k => R k/((D k)^2*v k)) atTop (𝓝 (c*κ)) :=
      (hr.mul hR).congr fun k => by
        have hpos := pair_rate_pos (E k) (hi k)
        change (R k/pairTurnRate (E k))*(pairTurnRate (E k)/_) = _
        field_simp
    have hout (k) : |C k/((D k)^2*(L k*v k))-R k/((D k)^2*v k)| ≤ 1/(L k*v k) := by
      apply scaled_discrepancy (by dsimp only [D]; positivity) (hL k) (by dsimp only [v]; positivity)
      have h := marked_discrepancy (E k) (hi k) (S k) (ho k) (le_add_of_nonneg_right (hL k).le)
      rw [add_sub_cancel_left] at h
      apply h.trans
      have hcard := (S k).card_le_univ
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←sq] at hcard
      dsimp only [D]
      exact_mod_cast hcard
    have hzero : Tendsto (fun k => C k/((D k)^2*(L k*v k))-R k/((D k)^2*v k)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) hout
        (by simpa only [one_div,Function.comp_def,v] using (tendsto_inv_atTop_zero.comp hscale))
    simpa only [sub_add_cancel,zero_add] using hzero.add hs
  have huniv (k) : selectedRate (E k) univ/pairTurnRate (E k)=1 :=
    div_self (pair_rate_pos (E k) (hi k)).ne'
  have hall := transfer (fun _ => univ) 1
    (tendsto_const_nhds.congr (fun k => (huniv k).symm))
  rw [one_mul] at hall
  refine ⟨hall,?_⟩
  have hh := (transfer (fun k => fastPairs (u k) a) _ hratio).div hall hκ.ne'
  rw [mul_div_cancel_right₀ _ hκ.ne'] at hh
  exact hh.congr fun k =>
    div_div_div_cancel_right₀ (by have := hL k; dsimp only [v,D]; positivity : (D k)^2*(L k*v k)≠0) _ _

#print axioms gaussian_moving_collision_speeds
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.MovingWindows
