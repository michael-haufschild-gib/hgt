import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.CircuitWindings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Base

/-! # Shape entropy of actual laboratory windings

The shape excludes the common phase and the unknown scale of the
winding. All choices of fitting circuits and dates are simultaneous,
including choices using the hidden coordinates. -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator BigOperators
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
open ReturnExcursions.SpectralShape ReturnExcursions.AngularWindings.PhysicalTubes
open SharpOccupation Dephasing.PairedFields FiniteDates
variable {n K d B : ℕ}
open private abs_hermitian_eigenvalues_le_opNorm from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

abbrev States (K : ℕ) := Fin K → Bool
abbrev Target (K : ℕ) := Matrix.unitaryGroup (States K) ℂ

def winding (d : ℕ) (m : States K → ℤ) :=
  shapeRecord d (fun i => -(2*Real.pi)*(m i:ℝ))

private theorem offset (h : PathShell n) (W : Target (n+2)) (m : States (n+2) → ℤ)
    {t ε : ℝ} (he : ε ∈ Ioo (0:ℝ) (Real.sqrt 2)) (hh : windingFit h W m t ε) :
    ∃ u : ℝ, ∀ i, |t*(isSelfAdjoint_pathHamiltonian h).isHermitian.eigenvalues i -
      (-(2*Real.pi)*(m i:ℝ)) - u| ≤ 8 := by
  let H := (isSelfAdjoint_pathHamiltonian h).isHermitian
  let C := H.eigenvectorUnitary⁻¹*W*H.eigenvectorUnitary
  let A (i) := -H.eigenvalues i/(2*Real.pi)
  obtain ⟨p,hp,_⟩ := hh
  refine ⟨-(2*Real.pi)*p,fun i => ?_⟩
  let q := circuitTurns C i
  have hq : |q| ≤ 1/2 := by
    dsimp only [q,circuitTurns]
    rw [abs_div,abs_of_pos Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos]
    linarith only [Complex.abs_arg_le_pi (C.val i i)]
  let z := t*A i-(q+(m i:ℝ))-p
  have hz : |z| ≤ physicalArc ε/2 := hp i
  have heq : t*H.eigenvalues i-(-(2*Real.pi)*(m i:ℝ))-(-(2*Real.pi)*p) =
      -(2*Real.pi)*(z+q) := by
    dsimp only [z,A]
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq,abs_mul,abs_neg,abs_of_pos Real.two_pi_pos]
  have hs : |z+q| ≤ 1 := (abs_add_le z q).trans
    (by linarith only [hz,hq,(physicalArc_spec he.1 he.2).1.2])
  exact (mul_le_of_le_one_right Real.two_pi_pos.le hs).trans (by linarith only [Real.pi_lt_four])

private theorem observed (d : ℕ) (ω : PathPauliDisorder) (n : ℕ) :
    let h := pathPauliDisorderShell ω n
    profile d (isSelfAdjoint_pathHamiltonian h).isHermitian.eigenvalues =
      observe d (n+2) (numbered n ω) := by
  intro h
  have he : Matrix.reindex (qubitConfigFin (n+2)) (qubitConfigFin (n+2)) (pathHamiltonian h) =
      spectralEnsembleMatrix (chainPauliFin (n+2)) (numbered n ω) := reindex_pathHamiltonian h
  funext i
  rw [profile,Fintype.expect_eq_sum_div_card,sum_pow_eigenvalues_eq_trace_pow_re',
    observe,observable,←he,trace_pow_reindex]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

def Miss (h : PathShell n) (B : ℕ) (q : Inputs d) : Prop :=
  ∀ t : ℝ, (B:ℝ) ≤ t → ∀ ε ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ W : Target (n+2),
    ∀ m, windingFit h W m t ε → ¬close (1/(B:ℝ)) (winding d m) q

private theorem miss {ω : PathPauliDisorder} {j : Fin d ↪ Fin (n+2)} {p : Plan (n+2) d}
    (hk : 64 ≤ n+2) (hd : 16 ≤ d) (h : numbered n ω ∉ rejected j p)
    (hv : ‖pathHamiltonian (pathPauliDisorderShell ω n)‖ ≤ ((n+2:ℕ):ℝ)^2)
    (hb : (n+2)^(128*d) ≤ B) (i : Fin (slots B d)) :
    Miss (pathPauliDisorderShell ω n) B (p B i (numbered n ω)) := by
  let y := pathPauliDisorderShell ω n
  let E := (isSelfAdjoint_pathHamiltonian y).isHermitian.eigenvalues
  have he (l) : |E l| ≤ ((n+2:ℕ):ℝ)^2 :=
    (abs_hermitian_eigenvalues_le_opNorm (isSelfAdjoint_pathHamiltonian y).isHermitian l).trans hv
  have hm : (𝔼 l, E l)=0 := by
    rw [Fintype.expect_eq_sum_div_card,(FluxOccupation.path_spectral_moments y).1,zero_div]
  have hdk : d ≤ n+2 := by simpa using Fintype.card_le_of_injective j j.injective
  intro t ht ε hε W m hf hc
  obtain ⟨u,hu⟩ := offset y W m hε hf
  obtain ⟨l,hl⟩ := forecast E (fun l => -(2*Real.pi)*(m l:ℝ)) (by exact_mod_cast hk)
    ((show 0 < (n+2)^(128*d) by positivity).trans_le hb) (by omega) hdk he hm ht hu hc
  rw [show profile d E = _ from observed d ω n] at hl
  exact excluded h hb i l hl

theorem gaussian_windings (j : ∀ k, Mask (k+1)) (p : ∀ k, Menu (k+1))
    (hp : ∀ k d, Admissible (j k d) (p k d)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∀ d : Orders (k+1), 16 ≤ d.val → ∀ B : ℕ, (k+3)^(128*d.val) ≤ B →
      ∀ i : Fin (slots B d.val), Miss (pathPauliDisorderShell ω (k+1)) B
        (p k d B i (numbered (k+1) ω)) := by
  let F k := {x : Coeff (k+1) | ((k+3:ℕ):ℝ)^2 < ‖(generator x).val‖}
  have h := Retimed.prefix_exclusion F 144 (Eventually.of_forall fun k => norm_price (k+1))
  filter_upwards [gaussian_lists j p hp,h] with ω hω h'
  filter_upwards [hω,h',eventually_ge_atTop 64] with k hk hv hc d hd B hb i
  exact miss (by omega) hd (hk d hd) (le_of_not_gt hv) hb i

#print axioms gaussian_windings

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
