import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.GapMotion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.CircuitWindings

/-! # Changes in physical circuit windings after one finite field displacement -/

open Matrix Finset Real MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ReturnExcursions.SpectralShape ReturnExcursions.AngularWindings.PhysicalTubes SharpOccupation
noncomputable section

private theorem fitted_angles {n : ℕ} (u : PathShell n)
    (W : unitary (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ)) (m : (Fin (n+2)→Bool)→ℤ)
    {t e : ℝ} (hh : windingFit u W m t e) :
    ∃ p : ℝ, ∀ i, |t*energy u.ofLp i+2*π*(m i:ℝ)-p|≤π*(1+physicalArc e) := by
  let H := (isSelfAdjoint_pathHamiltonian u).isHermitian
  let C := H.eigenvectorUnitary⁻¹*W*H.eigenvectorUnitary
  obtain ⟨p,hp,_⟩ := hh
  refine ⟨-(2*π)*p,fun i => ?_⟩
  let a := circuitTurns C i
  let z := t*(-H.eigenvalues i/(2*π))-(a+(m i:ℝ))-p
  have hz : |z|≤physicalArc e/2 := hp i
  have ha : |a|≤1/2 := by
    dsimp only [a,circuitTurns]
    rw [abs_div,abs_of_pos two_pi_pos,div_le_iff₀ two_pi_pos]
    linarith only [Complex.abs_arg_le_pi (C.val i i)]
  have he : t*energy u.ofLp i+2*π*(m i:ℝ)-(-(2*π)*p)=-(2*π)*(z+a) := by
    change t*H.eigenvalues i+2*π*(m i:ℝ)-(-(2*π)*p)=_
    dsimp only [z]
    field_simp [pi_ne_zero]
    ring
  rw [he,abs_mul,abs_neg,abs_of_pos two_pi_pos]
  have hs := (abs_add_le z a).trans (add_le_add hz ha)
  linarith only [mul_le_mul_of_nonneg_left hs two_pi_pos.le]

/-- Two implementing words must differ on more than D/K¹⁷ relative
winding labels. Only the original date enters the displacement threshold,
and both fitting circuits and the second observation date are arbitrary. -/
theorem gaussian_winding_at_any_displaced_date :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let u := pathPauliDisorderShell ω n
      ∀ (v : Fin (n+2)) (d : ℝ), d≠0 → |d|≤1/K^16 →
        let h' := shift u.ofLp (.inl (v,2)) d
        ∀ (t t' : ℝ) (C C' : TwoQubitCircuit (n+2)) (m m' : (Fin (n+2)→Bool)→ℤ),
          windingFit u C.eval m t (1/10) →
          windingFit (WithLp.toLp 2 h') C'.eval m' t' (1/10) →
          8*(4*(π*(1+physicalArc (1/10)))+1)*K^17 < |d*t| →
          ∀ r : ℤ, D/K^17 < ((univ.filter fun j => m' j-m j≠r).card:ℝ) := by
  classical
  filter_upwards [gaussian_unwrapped_gap_motion] with ω hω
  filter_upwards [hω] with n hn
  intro K D u v d hd hds h' t t' C C' m m' hm hm' hscale r
  let T := univ.filter fun i => m' i-m i≠r
  let A := π*(1+physicalArc (1/10))
  obtain ⟨p,hp⟩ := fitted_angles u C.eval m hm
  obtain ⟨p',hp'⟩ := fitted_angles (WithLp.toLp 2 h') C'.eval m' hm'
  have hA : 0≤A := (abs_nonneg _).trans (hp (fun _ => false))
  by_contra! hT
  obtain ⟨i,hi,j,hj,hgap⟩ := hn v d hd hds t t' (4*A) (by positivity) hscale T hT
  have he (k) (hk : k∈Tᶜ) : (m' k:ℝ)-(m k:ℝ)=(r:ℝ) := by
    exact_mod_cast (Classical.byContradiction
      (fun h => mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,h⟩)) : m' k-m k=r)
  let α (k) := t*energy u.ofLp k+2*π*(m k:ℝ)-p
  let β (k) := t'*energy h' k+2*π*(m' k:ℝ)-p'
  have eq : t'*(energy h' i-energy h' j)-t*(energy u.ofLp i-energy u.ofLp j)=
      (β i-α i)-(β j-α j) := by
    dsimp only [α,β]
    linarith only [congrArg (2*π*·) ((he i hi).trans (he j hj).symm)]
  have hpair (k) : |β k-α k|≤A+A := (abs_sub ..).trans (add_le_add (hp' k) (hp k))
  apply hgap.not_ge
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add (hpair i) (hpair j)).trans_eq (by ring))

#print axioms gaussian_winding_at_any_displaced_date
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
