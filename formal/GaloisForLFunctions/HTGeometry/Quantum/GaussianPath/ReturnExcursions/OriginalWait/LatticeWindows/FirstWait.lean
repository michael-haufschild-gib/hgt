import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.BoxCapacity
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.IncrementClocks.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.ThermodynamicEdges.Density
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # The distinguished return exceeds the fixed-radius lattice box horizon -/

open Filter MeasureTheory Real Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows
open IncrementClocks FirstAscent.ThermodynamicEdges
noncomputable section

/-- Choosing about one coordinate per twice the residual radius attains a
winding horizon exponential in the inverse radius. Together with the uniform
upper bound this determines the order of the optimal log horizon. -/
theorem attainable_inverse_precision_horizon {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∃ m : ℕ, 1/(2*r)-2 < (m:ℝ) ∧ AdmissibleBoxScales m ((2:ℝ)^m) (fun _ => r) := by
  let k := ⌊1/(2*r)⌋₊
  have htwo : (2:ℝ) ≤ 1/(2*r) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hs])
  have hk : 2 ≤ k := Nat.le_floor htwo
  let m := k-1
  have hmk : m+1=k := by dsimp only [m]; omega
  have hkR : (m:ℝ)+1=(k:ℝ) := by exact_mod_cast hmk
  have hsize : 1/(2*r) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m,by linarith only [hsize,hkR],?_⟩
  apply (admissibleBoxScales_iff (pow_pos two_pos m) (fun _ => hr)).mpr
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←mul_pow]
  apply pow_le_pow_left₀ (mul_pos two_pos hr).le
  rw [hkR]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))).mpr
  have hfloor : (k:ℝ) ≤ 1/(2*r) := Nat.floor_le (by positivity)
  simpa only [mul_comm (2*r)] using (le_div_iff₀ (mul_pos two_pos hr)).mp hfloor

/-- At the first near-Hilbert crossing reached from the identity, every first
wait through half its gate budget spans more spectral-width turns than any
admissible fixed-radius box, even with freely chosen projected dimension. -/
theorem gaussian_first_wait_exceeds_lattice_horizon :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ r > (0:ℝ), ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register N) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget N
      let W := circuitHamiltonianSpectralWidth H
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ = 9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
        ∀ s ≤ P/2, ∀ m : ℕ, ∀ Q > (0:ℝ), AdmissibleBoxScales m Q (fun _ => r) →
          Q+1 < (firstVisit H σ s (1/10)-σ)*W/(2*π) := by
  obtain ⟨_,haw⟩ := gaussian_path_first_crossing_near_dimension_wait
  obtain ⟨w,hw,_,hwidth⟩ := gaussian_energy_density
  filter_upwards [haw,hwidth] with ω hω hωW
  intro r hr
  let B := (exp (1/r)+1)*(2*π)
  have hB : 0 < B := mul_pos (by positivity) two_pi_pos
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (B/(w/2))
  have hW := (tendsto_add_atTop_nat 1).eventually (hωW.eventually_const_lt (half_lt_self hw))
  filter_upwards [hω,hW,eventually_ge_atTop m₀] with k hpass hden hlarge
  intro N u H P W
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN' : (m₀:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show m₀ ≤ N by dsimp only [N]; omega)
  have hWK : w/2*(N:ℝ) < W := (lt_div_iff₀ hN).mp hden
  have hbig : B < W := by
    have hs := (div_lt_iff₀ (half_pos hw)).mp (hm₀.trans_le hN')
    exact (hs.trans_eq (mul_comm ..)).trans hWK
  have hWp := hB.trans hbig
  obtain ⟨σ,hσ,_,he,hprior,_,hreturns⟩ := hpass
  have hc : (1:ℝ) ≤ crossingWidth N := one_le_pow₀ (by norm_num)
  refine ⟨σ,zero_lt_one.trans (hc.trans_lt hσ),he,hprior,?_⟩
  intro s hs m Q hQ hbox
  obtain ⟨v,hv,_,_,hsep⟩ := hreturns s hs
  let v₀ := firstVisit H σ s (1/10)
  have hu := (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1
  have hle : v ≤ v₀ := by
    by_contra! hh
    obtain ⟨z,hz,C,hC,hfit⟩ := hu.2
    exact (hsep v₀ ⟨hu.1,hh⟩ z hz C hC).not_ge hfit
  have hlag : 1 ≤ v₀-σ := by linarith only [hc,hv,hle]
  have htime := le_mul_of_one_le_left hWp.le hlag
  have hmax := fixed_radius_horizon hr hQ m hbox
  apply (lt_div_iff₀ two_pi_pos).mpr
  exact (mul_le_mul_of_nonneg_right (add_le_add hmax (le_refl (1:ℝ))) two_pi_pos.le).trans_lt
    (hbig.trans_le htime)

#print axioms attainable_inverse_precision_horizon
#print axioms gaussian_first_wait_exceeds_lattice_horizon
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows
