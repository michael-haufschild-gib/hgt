import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.DimerCalibration

/-! # Many untouched physical spins with uniformly small pair correlations -/

open Filter MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section

/-- Simultaneous two-spin bounds in every energy eigenstate, after adaptive
deletion of wires. The frequencies increase geometrically along the selected list. -/
theorem gaussian_spin_pairs (q : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨pathHamiltonian (pathPauliDisorderShell ω n),isSelfAdjoint_pathHamiltonian _⟩
      ∀ F : Finset (Fin (n+2)), (F.card:ℝ)<c*(n+2) → ∃ v : Fin (q+1) → Fin (n+2),
        (∀ j, v j∉F) ∧ ∀ j k, k<j → ∀ a b i,
          ‖energyDiagonal H (spin (v j) a*spin (v k) b) i‖≤η := by
  let δ := η/2
  let R := 2+(6+2*δ)/η
  have hδ : 0<δ := half_pos hη
  have hR : 1≤R := by dsimp [R]; linarith only [div_nonneg (show 0≤6+2*δ by positivity) hη.le]
  have hR' : 0<R := zero_lt_one.trans_le hR
  let s (j : Fin (q+1)) := R^j.val
  have hs j : 0 < s j := pow_pos hR' _
  choose p hp hw using fun j => gaussian_guarded_scale (s j) δ (hs j) hδ
  let c := univ.inf' univ_nonempty p
  have hc : 0<c := (lt_inf'_iff _).mpr fun j _ => hp j
  refine ⟨c,hc,?_⟩
  filter_upwards [ae_all_iff.mpr hw] with ω hω
  filter_upwards [Filter.eventually_all.mpr hω] with n hn
  intro H F hF
  have hf (j) : (F.card:ℝ)<p j*(n+2) :=
    hF.trans_le (mul_le_mul_of_nonneg_right (inf'_le p (mem_univ j)) (by positivity))
  choose e he _ hnear using fun j => hn j F (hf j)
  refine ⟨fun j => (e j).castSucc,he,?_⟩
  have hprobe (j a) : probeAt H.val (spin (e j).castSucc a) (s j) δ := by
    change probeAt (pathHamiltonian (pathPauliDisorderShell ω n)) _ _ _
    rw [hamiltonian_inUnits ω (hs j) n]
    exact guarded_probes _ _ (hs j) (hnear j) a
  intro j k hkj a b i
  apply (calibrated_pair H _ _ i (hs j) (hprobe j a) (hprobe k b) (norm_finitePauliMatrix _).le).trans
  have hratio : s k*R ≤ s j := by
    change R^k.val*R≤R^j.val
    rw [←pow_succ]
    exact pow_le_pow_right₀ hR (show k.val+1≤j.val from hkj)
  have hprice : 6+2*δ≤R*η := by
    dsimp only [R]
    rw [add_mul,div_mul_cancel₀ _ hη.ne']
    linarith only [hη]
  have hmul : s k*(6+2*δ) ≤ s j*η := (mul_le_mul_of_nonneg_left hprice (hs k).le).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hratio hη.le)
  have hquot : (1/(2*s j))*(s k*(6+2*δ))≤η/2 := by
    rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity : 0<2*s j) (by norm_num : (0:ℝ)<2)]
    linarith only [hmul]
  linarith only [hquot,show δ=η/2 from rfl]

#print axioms gaussian_spin_pairs
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
