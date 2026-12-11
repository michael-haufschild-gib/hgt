import Mathlib.Analysis.Real.Pi.Bounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.PhysicalCatalogue

import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.CutConditionedTransport

/-! # Resolving a preceding circuit crossing at the centre of a winding cell -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open PrescribedTimes Set Real
open scoped Matrix.Norms.L2Operator

private theorem mesh_error (p B : ℕ) :
    (p:ℝ)*B/(1024*(p+1)*(B+1:ℝ)) ≤ 1/1024 := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) B]

/-- Every date before the observed fit has a centre date before the decoded horizon,
with operator error at most one eightieth. -/
theorem prefix_shadow (n B T : ℕ) (x y : PrefixIndex n→ℝ) (hB : ∀ i, |x i| ≤ (B:ℝ))
    {t s σ : ℝ} (ht : t/(2*π) ≤ T) (hσ : σ∈Icc 0 t) (hs : 0 ≤ s) (hs' : s ≤ t/(2*π)) :
    let p := Fintype.card (PrefixIndex n)
    let U := 1024*(p+1)*(T+1)
    let V := 1024*(p+1)*(B+1)
    t/(2*π)-s ≤ 1/(V:ℝ) → (∀ i, |x i-y i| ≤ 1/(U:ℝ)) →
    ∃ ζ∈Icc (0:ℝ) (2*π*s),
      ‖unitaryEvolution (prefixGenerator n x).val σ-unitaryEvolution (prefixGenerator n y).val ζ‖ ≤ 1/80 := by
  intro p U V hV hU
  let ζ := min σ (2*π*s)
  have hζ : 0 ≤ ζ := le_min hσ.1 (mul_nonneg two_pi_pos.le hs)
  have hZ : ζ ≤ 2*π*T := (min_le_right ..).trans (mul_le_mul_of_nonneg_left (hs'.trans ht) two_pi_pos.le)
  have hd : |σ-ζ| ≤ 2*π/V := by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
    by_cases hh : σ ≤ 2*π*s
    · rw [show ζ=σ from min_eq_left hh,sub_self]; positivity
    · rw [show ζ=2*π*s from min_eq_right (le_of_not_ge hh)]
      have he := mul_le_mul_of_nonneg_left hV two_pi_pos.le
      rw [mul_sub,show 2*π*(t/(2*π))=t by field_simp [two_pi_pos.ne']] at he
      exact (sub_le_sub_right hσ.2 _).trans (he.trans_eq (by ring))
  have hzero : numberedGenerator n (fun _ => 0)=0 := by simp [numberedGenerator]
  have hnorm : ‖(prefixGenerator n x).val‖ ≤ p*B := by
    simpa only [prefixGenerator,hzero,sub_zero] using
      numberedGenerator_box x (fun _ => 0) (fun i => by simpa only [sub_zero] using hB i)
  have hdiff := numberedGenerator_box x y hU
  have ht' := (norm_unitaryEvolution_time_sub_le (prefixGenerator n x).2 σ ζ).trans
    (mul_le_mul hnorm hd (abs_nonneg _) (by positivity))
  have hg := norm_unitaryEvolution_sub_le _ _ (prefixGenerator n x).2 (prefixGenerator n y).2 ζ
  rw [abs_of_nonneg hζ] at hg
  have hg' := hg.trans (mul_le_mul hZ hdiff (norm_nonneg _) (by positivity))
  have h₁ : (p:ℝ)*B/V ≤ 1/1024 := by simpa only [V,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using mesh_error p B
  have h₂ : (p:ℝ)*T/U ≤ 1/1024 := by simpa only [U,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using mesh_error p T
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h₁ two_pi_pos.le) (mul_le_mul_of_nonneg_left h₂ two_pi_pos.le)
  have htri := norm_sub_le_norm_sub_add_norm_sub (unitaryEvolution (prefixGenerator n x).val σ)
    (unitaryEvolution (prefixGenerator n x).val ζ) (unitaryEvolution (prefixGenerator n y).val ζ)
  refine ⟨ζ,⟨hζ,min_le_right ..⟩,?_⟩
  apply (htri.trans (add_le_add ht' hg')).trans
  calc _ = 2*π*((p:ℝ)*B/V)+2*π*((p:ℝ)*T/U) := by
          change (p:ℝ)*B*(2*π/V)+(2*π*T)*(p*(1/U))=_
          ring
       _ ≤ 2*π*(1/1024)+2*π*(1/1024) := hsum
       _ ≤ 1/80 := by linarith only [Real.pi_lt_d2]

/-- A cell that contains a post-crossing scalar date must decode a physical centre
whose orbit has already attained gate distance one tenth. -/
theorem centre_reaches {K : ℕ} (H J : selfAdjoint (SharpOccupation.Register K)) (P : ℕ)
    {σ ζ : ℝ} (hc : orbitCircuitDistance H P σ=9/80)
    (hclose : ‖unitaryEvolution H.val σ-unitaryEvolution J.val ζ‖ ≤ 1/80) :
    1/10 ≤ orbitCircuitDistance J P ζ := by
  have h : orbitCircuitDistance H P σ ≤ orbitCircuitDistance J P ζ+‖unitaryEvolution H.val σ-unitaryEvolution J.val ζ‖ :=
    by simpa only [orbitCircuitDistance,dist_eq_norm] using (Metric.infDist_le_infDist_add_dist
      (x:=unitaryEvolution H.val σ) (y:=unitaryEvolution J.val ζ) (s:=phaseCircuitMatrixImageAtMost K P))
  linarith only [h,hc,hclose]

/-- A centre that has crossed cannot lie in a narrow tube around any diagonal
onsite/ZZ Hamiltonian. Such a reference uses one two-qubit gate per bond. -/
theorem crossed_diagonal_tube (n : ℕ) (x : PrefixIndex n→ℝ) (P : ℕ) (hP : n+1≤P)
    {s ζ : ℝ} (hζ : ζ∈Icc 0 (2*π*s)) (hcross : 1/10 ≤ orbitCircuitDistance (prefixGenerator n x) P ζ)
    (u : PathShell n) (hdiag : ∀ l : PathLabel n, ¬IsDiagLabel l → u l=0)
    {δ : ℝ} (hnear : ∀ i, |x i-u (pathCoeffEquiv n i)|≤δ) :
    1/10 ≤ (2*π*s)*(Fintype.card (PrefixIndex n)*δ) := by
  let H := prefixGenerator n x
  have hdist : ‖H.val-pathHamiltonian u‖ ≤ Fintype.card (PrefixIndex n)*δ := by
    rw [←numberedGenerator_shell u]
    exact numberedGenerator_box x _ hnear
  obtain ⟨z,hz,C,hC,hU⟩ := AccuracyScales.TenthPlateau.realizes_one_gate_per_bond_of_isDiag u hdiag ζ
  have hnorm := norm_unitaryEvolution_sub_le H.val (pathHamiltonian u) H.2 (isSelfAdjoint_pathHamiltonian u) ζ
  rw [abs_of_nonneg hζ.1] at hnorm
  refine hcross.trans ((hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans hP,?_⟩)
  rw [←hU]
  exact hnorm.trans (mul_le_mul hζ.2 hdist (norm_nonneg _) (hζ.1.trans hζ.2))

#print axioms crossed_diagonal_tube
#print axioms prefix_shadow
#print axioms centre_reaches
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
