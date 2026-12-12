import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Comparison
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.GaussianRate

/-! # The sharp upper exponent, simultaneously on all moving records -/

open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open SharpOccupation BoundaryField.FieldWindows BoundaryField.NestedPrefixes.SingleObservation
open private volume_packetCapture_eq_projectiveTarget from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.SingleTargetWitness
open private envelope from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.GaussianRate
open private move_phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.CircuitCapture
open private fourier_arg_add norm_fourier_int from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws
open private visit_measurable from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Occupation

variable {K : ℕ} {H : selfAdjoint (SharpOccupation.Register K)}

private theorem enlarge (hi : Function.Injective H.2.isHermitian.eigenvalues)
    (r : Fin K → Bool) (s : ℕ) {δ : ℝ} (hδ : 0 < δ) (ε t : ℝ) (ht : t ∈ visitSet H s ε) :
    let E := H.2.isHermitian.eigenvalues
    ∀ x, (∀ i, x i ∈ patch δ) → point E r t + x ∈ packetCapture H.val E r s (ε+δ) := by
  intro E x hx
  let y := point E r t
  have hmat : unitaryEvolution H.val t = anchorPhase E r t • physicalPacket H.val E r y :=
    evolution_eq_physicalPacket (isOrthoEigenBasis_hermitian H.val H.2.isHermitian) hi r t
  have ha : ‖anchorPhase E r t‖ = 1 := by simp [anchorPhase,Complex.norm_exp]
  change HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t) at ht
  rw [hmat] at ht
  have hraw := move_phase (a := (anchorPhase E r t)⁻¹) (by rw [norm_inv,ha,inv_one]) ht
  rw [←mul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)),one_smul] at hraw
  obtain ⟨z,hz,C,hC,he⟩ := hraw
  refine ⟨z,hz,C,hC,?_⟩
  have hstep : ‖physicalPacket H.val E r (y+x) - physicalPacket H.val E r y‖ ≤ δ := by
    rw [quantitative_natFindFree_nonstationary_capture_bound.2.1
      (isOrthoEigenBasis_hermitian H.val H.2.isHermitian) hi]
    refine (pi_norm_le_iff_of_nonneg hδ.le).mpr (fun i => ?_)
    change ‖fourier 1 (y i + x i) - fourier 1 (y i)‖ ≤ δ
    rw [fourier_arg_add,←mul_sub_one,norm_mul,norm_fourier_int,one_mul]
    exact hx i
  exact (norm_sub_le_norm_sub_add_norm_sub _ (physicalPacket H.val E r y) _).trans
    ((add_le_add hstep he).trans_eq (add_comm ..))

private theorem buffered_volume {s : ℕ → ℕ} (hs : subcriticalBudget s)
    {x q : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hxq : x < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ H : selfAdjoint (SharpOccupation.Register K),
      Function.Injective H.2.isHermitian.eigenvalues → ∀ r,
        volume.real (packetCapture H.val H.2.isHermitian.eigenvalues r (s K)
          (zeroGateArcTolerance x+δ)) < q^(2^K:ℕ) := by
  obtain ⟨y,hxy,hy'⟩ := exists_between (lt_min hxq hx.2)
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy,hy'.trans_le (min_le_right ..)⟩
  let δ := (zeroGateArcTolerance y-zeroGateArcTolerance x)/3
  have hδ : 0 < δ := div_pos (sub_pos.mpr (strictMonoOn_zeroGateArcTolerance_full
    ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy)) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*Real.pi/δ)
  have hm' : 0 < m := Nat.cast_pos.mp ((div_pos Real.two_pi_pos hδ).trans hm)
  have hgrid : 2*Real.pi/m ≤ δ := (div_le_iff₀ (Nat.cast_pos.mpr hm')).mpr (by
    simpa only [mul_comm δ] using ((div_lt_iff₀ hδ).mp hm).le)
  have hprice : zeroGateArcTolerance x + δ + δ + 2*Real.pi/m ≤ zeroGateArcTolerance y := by
    dsimp only [δ] at hgrid ⊢
    linarith only [hgrid]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [envelope hs m hδ hy (hy'.trans_le (min_le_left ..))] with n hh
  intro H hi r
  obtain ⟨e,V,he⟩ := volume_packetCapture_eq_projectiveTarget
    (isOrthoEigenBasis_hermitian H.val H.2.isHermitian) hi r
    (Nat.sub_add_cancel (Nat.two_pow_pos n)) (s n) (zeroGateArcTolerance x + δ)
  apply lt_of_eq_of_lt (congrArg ENNReal.toReal he)
  exact (UnitaryBalls.circuit_volume_bound e V _ m hm' hδ ⟨hy.1.le,hy.2⟩ hprice).trans_lt hh

theorem upper {s : ℕ → ℕ} (hs : subcriticalBudget s) {x b : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hxb : x < b) :
    ∀ᶠ K : ℕ in atTop, ∀ H : selfAdjoint (SharpOccupation.Register K),
      Function.Injective H.2.isHermitian.eigenvalues →
      Separated K (2^K) H.2.isHermitian.eigenvalues →
      ∀ a T, window K ≤ T → ∀ j ≤ s K,
        visitFraction H j (zeroGateArcTolerance x) a (a+T) < b^(2^K:ℕ) := by
  obtain ⟨q,hxq,hqb⟩ := exists_between hxb
  obtain ⟨δ,hδ,hvol⟩ := buffered_volume hs hx hxq
  have hq := hx.1.trans hxq
  have hb := (one_lt_div hq).mpr hqb
  have hb' := zero_lt_one.trans hb
  filter_upwards [hvol,eventual_comparison hb hδ] with n hn hk
  intro H hi hsep a T ht j hj
  have hd : Fintype.card (Fin n → Bool) = 2^n := by simp
  obtain ⟨r,hr⟩ := hk _ hd hsep
  have hT := (window_pos n).trans_le ht
  apply lt_of_le_of_lt (visitFraction_mono H hj _ _ _ (le_add_of_nonneg_right hT.le))
  rw [visitFraction,add_sub_cancel_left,div_lt_iff₀ hT]
  apply lt_of_le_of_lt (hr _ _ (visit_measurable ..)
    (closed_packetCapture ..).measurableSet (enlarge hi r _ hδ _) a T ht)
  apply mul_lt_mul_of_pos_right _ hT
  rw [hd]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le
    (Nat.sub_le (2^n) 1)) measureReal_nonneg)
  apply (mul_lt_mul_of_pos_left (hn H hi r) (pow_pos hb' _)).trans_eq
  rw [←mul_pow,div_mul_cancel₀ _ hq.ne']

#print axioms upper
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
