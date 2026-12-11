import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.ScalarEntry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Prescribed spectral signs at exact midpoints of genuine scalar entries -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- A lag with extreme-eigenphase difference 4/15 separates a 1/40 scalar
visit from the 1/10 tube. No second entry can intervene within one time unit. -/
private theorem entry_half_shift {K : ℕ} (H : selfAdjoint (Register K)) {t u : ℝ}
    (hgap : ∀ v ∈ visitSet H 0 (1/10), ∀ w, Entry (visitSet H 0 (1/10)) w → v<w → 1<w-v)
    (ht : Entry (visitSet H 0 (1/10)) t) (hu : u ∈ Icc (t/2) (t/2+1/2))
    (hdeep : HasProjectiveCircuitApproximation K (1/40) 0 (unitaryEvolution H.val (2*u))) :
    (circuitHamiltonianSpectralWidth H/2)*(u-t/2) ≤ 1/15 := by
  let W := circuitHamiltonianSpectralWidth H
  by_contra! hbig
  have hW : 0<W := by
    refine lt_of_le_of_ne (circuitHamiltonianSpectralWidth_nonneg H) ?_
    intro h
    change (1:ℝ)/15 < (W/2)*(u-t/2) at hbig
    rw [←h] at hbig
    norm_num at hbig
  let L := (4/15)/W
  have hL : 0<L := div_pos (by norm_num) hW
  have hcut : t<2*u-L := by
    have h : L<2*u-t := (div_lt_iff₀ hW).mpr (by
      change (1:ℝ)/15 < (W/2)*(u-t/2) at hbig
      linarith only [hbig])
    linarith only [h]
  have hout : 2*u-L ∉ visitSet H 0 (1/10) := by
    intro hfit
    have hlag := affordable_add_time H hdeep (HasProjectiveCircuitApproximation.neg_time H hfit)
    rw [show 2*u+ -(2*u-L) = L by ring] at hlag
    have hdist := (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mp hlag
    have hsin := abs_sin_spectralWidth_le_zeroGateDistance H L
    change |Real.sin (L*(W/2))| ≤ _ at hsin
    rw [show L*(W/2)=2/15 by dsimp only [L]; field_simp; ring] at hsin
    have hlow := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<2/15)
    have hupper : orbitCircuitDistance H 0 L ≤ 1/40+1/10 := hdist
    linarith only [hlow,le_abs_self (Real.sin (2/15)),hsin,hupper]
  have hvisit : 2*u ∈ visitSet H 0 (1/10) := by
    obtain ⟨z,hz,C,hC,he⟩ := hdeep
    exact ⟨z,hz,C,hC,he.trans (by norm_num)⟩
  let v := PrecisionReturns.firstVisit H (2*u-L) 0 (1/10)
  have hf := PrecisionReturns.firstVisit_isLeast H (2*u-L) 0 (by norm_num : (0:ℝ)<1/10)
  have hv : 2*u-L < v := lt_of_le_of_ne hf.1.1 (fun h => hout (h ▸ hf.1.2))
  have hv' : v≤2*u := hf.2 ⟨by linarith only [hL],hvisit⟩
  have he : Entry (visitSet H 0 (1/10)) v := by
    refine ⟨hf.1.2,v-(2*u-L),sub_pos.mpr hv,?_⟩
    intro s hs h
    exact hs.2.not_ge (hf.2 ⟨by linarith only [hs.1],h⟩)
  linarith only [hgap t ht.1 v he (hcut.trans hv),hu.2,hv']

/-- An optimal scalar phase absorbs the mean energy, so transporting a
phased matrix between dates costs half the spectral width times the lag. -/
private theorem transport_sign {K : ℕ} (H : selfAdjoint (Register K)) (B : Register K)
    {t u : ℝ} (htu : t≤u) (hshift : (circuitHamiltonianSpectralWidth H/2)*(u-t) ≤ 1/15)
    {z : ℂ} (hz : ‖z‖=1) (hnear : ‖unitaryEvolution H.val u-z • B‖ ≤ 1/80) :
    ∃ c : ℂ, ‖c‖=1 ∧ ‖unitaryEvolution H.val t-c • B‖ ≤ 1/12 := by
  obtain ⟨L,hL,hLip⟩ := orbitCircuitDistance_lipschitz_spectralWidth H 0
  have h0 : orbitCircuitDistance H 0 0 = 0 := by
    rw [orbitCircuitDistance,unitaryEvolution,zero_smul,NormedSpace.exp_zero]
    exact Metric.infDist_zero_of_mem (mem_phaseCircuitMatrixImageAtMost_iff.mpr
      ⟨1,norm_one,TwoQubitCircuit.one K,le_rfl,by rw [TwoQubitCircuit.one_eval,one_smul]; rfl⟩)
  have hd := hLip.dist_le_mul (t-u) 0
  have hpos : 0 ≤ orbitCircuitDistance H 0 (t-u) := Metric.infDist_nonneg
  rw [Real.dist_eq,h0,sub_zero,abs_of_nonneg hpos,Real.dist_eq,
    sub_zero,abs_of_nonpos (sub_nonpos.mpr htu),neg_sub,hL] at hd
  obtain ⟨b,hb,C,hC,herr⟩ := (hasProjectiveCircuitApproximation_iff_infDist
    (unitaryEvolution H.val (t-u)) 0 (1/15)).mpr (hd.trans hshift)
  rw [zeroGateCircuit_eval C hC] at herr
  let U : Matrix.unitaryGroup (Fin K → Bool) ℂ := ⟨unitaryEvolution H.val u,unitaryEvolution_mem_unitary H.2 _⟩
  have hstep : ‖unitaryEvolution H.val t - b • U.val‖ ≤ 1/15 := by
    calc _ = ‖(unitaryEvolution H.val (t-u)-b • (1:Register K))*U.val‖ := by
           rw [sub_mul,Matrix.smul_mul,one_mul,←unitaryEvolution_sub_mul H t u]
         _ ≤ _ := by rw [CStarRing.norm_mul_coe_unitary]; exact herr
  refine ⟨b*z,by rw [norm_mul,hb,hz,one_mul],?_⟩
  have hrest : ‖b • U.val - (b*z) • B‖ ≤ 1/80 := by
    rw [←smul_smul,←smul_sub,norm_smul,hb,one_mul]
    exact hnear
  linarith only [norm_sub_le_norm_sub_add_norm_sub (unitaryEvolution H.val t) (b • U.val) ((b*z) • B),hstep,hrest]

/-- Every spectral sign has a genuine scalar entry in each deterministic
deadline interval. Both the exact entry midpoint and a nearby phase-box
visit approximate the same prescribed sign, up to their own global phases. -/
theorem gaussian_sign_at_scalar_entry :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let G := (2:ℝ)^((2^K:ℕ)^q)
      ∃ e : (Fin K → Bool) ≃ Fin ((2^K-1)+1), ∀ (a : ℝ) (x : Fin (2^K-1) → Bool),
        let R := anchoredSpectralBooleanReflection e (hermitianEigenbasisUnitary H.2.isHermitian) x
        ∃ t u : ℝ, t ∈ Icc a (a+1+2*G) ∧ Entry (visitSet H 0 (1/10)) t ∧
          u ∈ Icc (t/2) (t/2+1/2) ∧ (∃ z : ℂ, ‖z‖ = 1 ∧ ‖unitaryEvolution H.val u-z • R‖ ≤ 1/80) ∧
          ∃ z : ℂ, ‖z‖ = 1 ∧ ‖unitaryEvolution H.val (t/2)-z • R‖ ≤ 1/12 := by
  obtain ⟨q,hmark⟩ := gaussian_sign_near_scalar_entry
  refine ⟨q,?_⟩
  filter_upwards [hmark,eventual_unit_separation] with ω hω hs
  filter_upwards [hω,(tendsto_add_atTop_nat 1).eventually hs] with k hk hs
  intro K H G
  obtain ⟨e,he⟩ := hk
  refine ⟨e,?_⟩
  intro a x R
  obtain ⟨t,u,ht,he,hu,z,hz,hclose⟩ := he a x
  let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨c,hc,C,hC,herr⟩ := spectral_sign_doubled_time_zero_gate e _ x H u w
  change _ ≤ 2*‖unitaryEvolution H.val u-z • R‖ at herr
  have hdeep : HasProjectiveCircuitApproximation K (1/40) 0 (unitaryEvolution H.val (2*u)) :=
    ⟨c,hc,C,hC,by change ‖unitaryEvolution H.val u-z • R‖ ≤ 1/80 at hclose; linarith only [herr,hclose]⟩
  exact ⟨t,u,ht,he,hu,⟨z,hz,hclose⟩,transport_sign H R hu.1
    (entry_half_shift H (hs (1/10) ⟨by norm_num,le_rfl⟩).2 he hu hdeep) hz hclose⟩

#print axioms gaussian_sign_at_scalar_entry
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
