import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Mesh
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.PhysicalRates

/-! # Sharp lower return frequency from early origins -/

open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open DenseClocks SharpOccupation
open private mem_relativeEnclosingUnitArc_clock_full from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ZeroGateFullOccupation

variable {K : ℕ}

private theorem scalar {H : selfAdjoint (SharpOccupation.Register K)}
    (r : Fin K → Bool) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    returns (turns H.2.isHermitian.eigenvalues r) x ⊆ visitSet H 0 (zeroGateArcTolerance x) := by
  intro t ht
  let E := H.2.isHermitian.eigenvalues
  let y : Icc (0:ℝ) 1 := ⟨x,hx.1.le,hx.2.le⟩
  apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
  change t ∈ zeroGateReturnSet H y
  rw [zeroGateReturnSet_eq_preimage_full H r y,mem_preimage,mem_relativeEnclosingUnitArc_clock_full]
  change spectralEnclosingArcLength (fun j => -(t*E j)) ≤ 2*Real.pi*x
  rw [mul_assoc]
  apply spectralEnclosingArcLength_le_twice_radius _ (-(t*E r))
  intro i
  by_cases he : i=r
  · subst i
    apply (circDist_le_abs_sub ..).trans
    rw [sub_self,abs_zero]
    exact mul_nonneg Real.pi_pos.le hx.1.le
  obtain ⟨n,hn⟩ := ht ⟨i,he⟩
  have eq : -(t*E i) - -(t*E r) + 2*Real.pi*((-n:ℤ):ℝ) =
      2*Real.pi*(t*turns E r ⟨i,he⟩-n) := by
    simp only [turns,projectiveFrequency,Int.cast_neg]
    field_simp [Real.pi_ne_zero]
    ring
  apply (circDist_le _ _ (-n)).trans
  rw [eq,abs_mul,abs_of_pos Real.two_pi_pos]
  exact (mul_le_mul_of_nonneg_left hn Real.two_pi_pos.le).trans_eq (by ring)

/-- The extra factor D^D absorbs every origin through the original
first-visit deadline, at any fixed positive tolerance. -/
def record (K : ℕ) : ℝ := ((2^K:ℕ):ℝ)^(2^K:ℕ)*window K

theorem window_le_record (K : ℕ) : window K ≤ record K := by
  have hh : (1:ℝ) ≤ ((2^K:ℕ):ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2^K)
  exact le_mul_of_one_le_left (window_pos K).le (one_le_pow₀ hh)

private theorem shift_lower {l y : ℝ} (hl : 0 < l) (hly : l < y) :
    ∀ᶠ K : ℕ in atTop,
      let D : ℕ := 2^K
      ∀ (A : Set ℝ) (a T : ℝ), 0 ≤ a → a ≤ 32^D*window K → record K ≤ T →
      y^D*T ≤ 16*volume.real (A ∩ Icc 0 T) →
      l^D*T < volume.real (A ∩ Icc a (a+T)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (32/l)
  obtain ⟨M,hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hl).mpr hly)).eventually
    (eventually_gt_atTop 32)).exists
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with K hk hm
  intro D A a T ha ha' ht h
  have hK : K ≤ D := Nat.lt_two_pow_self.le
  have hT := (window_pos K).trans_le ((window_le_record K).trans ht)
  have h₁ : a ≤ l^D*T := by
    have hy : 32 ≤ l*(D:ℝ) := by
      rw [mul_comm]
      exact ((div_lt_iff₀ hl).mp hN).le.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hk.trans hK)) hl.le)
    apply ha'.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (pow_nonneg hl.le D))
    change 32^D*window K ≤ l^D*((D:ℝ)^D*window K)
    rw [←mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy _) (window_pos K).le
  have h₂ : 32*l^D < y^D := by
    have hl' := hM.trans_le (pow_le_pow_right₀ ((one_lt_div hl).mpr hly).le (hm.trans hK))
    rw [div_pow] at hl'
    exact (lt_div_iff₀ (pow_pos hl D)).mp hl'
  have h₃ := (abs_le.mp (abs_occupation_sub_le_start_displacement A 0 a T)).2
  rw [zero_sub,abs_neg,abs_of_nonneg ha] at h₃
  have h₄ := measureReal_mono (μ := volume) (inter_subset_inter_right A
    (Icc_subset_Icc_right (le_add_of_nonneg_left ha) : Icc a T ⊆ Icc a (a+T)))
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  linarith only [h₁,mul_lt_mul_of_pos_right h₂ hT,h,h₃,h₄]

theorem lower {l x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hlx : l < x) :
    ∀ᶠ K : ℕ in atTop, ∀ H : selfAdjoint (SharpOccupation.Register K),
      Separated K (2^K) H.2.isHermitian.eigenvalues →
      ∀ a ∈ Icc (0:ℝ) (32^(2^K:ℕ)*window K), ∀ T ≥ record K, ∀ j : ℕ,
        l^(2^K:ℕ) < visitFraction H j (zeroGateArcTolerance x) a (a+T) := by
  obtain ⟨y,hly,hyx⟩ := exists_between hlx
  obtain ⟨L,hL,b,hb,hd⟩ := density (hl.trans hly) hyx hx.2.le
  haveI : NeZero L := NeZero.of_pos hL
  filter_upwards [uniform_cells L hb,shift_lower hl hly] with K hk hs
  intro H hsep a ha T ht j
  let D : ℕ := 2^K
  have hD : Fintype.card (Fin K → Bool) = D := by simp [D]
  have hw := (window_le_record K).trans ht
  have hT := (window_pos K).trans_le hw
  obtain ⟨r,hr⟩ := hk _ hD hsep
  have he := hd _ hT (hr T hw)
  rw [Fintype.card_subtype_compl (fun i => i = r), Fintype.card_subtype_eq,hD] at he
  have hpow : y^D ≤ y^(D-1) := pow_le_pow_of_le_one (hl.trans hly).le
    (hyx.trans hx.2).le (Nat.sub_le ..)
  apply lt_of_lt_of_le _ (visitFraction_mono H (Nat.zero_le j) _ _ _ (le_add_of_nonneg_right hT.le))
  rw [visitFraction,add_sub_cancel_left,lt_div_iff₀ hT]
  apply hs _ a T ha.1 ha.2 ht
  apply ((mul_le_mul_of_nonneg_right hpow hT.le).trans he).trans
  exact mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_inter_left _ (scalar r hx))
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) (by norm_num)

#print axioms lower
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
