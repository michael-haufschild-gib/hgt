import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Convolution
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Occupation

/-! # Comparing every moving time window to phase volume at fixed resolution -/

open MeasureTheory Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def point (E : I → ℝ) (r : I) :=
  finiteClockPhasePoint (projectiveFrequency (fun i => -E i) r)

/-- All buffered targets are tested on the same record. The multiplier
accounts for both smoothing the target and possible slow harmonics. -/
def Comparison (K : ℕ) (E : I → ℝ) (r : I) (b δ : ℝ) : Prop :=
  ∀ (A : Set ℝ) (B : Set (UnitAddTorus {i // i ≠ r})), MeasurableSet A → MeasurableSet B →
    (∀ t ∈ A, ∀ x, (∀ i, x i ∈ patch δ) → point E r t + x ∈ B) →
    ∀ u T, window K ≤ T →
      volume.real (A ∩ Icc u (u+T)) ≤ b^(Fintype.card I-1)*volume.real B*T

private theorem clock_mode (E : I → ℝ) (r : I) (m : {i // i ≠ r} → ℤ) (c : ℂ) (t : ℝ) :
    (c * UnitAddTorus.mFourier m (point E r t)).re = tone c (frequency E r m) t := by
  rw [point,mFourier_finiteClockPhasePoint,Complex.ofReal_mul,tone,frequency]
  congr 3
  ring

theorem eventual_comparison {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ {I : Type} [Fintype I] [DecidableEq I] (E : I → ℝ),
      Fintype.card I = 2^K → Separated K (2^K) E → ∃ r : I, Comparison K E r b δ := by
  classical
  have hh : ∀ᶠ c : ℝ in 𝓝 1, c^2 < b :=
    (show ContinuousAt (fun c : ℝ => c^2) 1 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hb)
  obtain ⟨c,hc,hsq⟩ := (eventually_mem_nhdsWithin.and (hh.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1)))).exists
  change 1 < c at hc
  have hc' := zero_lt_one.trans hc
  obtain ⟨M,hM⟩ := majorant hc hδ
  filter_upwards [eventual_slow_price M hc,eventually_ge_atTop 20] with K hK h20
  intro J _ _ E hJ hsep
  let D : ℕ := 2^K
  obtain ⟨r,hr⟩ := retained_anchor hsep hJ (by omega) (Nat.two_pow_pos _)
  let F := {i // i ≠ r}
  have hF : Fintype.card F = D-1 := by
    dsimp only [F,D]
    rw [Fintype.card_subtype_compl (fun i => i = r), Fintype.card_subtype_eq,hJ]
  refine ⟨r,?_⟩
  intro A B ha hm ht u T hw
  let μ := c^Fintype.card F*volume.real B
  let w (m : F → ℤ) := ((c^Fintype.card F:ℝ):ℂ)*coef M B m
  have hμ : 0 ≤ μ := mul_nonneg (by positivity) measureReal_nonneg
  have hc₁ (m) (_ : m ∈ band F M) : ‖w m‖ ≤ μ := by
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : 0 ≤ c^Fintype.card F)]
    exact mul_le_mul_of_nonneg_left (coef_bound ..) (by positivity)
  have hdom (t : ℝ) : A.indicator (fun _ => (1:ℝ)) t ≤
      μ + ∑ m ∈ band F M, tone (w m) (frequency E r m) t := by
    have h := hM B hm (point E r t) (t ∈ A) (ht t)
    simp only [clock_mode] at h
    apply le_trans _ (le_add_of_nonneg_left hμ)
    by_cases ht' : t ∈ A
    · rw [indicator_of_mem ht']
      rwa [if_pos ht'] at h
    rw [indicator_of_notMem ht']
    rwa [if_neg ht'] at h
  have hcount : (band F M).card ≤ (2*(204800*D)+1)^(D-1) := by
    rw [card_band,hF]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hK.2.1) _) _
  have hT := (window_pos K).trans_le hw
  have hpay := pay_fourier h20 rfl hcount hw
  have hslow : ((slow E r K D M).card:ℝ) + 2 ≤ c^(D-1) := by
    apply le_trans _ hK.2.2
    exact_mod_cast Nat.add_le_add_right (hr M hK.1) 2
  have hpow : (((slow E r K D M).card:ℝ)+2)*μ ≤ b^(Fintype.card J-1)*volume.real B := by
    apply (mul_le_mul_of_nonneg_right hslow hμ).trans
    unfold μ
    rw [hF,←mul_assoc,hJ,←mul_pow,←pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq.le _) measureReal_nonneg
  exact (duration (band F M) w (frequency E r) ha hμ hc₁ hdom (half_pos (margin_pos K (Nat.two_pow_pos K))) hT hpay u).trans
    (mul_le_mul_of_nonneg_right hpow hT.le)

#print axioms eventual_comparison
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
