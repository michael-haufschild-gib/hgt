import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Lag
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Gaussian

/-! # Entangling gates on exponential time records

Grouping visits only by their paid circuits avoids a continuous
net for the K independent spin rotations. The second net covers
sparse approximants to the lags within each group. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open DiagonalSynthesis MeasureTheory Filter Set
open SpectralJets.MomentResponse.FiniteDates SpectralJets.MomentResponse.Exponential
variable {K s d : ℕ}

private theorem one_cell (hd : 3 ≤ d) (H : selfAdjoint (Register K)) {δ : ℝ}
    (hδ : 0 < δ) (he : rich d H.2.isHermitian.eigenvalues δ)
    {F : Finset ℂ} {G : Finset (Basis K)} (hf : phases F) (hg : covers G s)
    (V : Basis K) (hlag : ∀ a ∈ cell H V, ∀ t ∈ cell H V, t-a ∈ compressed H s)
    (u T : ℝ) (ht : 0 < T) (hp : 2*((4:ℝ)^d)^2 ≤ T*δ) :
    volume.real (cell H V ∩ Icc u (u+T)) ≤
      ((F.card:ℝ)*(G.card:ℝ)) * (volumeFactor d*T) := by
  rcases (cell H V).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,empty_inter,measureReal_empty]
    unfold volumeFactor
    positivity
  let A := compressed H s ∩ Icc (-a+u) (-a+u+T)
  have hsub : cell H V ∩ Icc u (u+T) ⊆ (fun t => -a+t) ⁻¹' A := by
    rintro t ⟨h,hl,hr⟩
    exact ⟨by simpa only [sub_eq_add_neg,add_comm t] using hlag a ha t h,
      add_le_add_right hl _,by rw [add_assoc]; exact add_le_add_right hr _⟩
  have hm := measurePreserving_add_left (volume : Measure ℝ) (-a)
  have hmap := Measure.le_map_apply (μ:=volume) hm.measurable.aemeasurable A
  rw [hm.map_eq] at hmap
  have hfin : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  exact (ENNReal.toReal_mono hfin ((measure_mono hsub).trans hmap)).trans
    (compressed_duration hd H hδ he hf hg (-a+u) T ht hp)

theorem occupation (hK : 401 ≤ K) (hd : d ≤ K) (H : selfAdjoint (Register K)) {δ : ℝ}
    (hδ : 0 < δ) (he : rich d H.2.isHermitian.eigenvalues δ)
    {F : Finset ℂ} (hf : phases F) (hF : 128*(F.card+1) ≤ d)
    (hlag : ∀ V : Basis K, ∀ a ∈ cell H V, ∀ t ∈ cell H V,
      t-a ∈ compressed H (allowance K d))
    (u T : ℝ) (ht : 0 < T) (hp : 2*((4:ℝ)^d)^2 ≤ T*δ) :
    volume.real (visits H (allowance K d) (1/10) ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(d/8)*T := by
  obtain ⟨G,hg,hcard⟩ := small_net hK hd (le_refl (allowance K d))
  let A (v : ↥G) := cell H v.val ∩ Icc u (u+T)
  have hsub : visits H (allowance K d) (1/10) ∩ Icc u (u+T) ⊆ ⋃ v : ↥G, A v := by
    rintro t ⟨hv,hm⟩
    obtain ⟨v,hv'⟩ := Set.mem_iUnion.mp (cells_cover H hg hv)
    exact Set.mem_iUnion.mpr ⟨v,hv',hm⟩
  have hfin : volume (⋃ v : ↥G, A v) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iUnion_subset fun _ => Set.inter_subset_right) measure_Icc_lt_top.ne
  apply (measureReal_mono hsub hfin).trans ((measureReal_iUnion_fintype_le A).trans _)
  have hh (v : ↥G) : volume.real (A v) ≤
      ((F.card:ℝ)*(G.card:ℝ)) * (volumeFactor d*T) :=
    one_cell (by omega) H hδ he hf hg _ (hlag _) u T ht hp
  apply (sum_le_sum fun v _ => hh v).trans
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hc : (F.card:ℝ)*((G.card:ℝ)*G.card)*volumeFactor d ≤ 1/(2:ℝ)^(d/8) := by
    apply le_trans _ (combined_price hF)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hcard) (by positivity))
      (by unfold volumeFactor; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc ht.le)
  exact le_of_eq (by ring)

theorem gaussian_frame_tiers :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      ∀ j < Nat.log 2 K, let d := tier K j
        ∀ u T : ℝ, (K:ℝ)^(160*d) ≤ T →
          volume.real (visits H (allowance K d) (1/10) ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(d/8)*T := by
  obtain ⟨F,_,hf⟩ := scalar_net
  filter_upwards [gaussian_tiers,gaussian_lags] with ω hw hl
  filter_upwards [hw,(tendsto_add_atTop_nat 1).eventually hl,
    (tendsto_add_atTop_nat 3).eventually (depth_large.eventually
      (eventually_ge_atTop (128*(F.card+1)))),eventually_ge_atTop 401] with k hk hlag hd hk'
  intro K H j hj d u T hT
  have hK : 401 ≤ K := by dsimp [K]; omega
  obtain ⟨ha,hb,_⟩ := tier_bounds (by omega : 4 ≤ K) j
  have hc : 128*(F.card+1) ≤ d := hd.trans ha
  exact occupation hK hb H (pow_pos (radius_pos (by omega) _) _) (hk j hj) (F:=F) hf hc
    (hlag d ha) u T (lt_of_lt_of_le (by positivity) hT)
    (truncated_record (by omega) (by omega) hT)

/-- Every sufficiently long prefix of one frozen Gaussian path.
The observation interval may be chosen after the entire path. -/
theorem gaussian_free_frames :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      ∀ (u T : ℝ), (2:ℝ)^(480*K) ≤ T →
        volume.real (visits H (allowance K (depth K)) (1/10) ∩ Icc u (u+T)) ≤
          1/(2:ℝ)^(depth K/8)*T := by
  filter_upwards [gaussian_frame_tiers] with ω hw
  filter_upwards [hw,eventually_ge_atTop 1] with k hk hk'
  intro K H u T hT
  have hK : 4 ≤ K := by unfold K; omega
  have he := hk 0 (Nat.log_pos (by norm_num) (by omega))
  rw [tier,zero_add,mul_one,min_eq_right (depth_bounds hK).1] at he
  exact he u T ((horizon_le hK).trans hT)

#print axioms gaussian_frame_tiers
#print axioms occupation
#print axioms gaussian_free_frames

end
end GaloisForLFunctions.HTGeometry.ProductFrames
