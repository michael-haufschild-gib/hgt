import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.MomentTail
import GaloisForLFunctions.HTGeometry.ContinuousPlateauGrid

/-!
# Low-spread returns are doubly exponentially sparse

The evolution moves at speed at most ‖H‖, so a fit of spread R at error ε at date t is a
fit at error ε + ‖H‖δ/2 throughout (t - δ/2, t + δ/2). Fit dates that are δ apart carry
disjoint intervals of length δ inside the fit set at the larger error, so a δ-separated
family of ε-fit dates in [a, T] has at most (T - a + δ)/δ times the fraction of fit dates
at error ε + ‖H‖δ/2 in [a - δ/2, T + δ/2].

With the doubly exponential tail of the spread deficit: if R + 2r ≤ K, 64q² + 2 ≤
2^r(1 - 9ε²) and ‖H‖δ ≤ ε, then in long windows the ε-fits of spread R that are δ apart
number less than b(T - a + δ)/δ for every b > 2^{-q}: their mean spacing is at least
2^q δ. At r of order K this is a doubly exponential return time for low spread.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

variable {n : ℕ}

theorem spreadVisitSet_mono (H : selfAdjoint (Register n)) (R : ℕ) {ε ε' : ℝ} (h : ε ≤ ε') :
    spreadVisitSet H R ε ⊆ spreadVisitSet H R ε' :=
  fun _ ⟨c, hc, V, hV, hs, he⟩ => ⟨c, hc, V, hV, hs, he.trans h⟩

/-- A fit at date t is a fit at every date s, at error ε + ‖H‖|s - t|. -/
theorem mem_spreadVisitSet_of_near (H : selfAdjoint (Register n)) {R : ℕ} {ε t : ℝ}
    (ht : t ∈ spreadVisitSet H R ε) (s : ℝ) :
    s ∈ spreadVisitSet H R (ε+‖H.val‖*|s-t|) := by
  obtain ⟨c, hc, V, hV, hs, he⟩ := ht
  refine ⟨c, hc, V, hV, hs, ?_⟩
  calc ‖unitaryEvolution H.val s-c • V‖
      ≤ ‖unitaryEvolution H.val s-unitaryEvolution H.val t‖+‖unitaryEvolution H.val t-c • V‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖H.val‖*|s-t|+ε := add_le_add (norm_unitaryEvolution_time_sub_le H.2 s t) he
    _ = ε+‖H.val‖*|s-t| := add_comm _ _

/-- **Separated visits.** A δ-separated finite family of ε-fit dates in [a, T] has total
length at most the measure of the fit set at error ε + ‖H‖δ/2 in [a - δ/2, T + δ/2]. -/
theorem card_mul_le_of_separated (H : selfAdjoint (Register n)) {R : ℕ} {ε δ a T : ℝ}
    (hδ : 0 < δ) {F : Finset ℝ} (hF : ∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T)
    (hsep : ∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) :
    F.card*δ ≤ volume.real (spreadVisitSet H R (ε+‖H.val‖*(δ/2)) ∩ Icc (a-δ/2) (T+δ/2)) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → Set ℝ, J = fun t => Ioo (t-δ/2) (t+δ/2) := ⟨_, rfl⟩
  have hdisj : (F : Set ℝ).PairwiseDisjoint J := by
    intro t ht u hu htu
    rw [Function.onFun, Set.disjoint_left]
    intro s hs1 hs2
    rw [hJ, mem_Ioo] at hs1 hs2
    have h1 := hsep t ht u hu htu
    have h2 : |t-u| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hsub : (⋃ t ∈ F, J t) ⊆
      spreadVisitSet H R (ε+‖H.val‖*(δ/2)) ∩ Icc (a-δ/2) (T+δ/2) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.mp hs
    obtain ⟨hv, hI⟩ := hF t ht
    rw [hJ, mem_Ioo] at hst
    refine ⟨spreadVisitSet_mono H R ?_ (mem_spreadVisitSet_of_near H hv s), ?_, ?_⟩
    · have habs : |s-t| ≤ δ/2 := by
        rw [abs_le]
        constructor <;> linarith
      have := mul_le_mul_of_nonneg_left habs (norm_nonneg H.val)
      linarith
    · linarith [hI.1]
    · linarith [hI.2]
  have hmeas := measureReal_biUnion_finset (μ := volume) hdisj
    (fun t _ => by rw [hJ]; exact measurableSet_Ioo) (fun t _ => by rw [hJ]; exact measure_Ioo_lt_top.ne)
  have hvol (t : ℝ) : volume.real (J t) = δ := by
    rw [hJ, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc (F.card:ℝ)*δ = ∑ t ∈ F, volume.real (J t) := by
        rw [Finset.sum_congr rfl fun t _ => hvol t, Finset.sum_const, nsmul_eq_mul]
    _ = volume.real (⋃ t ∈ F, J t) := hmeas.symm
    _ ≤ _ := measureReal_mono hsub (measure_ne_top_of_subset inter_subset_right
        measure_Icc_lt_top.ne)

/-- **Mean spacing of low-spread returns.** If R + 2r ≤ K, q ≥ 1, ‖H‖δ ≤ ε and
64q² + 2 ≤ 2^r(1 - 9ε²), then in all long windows [a, T] every δ-separated family of
ε-fit dates of spread R has fewer than b(T - a + δ)/δ members, for every b > 2^{-q}. -/
theorem eventually_card_separated_lt (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R r q : ℕ}
    (h : R+2*r ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hqr : 64*(q:ℝ)^2+2 ≤ 2^r*(1-9*ε^2))
    {δ : ℝ} (hδ : 0 < δ) (hHδ : ‖H.val‖*δ ≤ ε) (a : ℝ) {b : ℝ} (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ) := by
  have hqr' : 64*(q:ℝ)^2+2 ≤ 2^r*(1-4*(3*ε/2)^2) := by
    have : (1:ℝ)-4*(3*ε/2)^2 = 1-9*ε^2 := by ring
    rw [this]
    exact hqr
  have htail := spreadFraction_eventually_lt_half_pow H hmax h hq hqr' (a-δ/2) hb
  filter_upwards [(tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually htail,
    eventually_gt_atTop a] with T hT hTa F hF hsep
  have hlen : 0 < T+δ/2-(a-δ/2) := by linarith
  have h1 := card_mul_le_of_separated H hδ hF hsep
  have h2 : volume.real (spreadVisitSet H R (ε+‖H.val‖*(δ/2)) ∩ Icc (a-δ/2) (T+δ/2)) ≤
      volume.real (spreadVisitSet H R (3*ε/2) ∩ Icc (a-δ/2) (T+δ/2)) :=
    measureReal_mono (inter_subset_inter_left _ (spreadVisitSet_mono H R (by linarith)))
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  have h3 : volume.real (spreadVisitSet H R (3*ε/2) ∩ Icc (a-δ/2) (T+δ/2)) <
      b*(T+δ/2-(a-δ/2)) := by
    have hT' : spreadFraction H R (3*ε/2) (a-δ/2) (id T+δ/2) < b := hT
    unfold spreadFraction at hT'
    rwa [id, div_lt_iff₀ hlen] at hT'
  have h4 : T+δ/2-(a-δ/2) = T-a+δ := by ring
  rw [h4] at h3
  linarith

/-- **Doubly exponential return spacing on the Gaussian chain.** Almost surely, on every
prefix of K sites: if R + 2r ≤ K, q ≥ 1, 64q² + 2 ≤ 2^r(1 - 9ε²) and ‖H‖δ ≤ ε, then
in long windows every δ-separated family of ε-fit dates of spread R has fewer than
b(T - a + δ)/δ members, for every b > 2^{-q}. -/
theorem gaussian_low_spread_returns_sparse :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R r q : ℕ, R+2*r ≤ N → 1 ≤ q → ∀ ε : ℝ, 64*(q:ℝ)^2+2 ≤ 2^r*(1-9*ε^2) →
        ∀ δ : ℝ, 0 < δ → ‖H.val‖*δ ≤ ε → ∀ a b : ℝ, (1/2:ℝ)^q < b →
          ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
            (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H R r q h hq ε hqr δ hδ hHδ a b hb
  exact eventually_card_separated_lt H (hω k) h hq hqr hδ hHδ a hb

#print axioms gaussian_low_spread_returns_sparse

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
