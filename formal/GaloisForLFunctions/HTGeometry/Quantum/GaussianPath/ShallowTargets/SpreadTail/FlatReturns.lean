import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.FlatMoment
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.TypicalWait

/-!
# Returns to spread R are spaced exp(c 2^{K-R}) apart

The two-site tail of the spread deficit fed into the separated-visit and covering bounds.
If R + 2 ≤ K, ‖H‖δ ≤ ε and 512 q 2^R ≤ 2^K (1 - 18ε²), then in long windows the ε-fits of
spread R that are δ apart number less than b(T - a + δ)/δ for every b > 2^{-q}, and the
origins with such a fit within time w have measure below b(w + 2δ)(T - a + w + δ)/δ. With q of
order 2^{K-R}: mean spacing at least 2^q δ and typical waits longer than 2^{q/2} δ, doubly
exponential in K - R, and of order exp(c 2^K) at bounded spread.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

variable {n : ℕ}

/-- **Separated fits from a tail bound.** If ‖H‖δ ≤ ε and the (3ε/2)-fits of spread R occupy
eventually less than b of the windows [a - δ/2, T], then in all long windows [a, T] every
δ-separated family of ε-fit dates of spread R has fewer than b(T - a + δ)/δ members. -/
theorem eventually_card_separated_lt_of_tail (H : selfAdjoint (Register n)) {R : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hHδ : ‖H.val‖*δ ≤ ε) (a : ℝ) {b : ℝ}
    (htail : ∀ᶠ T : ℝ in atTop, spreadFraction H R (3*ε/2) (a-δ/2) T < b) :
    ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ) := by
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

/-- **Early origins from separated fits.** If in all long windows every δ-separated family of
ε-fits of spread R has fewer than b(T - a + δ)/δ members, then for every w ≥ 0 the origins in
[a, T] with a fit within time w have measure below b(w + 2δ)(T - a + w + δ)/δ. -/
theorem eventually_earlyOrigins_lt_of_card (H : selfAdjoint (Register n)) {R : ℕ} {ε δ w : ℝ}
    (hδ : 0 < δ) (hw : 0 ≤ w) (a : ℝ) {b : ℝ}
    (hev : ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ)) :
    ∀ᶠ T : ℝ in atTop, volume.real (earlyOrigins H R ε w a T)*δ < b*(w+2*δ)*(T-a+w+δ) := by
  filter_upwards [(tendsto_atTop_add_const_right atTop w tendsto_id).eventually hev,
    eventually_ge_atTop a] with T hT hTa
  simp only [id] at hT
  obtain ⟨F, hFS, hFs, hmeas⟩ := measureReal_earlyOrigins_le H R (ε := ε) hδ hw hTa
  have hcard := hT F (fun t ht => hFS ht) hFs
  have hw2 : 0 < w+2*δ := by linarith
  calc volume.real (earlyOrigins H R ε w a T)*δ ≤ F.card*(w+2*δ)*δ :=
        mul_le_mul_of_nonneg_right hmeas hδ.le
    _ = (F.card*δ)*(w+2*δ) := by ring
    _ < b*(T+w-a+δ)*(w+2*δ) := mul_lt_mul_of_pos_right hcard hw2
    _ = b*(w+2*δ)*(T-a+w+δ) := by ring

/-- **Mean spacing of returns to spread R.** If R + 2 ≤ K, q ≥ 1, ‖H‖δ ≤ ε and
512 q 2^R ≤ 2^K (1 - 18ε²), then in all long windows [a, T] every δ-separated family of
ε-fit dates of spread R has fewer than b(T - a + δ)/δ members, for every b > 2^{-q}. -/
theorem eventually_card_separated_lt_flat (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R q : ℕ}
    (h : R+2 ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hqR : 512*(q:ℝ)*2^R ≤ 2^n*(1-18*ε^2))
    {δ : ℝ} (hδ : 0 < δ) (hHδ : ‖H.val‖*δ ≤ ε) (a : ℝ) {b : ℝ} (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ) := by
  have hqR' : 512*(q:ℝ)*2^R ≤ 2^n*(1-8*(3*ε/2)^2) := by
    have : (1:ℝ)-8*(3*ε/2)^2 = 1-18*ε^2 := by ring
    rw [this]
    exact hqR
  exact eventually_card_separated_lt_of_tail H hδ hHδ a
    (spreadFraction_eventually_lt_two_site H hmax h hq hqR' (a-δ/2) hb)

/-- **Typical waits for returns to spread R.** Under the hypotheses of
eventually_card_separated_lt_flat, for every w ≥ 0 the origins in [a, T] with a fit of spread
R within time w have measure below b(w + 2δ)(T - a + w + δ)/δ in all long windows. -/
theorem eventually_earlyOrigins_lt_flat (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R q : ℕ}
    (h : R+2 ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hqR : 512*(q:ℝ)*2^R ≤ 2^n*(1-18*ε^2))
    {δ : ℝ} (hδ : 0 < δ) (hHδ : ‖H.val‖*δ ≤ ε) {w : ℝ} (hw : 0 ≤ w) (a : ℝ) {b : ℝ}
    (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, volume.real (earlyOrigins H R ε w a T)*δ < b*(w+2*δ)*(T-a+w+δ) :=
  eventually_earlyOrigins_lt_of_card H hδ hw a
    (eventually_card_separated_lt_flat H hmax h hq hqR hδ hHδ a hb)

/-- **Returns to spread R on the Gaussian chain.** Almost surely, on every prefix of K sites:
if R + 2 ≤ K, q ≥ 1, 512 q 2^R ≤ 2^K (1 - 18ε²) and ‖H‖δ ≤ ε, then in long windows every
δ-separated family of ε-fit dates of spread R has fewer than b(T - a + δ)/δ members, and the
origins with such a fit within time w ≥ 0 have measure below b(w + 2δ)(T - a + w + δ)/δ, for
every b > 2^{-q}. -/
theorem gaussian_spread_returns_flat :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R q : ℕ, R+2 ≤ N → 1 ≤ q → ∀ ε : ℝ, 512*(q:ℝ)*2^R ≤ 2^N*(1-18*ε^2) →
        ∀ δ : ℝ, 0 < δ → ‖H.val‖*δ ≤ ε → ∀ w : ℝ, 0 ≤ w → ∀ a b : ℝ, (1/2:ℝ)^q < b →
          (∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
            (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ)) ∧
          ∀ᶠ T : ℝ in atTop,
            volume.real (earlyOrigins H R ε w a T)*δ < b*(w+2*δ)*(T-a+w+δ) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H R q h hq ε hqR δ hδ hHδ w hw a b hb
  exact ⟨eventually_card_separated_lt_flat H (hω k) h hq hqR hδ hHδ a hb,
    eventually_earlyOrigins_lt_flat H (hω k) h hq hqR hδ hHδ hw a hb⟩

#print axioms gaussian_spread_returns_flat

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
