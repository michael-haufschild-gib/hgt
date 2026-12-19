import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.VisitSpacing

/-!
# Typical waits for low-spread returns are doubly exponential

From an origin a', a fit of spread R at error ε comes within time w only if some fit date
lies in [a', a' + w]. A maximal δ-separated family F of fit dates is δ-dense among them, so
these origins lie in the union of the intervals [f - w - δ, f + δ], f ∈ F, of total length
at most |F|(w + 2δ). The separated-visit bound |F|δ < b(T - a + w + δ) then bounds the
measure of such origins in [a, T] by b(w + 2δ)(T - a + w + δ)/δ. With b just above 2^{-q}
and w = 2^{q/2}δ, all but a share of order 2^{-q/2} of origins wait longer than 2^{q/2}δ
for the next fit of spread K - 2r, where q is of order 2^{r/2}.
-/

open Filter MeasureTheory Set Topology
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

variable {n : ℕ}

/-- A finite set of reals whose distinct points are at least δ apart. -/
def IsSeparated (δ : ℝ) (F : Finset ℝ) : Prop := ∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|

/-- If the δ-separated finite subsets of S have bounded size, a δ-separated subset of maximal
size is δ-dense in S. -/
theorem exists_separated_dense {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ S → IsSeparated δ F → F.card ≤ N) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S ∧ IsSeparated δ F ∧ ∀ s ∈ S, ∃ f ∈ F, |s-f| < δ := by
  classical
  have hne : ({k | ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S ∧ IsSeparated δ F ∧ F.card = k} :
      Set ℕ).Nonempty :=
    ⟨0, ∅, by simp, fun t ht => absurd ht (Finset.notMem_empty t), rfl⟩
  have hbdd : BddAbove {k | ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S ∧ IsSeparated δ F ∧ F.card = k} :=
    ⟨N, by rintro k ⟨F, hFS, hFs, rfl⟩; exact hN F hFS hFs⟩
  obtain ⟨F, hFS, hFs, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hFS, hFs, fun s hs => ?_⟩
  by_contra h
  push Not at h
  have hsF : s ∉ F := fun hsF => by
    have := h s hsF
    rw [sub_self, abs_zero] at this
    linarith
  have hsep : IsSeparated δ (insert s F) := by
    intro t ht u hu htu
    rw [Finset.mem_insert] at ht hu
    rcases ht with rfl | ht <;> rcases hu with rfl | hu
    · exact absurd rfl htu
    · exact h u hu
    · rw [abs_sub_comm]
      exact h t ht
    · exact hFs t ht u hu htu
  have hle := le_csSup hbdd ⟨insert s F, by rw [Finset.coe_insert]; exact insert_subset hs hFS,
    hsep, rfl⟩
  rw [Finset.card_insert_of_notMem hsF, ← hcard] at hle
  omega

/-- δ-separated fit dates in [a, T] number at most ⌈(T - a + δ)/δ⌉. -/
theorem card_le_of_separated (H : selfAdjoint (Register n)) {R : ℕ} {ε δ a T : ℝ}
    (hδ : 0 < δ) (hT : a ≤ T) {F : Finset ℝ} (hF : (F : Set ℝ) ⊆ spreadVisitSet H R ε ∩ Icc a T)
    (hs : IsSeparated δ F) : F.card ≤ ⌈(T-a+δ)/δ⌉₊ := by
  have h1 := card_mul_le_of_separated H hδ (fun t ht => hF ht) hs
  have h2 : volume.real (spreadVisitSet H R (ε+‖H.val‖*(δ/2)) ∩ Icc (a-δ/2) (T+δ/2)) ≤
      T-a+δ := by
    calc _ ≤ volume.real (Icc (a-δ/2) (T+δ/2)) :=
          measureReal_mono inter_subset_right measure_Icc_lt_top.ne
      _ = T-a+δ := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have h3 : (F.card:ℝ) ≤ (T-a+δ)/δ := by
    rw [le_div_iff₀ hδ]
    linarith
  exact_mod_cast h3.trans (Nat.le_ceil _)

/-- Origins in [a, T] from which a fit of spread R at error ε occurs within time w. -/
def earlyOrigins (H : selfAdjoint (Register n)) (R : ℕ) (ε w a T : ℝ) : Set ℝ :=
  {a' | a' ∈ Icc a T ∧ ∃ s ∈ Icc a' (a'+w), s ∈ spreadVisitSet H R ε}

/-- **Early origins sit next to a separated family of fits.** -/
theorem measureReal_earlyOrigins_le (H : selfAdjoint (Register n)) (R : ℕ) {ε δ w a T : ℝ}
    (hδ : 0 < δ) (hw : 0 ≤ w) (hT : a ≤ T) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ spreadVisitSet H R ε ∩ Icc a (T+w) ∧ IsSeparated δ F ∧
      volume.real (earlyOrigins H R ε w a T) ≤ F.card*(w+2*δ) := by
  obtain ⟨F, hFS, hFs, hdense⟩ := exists_separated_dense hδ
    (fun F hF hs => card_le_of_separated H hδ (by linarith : a ≤ T+w) hF hs)
  refine ⟨F, hFS, hFs, ?_⟩
  have hsub : earlyOrigins H R ε w a T ⊆ ⋃ f ∈ F, Icc (f-w-δ) (f+δ) := by
    rintro a' ⟨⟨ha1, ha2⟩, s, ⟨hs1, hs2⟩, hsv⟩
    obtain ⟨f, hf, hfs⟩ := hdense s ⟨hsv, by linarith, by linarith⟩
    rw [abs_lt] at hfs
    exact mem_iUnion₂.mpr ⟨f, hf, by linarith, by linarith⟩
  have hbig : (⋃ f ∈ F, Icc (f-w-δ) (f+δ)) ⊆ Icc (a-w-δ) (T+w+δ) := by
    intro x hx
    obtain ⟨f, hf, hx1, hx2⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, hfa, hfT⟩ := hFS hf
    exact ⟨by linarith, by linarith⟩
  calc volume.real (earlyOrigins H R ε w a T)
      ≤ volume.real (⋃ f ∈ F, Icc (f-w-δ) (f+δ)) :=
        measureReal_mono hsub (measure_ne_top_of_subset hbig measure_Icc_lt_top.ne)
    _ ≤ ∑ f ∈ F, volume.real (Icc (f-w-δ) (f+δ)) := measureReal_biUnion_finset_le _ _
    _ = ∑ f ∈ F, (w+2*δ) := Finset.sum_congr rfl fun f _ => by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
    _ = F.card*(w+2*δ) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Typical waits.** If R + 2r ≤ K, q ≥ 1, ‖H‖δ ≤ ε and 64q² + 2 ≤ 2^r(1 - 9ε²), then for
every b > 2^{-q} and w ≥ 0, in all long windows [a, T] the origins with a fit of spread R
within time w have measure below b(w + 2δ)(T - a + w + δ)/δ. -/
theorem eventually_earlyOrigins_lt (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R r q : ℕ}
    (h : R+2*r ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hqr : 64*(q:ℝ)^2+2 ≤ 2^r*(1-9*ε^2))
    {δ : ℝ} (hδ : 0 < δ) (hHδ : ‖H.val‖*δ ≤ ε) {w : ℝ} (hw : 0 ≤ w) (a : ℝ) {b : ℝ}
    (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, volume.real (earlyOrigins H R ε w a T)*δ < b*(w+2*δ)*(T-a+w+δ) := by
  have hev := eventually_card_separated_lt H hmax h hq hqr hδ hHδ a hb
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

/-- **Doubly exponential typical waits on the Gaussian chain.** Almost surely, on every prefix
of K sites, under the hypotheses of `eventually_earlyOrigins_lt`: in long windows the origins
with a fit of spread R within time w have measure below b(w + 2δ)(T - a + w + δ)/δ. -/
theorem gaussian_low_spread_typical_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R r q : ℕ, R+2*r ≤ N → 1 ≤ q → ∀ ε : ℝ, 64*(q:ℝ)^2+2 ≤ 2^r*(1-9*ε^2) →
        ∀ δ : ℝ, 0 < δ → ‖H.val‖*δ ≤ ε → ∀ w : ℝ, 0 ≤ w → ∀ a b : ℝ, (1/2:ℝ)^q < b →
          ∀ᶠ T : ℝ in atTop,
            volume.real (earlyOrigins H R ε w a T)*δ < b*(w+2*δ)*(T-a+w+δ) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H R r q h hq ε hqr δ hδ hHδ w hw a b hb
  exact eventually_earlyOrigins_lt H (hω k) h hq hqr hδ hHδ hw a hb

#print axioms gaussian_low_spread_typical_wait

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
