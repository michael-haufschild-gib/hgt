import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.FlatRecords
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.TypicalWait
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.PhysicalRates

/-!
# The spread plateau and its returns on every finite record

The returns to the identity are fits of spread zero. On records of length 2 · 2^{D^c} from
any origin their fraction exceeds l^D for every l below the physical arc (finite-record
identity rates). Contribution FlatRecords bounds the fraction of fits of spread R ≤ K - 11 by
2^{-2^{K-9}} on records of length 2^{1100 K³ D}, again from any origin. So on every long
enough record the occupation of every sub-maximal spread lies in (l^D, 2^{-2^{K-9}}].

The origins of a record from which a fit of spread R comes within time w sit next to a
maximal δ-separated family of fits, so their measure is at most the separated-return bound
times w + 2δ. With w = 2^{2^{K-10}} δ, all but 9 · 2^{-2^{K-10}} of the origins of every
long record wait longer than 2^{2^{K-10}} δ for the next fit of spread R.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadTail UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

variable {n : ℕ}

/-- **Early origins on every record.** Under the hypotheses of the record returns bound, the
origins in [u, u + T] with a fit of spread R within time w have measure at most
2^{-2^{K-9}} (T + w + δ)(w + 2δ)/δ. -/
theorem spread_record_early_origins (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (hsep : SpectralJets.PrunedSpectrum.Separated n (2^n) H.2.isHermitian.eigenvalues)
    (hn : 2^15 ≤ n) {R : ℕ} (hR : R+11 ≤ n) {ε δ w : ℝ} (hε : ε^2 ≤ 1/144) (hδ : 0 < δ)
    (hHδ : ‖H.val‖*δ ≤ ε) (hw : 0 ≤ w) (u T : ℝ)
    (hT : SpectralJets.PrunedSpectrum.window n ≤ T) :
    volume.real (earlyOrigins H R ε w u (u+T)) ≤ (1/2:ℝ)^(2^(n-9))*(T+w+δ)*(w+2*δ)/δ := by
  have hT0 : 0 < T := (SpectralJets.PrunedSpectrum.window_pos n).trans_le hT
  obtain ⟨F, hFS, hFs, hvol⟩ := measureReal_earlyOrigins_le H R hδ hw (by linarith : u ≤ u+T)
  have hF : ∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc u (u+(T+w)) := fun t ht => by
    rw [← add_assoc]
    exact hFS ht
  have hc := spread_record_returns H hmax hsep hn hR hε hδ hHδ u (T+w) (by linarith) hF hFs
  have hc' : (F.card:ℝ) ≤ (1/2:ℝ)^(2^(n-9))*(T+w+δ)/δ := by
    rw [le_div_iff₀ hδ]
    linarith
  calc volume.real (earlyOrigins H R ε w u (u+T)) ≤ F.card*(w+2*δ) := hvol
    _ ≤ (1/2:ℝ)^(2^(n-9))*(T+w+δ)/δ*(w+2*δ) :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
    _ = _ := by ring

/-- With w = 2^{2^{K-10}} δ and δ ≤ 1, the early origins of a record of length
T ≥ 2^{1100 K³ 2^K} occupy at most 9 · 2^{-2^{K-10}} T. -/
theorem spread_record_typical_wait (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (hsep : SpectralJets.PrunedSpectrum.Separated n (2^n) H.2.isHermitian.eigenvalues)
    (hn : 2^15 ≤ n) {R : ℕ} (hR : R+11 ≤ n) {ε δ : ℝ} (hε : ε^2 ≤ 1/144) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hHδ : ‖H.val‖*δ ≤ ε) (u T : ℝ)
    (hT : SpectralJets.PrunedSpectrum.window n ≤ T) :
    volume.real (earlyOrigins H R ε ((2:ℝ)^(2^(n-10))*δ) u (u+T)) ≤
      9*(1/2:ℝ)^(2^(n-10))*T := by
  set M : ℝ := (2:ℝ)^(2^(n-10)) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hT0 : 0 < T := (SpectralJets.PrunedSpectrum.window_pos n).trans_le hT
  have hh := spread_record_early_origins H hmax hsep hn hR hε hδ hHδ
    (by positivity : (0:ℝ) ≤ M*δ) u T hT
  have hsq : (1/2:ℝ)^(2^(n-9)) = ((1/2:ℝ)^(2^(n-10)))^2 := by
    rw [← pow_mul]
    congr 1
    rw [show n-9 = (n-10)+1 by omega, pow_succ]
  have hinv : (1/2:ℝ)^(2^(n-10)) = M⁻¹ := by rw [hM, one_div, inv_pow]
  have hMT : M*δ ≤ T := by
    have h1 : M ≤ SpectralJets.PrunedSpectrum.window n := by
      unfold SpectralJets.PrunedSpectrum.window
      rw [hM]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h2 : 2^(n-10) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2^n ≤ 1100*n^3*2^n := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    calc M*δ ≤ M*1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ T := by rw [mul_one]; exact h1.trans hT
  have hT1 : 1 ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  refine hh.trans ?_
  rw [hsq, hinv]
  have hMpos : 0 < M := by positivity
  rw [div_le_iff₀ hδ]
  have hA : T+M*δ+δ ≤ 3*T := by linarith
  have hB : M*δ+2*δ ≤ 3*M*δ := by nlinarith
  calc (M⁻¹)^2*(T+M*δ+δ)*(M*δ+2*δ) ≤ (M⁻¹)^2*(3*T)*(3*M*δ) := by
        gcongr
    _ = 9*M⁻¹*T*δ*(M⁻¹*M) := by ring
    _ = 9*M⁻¹*T*δ := by rw [inv_mul_cancel₀ hMpos.ne', mul_one]

/-- **Two-sided spread occupation on every record of the Gaussian chain.** For some c, almost
surely: for 0 < ε ≤ 1/8 and 0 < l below the physical arc of ε, for all large K, every record
[u, u + T] with T ≥ max(2 · 2^{D^c}, 2^{1100 K³ D}) has, for every R ≤ K - 11, a fraction of fit
dates of spread R in (l^D, 2^{-2^{K-9}}]. -/
theorem gaussian_spread_records_two_sided :
    ∃ c : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε : ℝ, 0 < ε → ε^2 ≤ 1/64 →
      ∀ l : ℝ, 0 < l → l < physicalArc ε → ∀ᶠ k : ℕ in atTop,
        let N := k+3
        let D : ℕ := 2^N
        let H : selfAdjoint (Register N) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
        ∀ R : ℕ, R+11 ≤ N → ∀ u T : ℝ,
          max (2*(2:ℝ)^(D^c)) (SpectralJets.PrunedSpectrum.window N) ≤ T →
            l^D < spreadFraction H R ε u (u+T) ∧
              spreadFraction H R ε u (u+T) ≤ (1/2:ℝ)^(2^(N-9)) := by
  obtain ⟨c, hc⟩ := FiniteRecords.gaussian_finite_physical_rates_full
  refine ⟨c, ?_⟩
  filter_upwards [hc, gaussian_spread_records_flat] with ω hrate hflat
  intro ε hε0 hε l hl hlx
  have hε2 : ε ∈ Ioo (0:ℝ) 2 := ⟨hε0, by nlinarith⟩
  have hx1 : physicalArc ε < 1 := (FiniteRecords.physicalArc_full hε2).1.2
  filter_upwards [hrate (fun n => n^0) (polynomial_subcritical 0) ε hε2 l 1 hl hlx hx1, hflat]
    with k hk hk2
  intro N D H R hR u T hT
  have hTG : 2*(2:ℝ)^(D^c) ≤ T := (le_max_left _ _).trans hT
  have hTW : SpectralJets.PrunedSpectrum.window N ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := (SpectralJets.PrunedSpectrum.window_pos N).trans_le hTW
  have hlow := ((hk 0 (Nat.zero_le _) u).1 T hTG).1
  have hup := hk2.1 R hR ε hε u T hTW
  refine ⟨hlow.trans_le ?_, ?_⟩
  · unfold visitFraction spreadFraction
    exact div_le_div_of_nonneg_right (measureReal_mono
      (inter_subset_inter_left _ (visitSet_zero_subset H R ε))
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) (by linarith)
  · unfold spreadFraction
    rw [show u+T-u = T by ring, div_le_iff₀ hT0]
    exact hup

/-- **Typical waits on every record of the Gaussian chain.** Almost surely, for all large K:
for R ≤ K - 11, ε ≤ 1/12, 0 < δ ≤ 1 with ‖H‖δ ≤ ε, every record [u, u + T] with
T ≥ 2^{1100 K³ 2^K} has at most 9 · 2^{-2^{K-10}} T origins from which a fit of spread R
comes within time 2^{2^{K-10}} δ. -/
theorem gaussian_spread_records_typical_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R : ℕ, R+11 ≤ N → ∀ ε δ : ℝ, ε^2 ≤ 1/144 → 0 < δ → δ ≤ 1 → ‖H.val‖*δ ≤ ε →
        ∀ u T : ℝ, SpectralJets.PrunedSpectrum.window N ≤ T →
          volume.real (earlyOrigins H R ε ((2:ℝ)^(2^(N-10))*δ) u (u+T)) ≤
            9*(1/2:ℝ)^(2^(N-10))*T := by
  filter_upwards [SpectralJets.PrunedSpectrum.gaussian_separation,
    gaussian_path_all_prefixes_maximally_projective] with ω hw hs
  filter_upwards [hw, eventually_ge_atTop (2^15)] with k hk hk15
  intro N H R hR ε δ hε hδ hδ1 hHδ u T hT
  exact spread_record_typical_wait H (hs k) hk (by omega) hR hε hδ hδ1 hHδ u T hT

/-- **The second law for the spread, on finite records.** For some c, almost surely: for
0 < ε ≤ 1/12 and 0 < l below the physical arc of ε, for all large K (D = 2^K, G = 2 · 2^{D^c},
W = 2^{1100 K³ D}):
* plateau: every record of length at least max(G, W), from any origin, spends a fraction in
  (l^D, 2^{-2^{K-9}}] of its time within ε of unitaries of spread R, for every R ≤ K - 11;
* returns, upper side: from every origin u a fit of spread 0, hence of every spread, occurs in
  [u, u + G];
* returns, typical lower side: for 0 < δ ≤ 1 with ‖H‖δ ≤ ε, all but 9 · 2^{-2^{K-10}} T of the
  origins of every record of length T ≥ W wait longer than 2^{2^{K-10}} δ for the next fit of
  spread R ≤ K - 11.
So the first return from a typical origin is at a time of order exp(exp(Θ(K))) on both sides. -/
theorem gaussian_spread_second_law :
    ∃ c : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε : ℝ, 0 < ε → ε ≤ 1/12 →
      ∀ l : ℝ, 0 < l → l < physicalArc ε → ∀ᶠ k : ℕ in atTop,
        let N := k+3
        let D : ℕ := 2^N
        let H : selfAdjoint (Register N) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
        (∀ R : ℕ, R+11 ≤ N → ∀ u T : ℝ,
          max (2*(2:ℝ)^(D^c)) (SpectralJets.PrunedSpectrum.window N) ≤ T →
            l^D < spreadFraction H R ε u (u+T) ∧
              spreadFraction H R ε u (u+T) ≤ (1/2:ℝ)^(2^(N-9))) ∧
        (∀ R : ℕ, ∀ u : ℝ, ∃ t ∈ Icc u (u+2*(2:ℝ)^(D^c)), t ∈ spreadVisitSet H R ε) ∧
        ∀ R : ℕ, R+11 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖H.val‖*δ ≤ ε →
          ∀ u T : ℝ, SpectralJets.PrunedSpectrum.window N ≤ T →
            volume.real (earlyOrigins H R ε ((2:ℝ)^(2^(N-10))*δ) u (u+T)) ≤
              9*(1/2:ℝ)^(2^(N-10))*T := by
  obtain ⟨c, hc⟩ := FiniteRecords.gaussian_finite_physical_rates_full
  refine ⟨c, ?_⟩
  filter_upwards [hc, gaussian_spread_records_flat, gaussian_spread_records_typical_wait]
    with ω hrate hflat hwait
  intro ε hε0 hε l hl hlx
  have hε2 : ε ∈ Ioo (0:ℝ) 2 := ⟨hε0, by linarith⟩
  have hε64 : ε^2 ≤ 1/64 := by nlinarith
  have hε144 : ε^2 ≤ 1/144 := by nlinarith
  have hx1 : physicalArc ε < 1 := (FiniteRecords.physicalArc_full hε2).1.2
  filter_upwards [hrate (fun n => n^0) (polynomial_subcritical 0) ε hε2 l 1 hl hlx hx1, hflat,
    hwait] with k hk hk2 hk3
  intro N D H
  have hG : ∀ u T : ℝ, 2*(2:ℝ)^(D^c) ≤ T → l^D < visitFraction H 0 ε u (u+T) :=
    fun u T hT => ((hk 0 (Nat.zero_le _) u).1 T hT).1
  refine ⟨fun R hR u T hT => ?_, fun R u => ?_, fun R hR δ hδ hδ1 hHδ u T hT =>
    hk3 R hR ε δ hε144 hδ hδ1 hHδ u T hT⟩
  · have hTG : 2*(2:ℝ)^(D^c) ≤ T := (le_max_left _ _).trans hT
    have hTW : SpectralJets.PrunedSpectrum.window N ≤ T := (le_max_right _ _).trans hT
    have hT0 : 0 < T := (SpectralJets.PrunedSpectrum.window_pos N).trans_le hTW
    refine ⟨(hG u T hTG).trans_le ?_, ?_⟩
    · unfold visitFraction spreadFraction
      exact div_le_div_of_nonneg_right (measureReal_mono
        (inter_subset_inter_left _ (visitSet_zero_subset H R ε))
        (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) (by linarith)
    · unfold spreadFraction
      rw [show u+T-u = T by ring, div_le_iff₀ hT0]
      exact hk2.1 R hR ε hε64 u T hTW
  · have hpos := (pow_pos hl D).trans (hG u _ le_rfl)
    by_contra hno
    push Not at hno
    have hempty : visitSet H 0 ε ∩ Icc u (u+2*(2:ℝ)^(D^c)) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun ht htI => hno t htI (visitSet_zero_subset H R ε ht)
    unfold visitFraction at hpos
    rw [hempty, measureReal_empty, zero_div] at hpos
    exact lt_irrefl _ hpos

#print axioms gaussian_spread_records_two_sided
#print axioms gaussian_spread_records_typical_wait
#print axioms gaussian_spread_second_law

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
