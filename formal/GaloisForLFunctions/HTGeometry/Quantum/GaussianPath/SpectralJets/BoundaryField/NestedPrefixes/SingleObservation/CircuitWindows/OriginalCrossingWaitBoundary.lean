import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.PrecisionDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.DisjointSectors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingProfile.Slack
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.Precision.Scale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Passage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ElapsedWindow.InitialAscent
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FirstCrossing
import GaloisForLFunctions.HTGeometry.DiagonalRotationCompiler
import GaloisForLFunctions.HTGeometry.ObserverProfileStability
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.GaussianSmallBallLowerBound

/-!
# Wait Obstructions and Subdivided Excursion Laws from the Larger Chain's Own First Crossing

This module establishes the structural boundary for chronological first returns at fixed error
`1/10` anchored directly at a prefix Hamiltonian's own first `(P, 9/80)` crossing `prefixCrossing k`:

1. `original_crossing_forecast_dichotomy`: zero-delay exterior grids hit `prefixCrossing k` almost
   surely eventually; relaxing the exterior grid tolerance to `1/8` still certifies `(2^D, 2^(D^C)]`
   `1/10`-waits, yet `positive_sixth_power_sector` forces every uniform cutoff `N` on that grid to
   satisfy `1 ≤ N` and `(2^K - 2) * log 2 - C₀ * K^2 ≤ 6 * log N`.
2. `octahedralIsing_strongCoupling_periodic_return`: inside the strong-coupling box `[1/20, 4]`,
   an `SO(3)`-rotated diagonal Ising Hamiltonian `octahedralCoords n` has all couplings in
   `{1/3, 1/√3} ⊆ [1/3, 3/5]` and exact `2πℤ`-periodicity, creating a polynomial Gaussian `0`-gate
   return cube whose normalized log-probability in dimension `2^(n+2)` tends to `0` along every
   integer schedule `m_n` with `(n + 2) * log (m_n + 1) / 2^(n+2) → 0`.
3. `reflected_first_wait_sandwich_and_ramp_trap`: the elapsed wait `Δ = crossingWait n P s x` obeys
   a deterministic bidirectional `(1/80, 17/80)` sandwich and `r`-harmonic reflected pockets of
   width `2σ`, while on almost every Gaussian draw the initial ramp separates
   `σ_{P/2, 1/80} + localCrossingWidth K < σ_{P, 9/80}` and realizes a pre-crossing `(1/80, 9/80)`
   window of width `localCrossingWidth K`.
4. `gaussian_original_crossing_elapsed_clock_excursions`: on every subdivided positive-budget
   elapsed-wait clock `σ_k + n * ((v_s - σ_k) / m)` (`s ≤ P / 2`, `1 ≤ m`), tick `m` is the exact
   `IsLeast` `(s, 1/10)`-return while outside at most `2 * (1/2)^D` of ticks every budget `r ≤ P`
   simultaneously obeys `firstVisit H t_n r (1/10) - t_n ∈ Ioc (2^D) (2^(D^C))` and
   `InReturnExcursion H P r t_n (2^D) (2^(D^C))`.
5. `gaussian_original_crossing_precision_and_corridor_wait`: directly on prefix `K = k + 3` from
   `prefixCrossing k ω` (with no smaller prefix), deterministic precisions `δ_k ∈ (0, 1/(k+1)]`
   give `(2^D, (σ_k + 1) * (⌈2π/ε⌉₊ + 1)^(D - 1)]` waits through budget `(D - 3) / 16` alongside
   fixed-`1/10` `(2^(γ K), 2^(D^C)]` waits through `P - ⌊2^(α K)⌋₊`, while stacking `2^(D / 2)`
   exterior blocks excludes `Δ_s ∈ [d_k, d_k + 2^(D / 2) * 2^D]` and transfers fixed-`1/10`
   `(2^D, 2^(D^C)]` waits from `prefixCrossing k ω` across the corridor
   `[d_k, d_k + (2^(D / 2) - 1) * 2^D]`.
-/

open Filter Set MeasureTheory ProbabilityTheory Topology Matrix Real
open scoped Matrix.Norms.L2Operator ENNReal

namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation

open PrescribedTimes PrescribedTimes.ShortWindows PrecisionReturns SharpOccupation
open ReturnExcursions ReturnExcursions.ElapsedWindow
open LocalPatches LocalPatches.CrossingProfile AdaptiveSampling
open private window_bound unit_overhead from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ReturnWindows
open private initial_sublevel from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ElapsedWindow.InitialAscent
open private conjugate_path from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.PathConjugation

noncomputable section

private abbrev Reg (N : ℕ) := SharpOccupation.Register N

private def prefixShellSelfAdjoint (ω : PathPauliDisorder) (k : ℕ) : selfAdjoint (Reg (k + 3)) :=
  ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩

private def prefixDisorderCoords (n : ℕ) (ω : PathPauliDisorder) : PrefixIndex n → ℝ :=
  fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)

/-! ## Section 1: Abstract Measure, Arithmetic, and Operator Helpers -/

/-- A shifted interval inside `[-1, 1]` carries at least the standard Gaussian unit-interval
density floor times its length. -/
private theorem gaussianReal_shifted_Icc_lower {c ρ : ℝ}
    (hlo : -1 ≤ c - ρ) (hhi : c + ρ ≤ 1) :
    ENNReal.ofReal (gaussianDensityFloor * (2 * ρ)) ≤
      ProbabilityTheory.gaussianReal 0 1 (Icc (c - ρ) (c + ρ)) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
    withDensity_apply _ measurableSet_Icc]
  have hfloor : ∀ x ∈ Icc (c - ρ) (c + ρ),
      ENNReal.ofReal gaussianDensityFloor ≤ ProbabilityTheory.gaussianPDF 0 1 x := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal (gaussianPDFReal_ge_floor ?_)
    rw [abs_le]
    exact ⟨by linarith only [hlo, hx.1], by linarith only [hhi, hx.2]⟩
  have hmono : ∫⁻ _ in Icc (c - ρ) (c + ρ), ENNReal.ofReal gaussianDensityFloor
      ≤ ∫⁻ x in Icc (c - ρ) (c + ρ), ProbabilityTheory.gaussianPDF 0 1 x :=
    setLIntegral_mono' measurableSet_Icc hfloor
  refine le_trans ?_ hmono
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul gaussianDensityFloor_pos.le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Product Gaussian lower bound on a shifted coordinate cube inside `[-1, 1]^ι`. -/
private theorem measure_pi_gaussian_shifted_cube_lower {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hlo : ∀ i, -1 ≤ c i - ρ) (hhi : ∀ i, c i + ρ ≤ 1) :
    ((2 * gaussianDensityFloor) * ρ) ^ Fintype.card ι ≤
      (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).real
        (univ.pi fun i => Icc (c i - ρ) (c i + ρ)) := by
  let μ := Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1
  haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let Q : Set (ι → ℝ) := univ.pi fun i => Icc (c i - ρ) (c i + ρ)
  have hbase : 0 ≤ gaussianDensityFloor * (2 * ρ) :=
    mul_nonneg gaussianDensityFloor_pos.le (by linarith only [hρ0])
  have hstep : ENNReal.ofReal (((2 * gaussianDensityFloor) * ρ) ^ Fintype.card ι) ≤ μ Q := by
    dsimp only [μ, Q]
    rw [Measure.pi_pi]
    have hprod : ∏ _i : ι, ENNReal.ofReal (gaussianDensityFloor * (2 * ρ)) ≤
        ∏ i : ι, ProbabilityTheory.gaussianReal 0 1 (Icc (c i - ρ) (c i + ρ)) :=
      Finset.prod_le_prod' fun i _ => gaussianReal_shifted_Icc_lower (hlo i) (hhi i)
    refine le_trans (le_of_eq ?_) hprod
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hbase]
    congr 1
    ring
  have hreal := ENNReal.toReal_mono (measure_ne_top μ Q) hstep
  rwa [ENNReal.toReal_ofReal (pow_nonneg (by linarith only [hbase]) _)] at hreal

/-- Every natural number `j ≤ M * L` splits into a block index `m < M` and an intra-block offset
`i ≤ L`. -/
private theorem nat_split_grid {M L j : ℕ} (hM : 0 < M) (hL : 0 < L) (hj : j ≤ M * L) :
    ∃ m : Fin M, ∃ i : Fin (L + 1), m.val * L + i.val = j := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · refine ⟨⟨j / L, (Nat.div_lt_iff_lt_mul hL).mpr hlt⟩,
      ⟨j % L, (Nat.mod_lt j hL).trans (Nat.lt_succ_self L)⟩, ?_⟩
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j L
  · refine ⟨⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, ⟨L, Nat.lt_succ_self L⟩, ?_⟩
    exact (Nat.succ_mul (M - 1) L).symm.trans (congrArg (· * L) (Nat.sub_add_cancel hM))

/-- Coordinatewise `ℓ^∞` perturbation bound for `numberedGenerator`. -/
private theorem numberedGenerator_box_le {n : ℕ} (x y : PrefixIndex n → ℝ) {δ : ℝ}
    (h : ∀ i, |x i - y i| ≤ δ) :
    ‖numberedGenerator n x - numberedGenerator n y‖ ≤ (Fintype.card (PrefixIndex n) : ℝ) * δ := by
  rw [numberedGenerator, numberedGenerator, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hsum : ∑ l : PathLabel n,
      ‖((x ((pathCoeffEquiv n).symm l) : ℂ) • finitePauliMatrix (pathWord l) -
        (y ((pathCoeffEquiv n).symm l) : ℂ) • finitePauliMatrix (pathWord l))‖ =
      ∑ i : PrefixIndex n, |x i - y i| := by
    calc
      _ = ∑ l : PathLabel n,
          |x ((pathCoeffEquiv n).symm l) - y ((pathCoeffEquiv n).symm l)| := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, norm_finitePauliMatrix, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ i : PrefixIndex n, |x i - y i| :=
        Equiv.sum_comp (pathCoeffEquiv n).symm (fun i => |x i - y i|)
  rw [hsum]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

private theorem card_prefixIndex (n : ℕ) : Fintype.card (PrefixIndex n) = 12 * n + 15 := by
  have hc : Fintype.card (ChainLabel (n + 2)) = Fintype.card (PathLabel n) :=
    (Fintype.card_congr (pathLabelEquiv n)).symm
  rw [Fintype.card_fin, hc]
  dsimp only [PathLabel]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

private theorem prefixGenerator_eq_shell (ω : PathPauliDisorder) (k : ℕ) :
    prefixGenerator (k + 1) (prefixPoint k ω) = prefixShellSelfAdjoint ω k :=
  Subtype.ext (numberedGenerator_shell (pathPauliDisorderShell ω (k + 1)))

private theorem gaussian_positive_prefix_crossing_aux :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, 0 < prefixCrossing k ω := by
  obtain ⟨_, hc⟩ := gaussian_hilbert_first_crossing
  filter_upwards [hc] with ω hw
  filter_upwards [hw] with k hk
  let K := k + 3
  let P := nearHilbertContinuousCircuitBudget K
  have hP : P ≤ 2 ^ K / (16 * (K + 1)) :=
    Nat.div_le_div_left (by omega) (by positivity)
  obtain ⟨σ, hpos, he, hpre, _⟩ := hk P hP
  have hd (u : ℝ) : pathGateDistance (k + 1) P (prefixPoint k ω) u =
      orbitCircuitDistance (prefixShellSelfAdjoint ω k) P u := by
    rw [pathGateDistance, numberedGenerator_shell]
    rfl
  have hσ := crossingOrigin_eq_of_first hpos.le ((hd σ).trans he)
    (fun u hu => (hd u).trans_lt (hpre u hu))
  change 0 < crossingOrigin (k + 1) P (9 / 80) (prefixPoint k ω)
  rwa [hσ]

/-! ## Section 2: Relaxed Exterior Grid and Cutoff Dichotomy at `prefixCrossing` -/

/-- Exterior-selected forward mesh of length `2^(2^(k+3))` at the relaxed `1/8` tolerance and
twice the near-Hilbert circuit budget. -/
def relaxedGridHit (k : ℕ) (o t : PathPauliDisorder → ℝ) : Set PathPauliDisorder :=
  let K := k + 3
  let D := 2 ^ K
  {ω | ∃ i : Fin (2 ^ D + 1), HasProjectiveCircuitApproximation K (1 / 8) (D / (32 * (K + 1)))
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
      (o ω + (t (eraseTerminal k ω) + (i.val : ℝ))))}

private theorem eventually_relaxed_frame_capacity :
    ∀ᶠ K : ℕ in atTop, frameCapacity K (2 ^ K / (32 * (K + 1))) (7 / 50) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 ^ K : ℕ)) := by
  have hlog : Real.log (1 / 16) + 32 * Real.log 2 / 32 < Real.log (1 / 4) := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num,
      show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
    linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  let m := 512
  have hm : 0 < m := by decide
  have hprice : (7 / 50 : ℝ) + 1 / 32 + 2 * Real.pi / m ≤ zeroGateArcTolerance (1 / 16) := by
    have hh := three_mul_le_arcTolerance (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
    dsimp only [m, Nat.cast_ofNat]
    linarith only [hh, Real.pi_lt_four]
  filter_upwards [positive_budget_exponent 32 (by decide) (1 / 32) (1 / 16) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hlog, eventually_ge_atTop m] with K hexp hK
  let D := 2 ^ K
  let s := 2 ^ K / (32 * (K + 1))
  let E := ((s : ℝ) + 1) * (((K + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / (1 / 32)) ^ 32) ^ s
  have hmy : (m : ℝ) * (1 / 16 : ℝ) ^ D ≤ zeroGateArcDensity D (1 / 16) := by
    have hmD : (m : ℝ) ≤ D := by exact_mod_cast hK.trans (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul hmD (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
      (Nat.sub_le D 1)) (by positivity) (Nat.cast_nonneg _)
  apply iSup_le
  intro e
  apply iSup_le
  intro V
  rw [← ENNReal.ofReal_toReal (measure_ne_top volume _)]
  apply ENNReal.ofReal_le_ofReal
  have h := UnitaryBalls.circuit_volume_bound e V s m hm (by norm_num : (0 : ℝ) < 1 / 32)
    (show (1 / 16 : ℝ) ∈ Set.Ico (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) hprice
  change _ ≤ (m : ℝ) * E * (1 / 16 : ℝ) ^ D at h
  change E * zeroGateArcDensity D (1 / 16) < (1 / 4 : ℝ) ^ D at hexp
  refine h.trans ((le_of_eq (by ring : (m : ℝ) * E * (1 / 16 : ℝ) ^ D =
    E * ((m : ℝ) * (1 / 16 : ℝ) ^ D))).trans ?_)
  exact (mul_le_mul_of_nonneg_left hmy (by dsimp only [E]; positivity)).trans hexp.le

private theorem eventually_relaxedGrid_probability :
    ∀ᶠ k : ℕ in atTop, ∀ o : PathPauliDisorder → ℝ, Measurable o →
      ∀ t : ℕ → PathPauliDisorder → ℝ, (∀ n, Measurable (t n)) →
      (∀ᵐ ω ∂pathPauliDisorderLaw, Tendsto (fun n => t n (eraseTerminal k ω)) atTop atTop) →
      ∀ᶠ n in atTop, pathPauliDisorderLaw (relaxedGridHit k o (t n)) ≤
        ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) := by
  filter_upwards [(tendsto_add_atTop_nat 3).eventually eventually_relaxed_frame_capacity] with k hcap
  intro o ho t ht hdiv
  let K := k + 3
  let D := 2 ^ K
  let s := D / (32 * (K + 1))
  let L := 2 ^ D + 1
  let a := (1 / 4 : ℝ) ^ D
  have ha : 0 < a := pow_pos (by norm_num) _
  let A (i : Fin L) (n : ℕ) := {ω | HasProjectiveCircuitApproximation K (1 / 8) s
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
      (o ω + (t n (eraseTerminal k ω) + (i.val : ℝ))))}
  have hcell (i : Fin L) : ∀ᶠ n in atTop, pathPauliDisorderLaw (A i n) ≤ ENNReal.ofReal (2 * a) := by
    have hdate := original_circuit_capture k s (by norm_num : (1 / 8 : ℝ) < 7 / 50) o ho
      (fun n ω => t n ω + (i.val : ℝ)) (fun n => (ht n).add_const _)
      (hdiv.mono fun _ h => tendsto_atTop_add_const_right atTop _ h)
    have hh : atTop.limsup (fun n => pathPauliDisorderLaw (A i n)) < ENNReal.ofReal (2 * a) :=
      (hdate.trans hcap).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith only [ha]))
    exact (eventually_lt_of_limsup_lt hh).mono fun _ h => h.le
  have hL : (L : ℝ) ≤ 2 * (2 : ℝ) ^ D := by
    have h1 : 1 ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    dsimp only [L]
    push_cast
    linarith only [h1]
  have hscale : (L : ℝ) * (2 * a) ≤ 4 * (1 / 2 : ℝ) ^ D := by
    calc
      _ ≤ (2 * (2 : ℝ) ^ D) * (2 * a) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ D := by
        dsimp only [a]
        rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]
        ring
  filter_upwards [Filter.eventually_all.mpr hcell] with n hn
  have hgrid : relaxedGridHit k o (t n) = ⋃ i : Fin L, A i n := by
    ext ω
    change (∃ i : Fin L, ω ∈ A i n) ↔ ω ∈ ⋃ i : Fin L, A i n
    simp only [mem_iUnion]
  rw [hgrid]
  have hs := (measure_iUnion_fintype_le pathPauliDisorderLaw (fun i => A i n)).trans
    (Finset.sum_le_sum fun i _ => hn i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  refine hs.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
  exact ENNReal.ofReal_le_ofReal hscale

private theorem uniform_relaxed_exterior_threshold :
    ∀ᶠ k : ℕ in atTop, ∀ o : PathPauliDisorder → ℝ, Measurable o →
      ∃ T : ℕ, ∀ t : PathPauliDisorder → ℝ, Measurable t → (∀ ω, (T : ℝ) ≤ t ω) →
      pathPauliDisorderLaw (relaxedGridHit k o t) ≤
        ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) := by
  classical
  filter_upwards [eventually_relaxedGrid_probability] with k hk o ho
  by_contra! h
  choose t ht hbase hbad using h
  have hlim : ∀ᵐ ω ∂pathPauliDisorderLaw, Tendsto (fun n => t n (eraseTerminal k ω)) atTop atTop :=
    .of_forall fun ω => tendsto_atTop_mono (fun n => hbase n (eraseTerminal k ω))
      tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (hk o ho t ht hlim).exists
  exact (hbad n).not_ge hn

private theorem relaxed_physical_wait {k C : ℕ} (H : selfAdjoint (Reg (k + 3))) (a : ℝ)
    (hav : ∀ i : Fin (2 ^ (2 ^ (k + 3) : ℕ) + 1), ¬HasProjectiveCircuitApproximation (k + 3) (1 / 8)
      (2 ^ (k + 3) / (32 * (k + 3 + 1))) (unitaryEvolution H.val (a + (i.val : ℝ))))
    (hu : ∀ s ε, windowHits H s ε 1 ⊆ SharpOccupation.visitSet H (s + (k + 3) ^ 4) (ε + 1 / 40))
    (hk : ∀ b : ℝ, ∃ u ∈ Icc b (b + (2 : ℝ) ^ ((2 ^ (k + 3) : ℕ) ^ C)),
      HasProjectiveCircuitApproximation (k + 3) (1 / (2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) 0
        (unitaryEvolution H.val u))
    (hpay : nearHilbertContinuousCircuitBudget (k + 3) + (k + 3) ^ 4 ≤
      2 ^ (k + 3) / (32 * (k + 3 + 1)))
    (s : ℕ) (hs : s ≤ nearHilbertContinuousCircuitBudget (k + 3)) :
    PrecisionReturns.firstVisit H a s (1 / 10) - a ∈
      Ioc ((2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) ((2 : ℝ) ^ ((2 ^ (k + 3) : ℕ) ^ C)) := by
  let D := 2 ^ (k + 3)
  let v := PrecisionReturns.firstVisit H a s (1 / 10)
  have hv := PrecisionReturns.firstVisit_isLeast H a s (by norm_num : (0 : ℝ) < 1 / 10)
  have hD : 8 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k + 3 by omega)
  constructor
  · by_contra! hshort
    change v - a ≤ (2 : ℝ) ^ D at hshort
    let i : Fin (2 ^ D + 1) := ⟨⌊v - a⌋₊, Nat.lt_succ_of_le (by
      have hh := Nat.floor_mono hshort
      simpa only [show (2 : ℝ) ^ D = ((2 ^ D : ℕ) : ℝ) by norm_cast, Nat.floor_natCast] using hh)⟩
    have hlo : (i.val : ℝ) ≤ v - a := Nat.floor_le (sub_nonneg.mpr hv.1.1)
    have hhi : v - a < (i.val : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlocal : a + (i.val : ℝ) ∈ windowHits H s (1 / 10) 1 :=
      ⟨v, ⟨by linarith only [hlo], by linarith only [hhi]⟩, hv.1.2⟩
    obtain ⟨z, hz, W, hW, hfit⟩ := hu s (1 / 10) hlocal
    apply hav i
    refine ⟨z, hz, W, hW.trans ((Nat.add_le_add_right hs _).trans hpay), ?_⟩
    exact hfit.trans (by norm_num)
  · obtain ⟨u, htime, z, hz, W, hW, hfit⟩ := hk a
    have hd : (10 : ℝ) ≤ (2 : ℝ) ^ D :=
      (by norm_num : (10 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by norm_num) hD)
    have htol : 1 / (2 : ℝ) ^ D ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hd
    have hh := hv.2 ⟨htime.1, z, hz, W, hW.trans (Nat.zero_le _), hfit.trans htol⟩
    linarith only [hh, htime.2]

private theorem measurable_prefixCrossing (k : ℕ) : Measurable (prefixCrossing k) :=
  (measurable_crossingOrigin ..).comp (gaussian_pauli_prefix_coordinates_law (k + 1)).measurable

private theorem zero_delay_hits_prefixCrossing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      0 < prefixCrossing k ω ∧
      ω ∈ gridHit k (prefixCrossing k) (fun _ => 0) ∧
      ω ∈ relaxedGridHit k (prefixCrossing k) (fun _ => 0) := by
  filter_upwards [gaussian_first_crossing_local_width] with ω hω
  filter_upwards [hω] with k hk
  let K := k + 3
  let D := 2 ^ K
  let P := nearHilbertContinuousCircuitBudget K
  let u := pathPauliDisorderShell ω (k + 1)
  let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u, isSelfAdjoint_pathHamiltonian u⟩
  obtain ⟨τ, hτ, he, hprior, _⟩ := hk
  have hwpos : 0 ≤ localCrossingWidth K := by dsimp only [localCrossingWidth]; positivity
  have hd (v : ℝ) : pathGateDistance (k + 1) P (prefixPoint k ω) v =
      orbitCircuitDistance H P v := by
    unfold pathGateDistance orbitCircuitDistance
    rw [numberedGenerator_shell]
  have hσeq : prefixCrossing k ω = τ := crossingOrigin_eq_of_first (hwpos.trans hτ.le)
    ((hd τ).trans he) (fun v hv => (hd v).trans_lt (hprior v hv))
  have hσpos : 0 < prefixCrossing k ω := by
    rw [hσeq]
    exact lt_of_le_of_lt hwpos hτ
  have hfitP : HasProjectiveCircuitApproximation K (9 / 80) P
      (unitaryEvolution H.val (prefixCrossing k ω)) := by
    rw [hσeq]
    exact (hasProjectiveCircuitApproximation_iff_infDist _ P (9 / 80 : ℝ)).mpr he.le
  have hP_le : P ≤ D / (32 * (K + 1)) :=
    Nat.div_le_div_left (by omega) (by positivity)
  obtain ⟨z, hz, W, hW, hdist⟩ := hfitP
  have hgrid0 : ω ∈ gridHit k (prefixCrossing k) (fun _ => 0) := by
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, z, hz, W, hW.trans hP_le, ?_⟩
    simpa only [Nat.cast_zero, add_zero] using hdist
  have hrel0 : ω ∈ relaxedGridHit k (prefixCrossing k) (fun _ => 0) := by
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, z, hz, W, hW.trans hP_le, ?_⟩
    simpa only [Nat.cast_zero, add_zero] using hdist.trans (by norm_num)
  exact ⟨hσpos, hgrid0, hrel0⟩

/-- **Zero-delay obstruction and relaxed-cutoff dichotomy at `prefixCrossing k`.**
1. Almost surely eventually in `k`, `0 < prefixCrossing k ω` and the zero-delay mesh
   `gridHit k (prefixCrossing k) (fun _ => 0)` (hence `relaxedGridHit`) hits `ω` at `i = 0`.
2. Even on the `(1/8, 2P)`-relaxed exterior grid anchored at `prefixCrossing k`, deterministic
   thresholds `T k` certify `(2^D, 2^(D^C)]` first `1/10`-waits for every measurable exterior
   delay `t k ≥ T k`.
3. Yet for sufficiently large `k`, *every* cutoff `N : ℕ` satisfying
   `pathPauliDisorderLaw (relaxedGridHit k (prefixCrossing k) (fun _ => (N : ℝ))) ≤ 4 * (1/2)^D`
   is forced by the positive sixth-power sector to obey `1 ≤ N` and
   `((2^(k+3) : ℝ) - 2) * log 2 - C₀ * (k+3)^2 ≤ 6 * log N`. -/
theorem original_crossing_forecast_dichotomy :
    ∃ (C : ℕ) (C₀ : ℝ), 0 < C₀ ∧
      (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        0 < prefixCrossing k ω ∧
        ω ∈ gridHit k (prefixCrossing k) (fun _ => 0) ∧
        ω ∈ relaxedGridHit k (prefixCrossing k) (fun _ => 0)) ∧
      (∃ T : ℕ → ℕ, ∀ t : ℕ → PathPauliDisorder → ℝ, (∀ k, Measurable (t k)) →
        ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
          let K := k + 3
          let D := 2 ^ K
          let H : selfAdjoint (SharpOccupation.Register K) :=
            ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩
          let a := prefixCrossing k ω + t k (eraseTerminal k ω)
          (T k : ℝ) ≤ t k (eraseTerminal k ω) → ∀ s ≤ nearHilbertContinuousCircuitBudget K,
            PrecisionReturns.firstVisit H a s (1 / 10) - a ∈
              Ioc ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C))) ∧
      (∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
        pathPauliDisorderLaw (relaxedGridHit k (prefixCrossing k) (fun _ => (N : ℝ))) ≤
          ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) →
        1 ≤ N ∧ (((2 ^ (k + 3) : ℕ) : ℝ) - 2) * Real.log 2 - C₀ * ((k + 3 : ℕ) : ℝ) ^ 2 ≤
          6 * Real.log (N : ℝ)) := by
  classical
  obtain ⟨C, hC⟩ := HighPrecision.gaussian_fine_scalar_windows
  obtain ⟨C₀, hC₀, hsector⟩ := Dephasing.GappedSpin.CentralCut.FreeAxis.positive_sixth_power_sector
  refine ⟨C, C₀, hC₀, zero_delay_hits_prefixCrossing, ?_, ?_⟩
  · let good (k N : ℕ) := ∀ t : PathPauliDisorder → ℝ, Measurable t → (∀ ω, (N : ℝ) ≤ t ω) →
      pathPauliDisorderLaw (relaxedGridHit k (prefixCrossing k) t) ≤
        ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ))
    let T (k : ℕ) := if h : ∃ N, good k N then Nat.find h else 0
    refine ⟨T, ?_⟩
    intro t ht
    let f (k : ℕ) (ω : PathPauliDisorder) := max (T k : ℝ) (t k ω)
    let μ := pathPauliDisorderLaw
    haveI : IsProbabilityMeasure μ := by dsimp only [μ, pathPauliDisorderLaw]; infer_instance
    have hmass : Summable (fun k => μ.real (relaxedGridHit k (prefixCrossing k) (f k))) := by
      apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).of_norm_bounded_eventually_nat
      filter_upwards [uniform_relaxed_exterior_threshold] with k hk
      have hT : good k (T k) := by
        have hg : ∃ N, good k N := hk (prefixCrossing k) (measurable_prefixCrossing k)
        simpa only [T, dif_pos hg] using Nat.find_spec hg
      have hm := hT (f k) (measurable_const.max (ht k)) (fun _ => le_max_left ..)
      have hD : k + 2 ≤ 2 ^ (k + 3) :=
        (show k + 2 ≤ k + 3 by omega).trans (Nat.lt_two_pow_self (n := k + 3)).le
      rw [Real.norm_of_nonneg measureReal_nonneg]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
      calc
        4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ) ≤ 4 * (1 / 2 : ℝ) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hD)
            (by norm_num)
        _ = _ := by rw [pow_add]; ring
    have havoid : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ relaxedGridHit k (prefixCrossing k) (f k) := by
      apply ae_eventually_notMem
      simpa only [ofReal_measureReal (measure_ne_top μ _)] using hmass.tsum_ofReal_ne_top
    filter_upwards [havoid, gaussian_unit_hit_enlargement, hC] with ω hω hunit hupper
    filter_upwards [hω, hunit (1 / 40) (by norm_num), hupper,
      (tendsto_add_atTop_nat 3).eventually unit_overhead] with k hav hu hk hpay
    intro K D H a ha s hs
    apply relaxed_physical_wait H a _ hu hk hpay s hs
    intro i hi
    apply hav
    refine ⟨i, ?_⟩
    have htime : prefixCrossing k ω + (f k (eraseTerminal k ω) + (i.val : ℝ)) =
        a + (i.val : ℝ) := by
      dsimp only [a, f]
      rw [max_eq_right ha, add_assoc]
    rwa [htime]
  · have hsub : ∀ᶠ K : ℕ in atTop,
        0 < (((2 ^ K : ℕ) : ℝ) - 2) * Real.log 2 - C₀ * (K : ℝ) ^ 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 2
        (by norm_num : (1 : ℝ) < 2)).eventually_lt_const
        (div_pos hlog2 (by linarith only [hC₀] : 0 < 2 * C₀))
      filter_upwards [hlim, eventually_ge_atTop 4] with K hK hK4
      have hpow : (4 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ 2 ≤ 2 ^ K from Nat.pow_le_pow_right (by decide) (by omega))
      have hmul := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ K)).mp hK
      rw [div_mul_eq_mul_div] at hmul
      have hmul2 := (lt_div_iff₀ (by linarith only [hC₀] : 0 < 2 * C₀)).mp hmul
      have hcast : ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by norm_cast
      rw [hcast] at hmul2
      nlinarith only [hmul2, hpow, hlog2, hC₀]
    filter_upwards [hsector, (tendsto_add_atTop_nat 3).eventually hsub] with k hk hgap N hNbound
    let K := k + 3
    let D := 2 ^ K
    let P := nearHilbertContinuousCircuitBudget K
    let T := max (1 : ℝ) (N : ℝ)
    obtain ⟨B, E, hB, _hEm, hfloor, hprop⟩ := hk T (le_max_left 1 (N : ℝ))
    have hsubE : E ⊆ relaxedGridHit k (prefixCrossing k) (fun _ => (N : ℝ)) := by
      intro ω hω
      obtain ⟨_hstrong, _hglob, hinc⟩ := hprop ω hω
      let u := pathPauliDisorderShell ω (k + 1)
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u, isSelfAdjoint_pathHamiltonian u⟩
      have hσ0 : 0 ≤ prefixCrossing k ω := Real.sInf_nonneg fun _ hu => hu.1
      have hinit : pathGateDistance (k + 1) P (prefixPoint k ω) (prefixCrossing k ω) ≤ 9 / 80 :=
        initial_sublevel (k + 1) P (prefixPoint k ω) ⟨hσ0, le_rfl⟩
      have hfitσ : HasProjectiveCircuitApproximation K (9 / 80) P
          (unitaryEvolution H.val (prefixCrossing k ω)) := by
        rw [pathGateDistance, numberedGenerator_shell] at hinit
        exact (hasProjectiveCircuitApproximation_iff_infDist _ P (9 / 80 : ℝ)).mpr hinit
      have hNT : |(N : ℝ)| ≤ T := by
        rw [abs_of_nonneg (Nat.cast_nonneg N)]
        exact le_max_right 1 (N : ℝ)
      have hfitN : HasProjectiveCircuitApproximation K (1 / 100) B
          (unitaryEvolution H.val (N : ℝ)) := hinc (N : ℝ) hNT
      obtain ⟨z, hz, W, hW, hdist⟩ := affordable_add_time H hfitσ hfitN
      have hB' : 2 * B ≤ P := hB
      have hPB : P + B ≤ D / (32 * (K + 1)) := by
        have h2P : 2 * P ≤ D / (32 * (K + 1)) := by
          apply (Nat.le_div_iff_mul_le (by positivity : 0 < 32 * (K + 1))).mpr
          calc
            2 * P * (32 * (K + 1)) = P * (64 * (K + 1)) := by ring
            _ ≤ D := Nat.div_mul_le_self D (64 * (K + 1))
        omega
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, z, hz, W, hW.trans hPB, ?_⟩
      simpa only [Nat.cast_zero, add_zero] using hdist.trans (by norm_num)
    have hE_le : pathPauliDisorderLaw.real E ≤ 4 * (1 / 2 : ℝ) ^ D := by
      have hm := (measure_mono hsubE).trans hNbound
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rw [ENNReal.toReal_ofReal (by positivity)] at hr
      exact hr
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 (N : ℝ))
    have hexp_le : Real.exp (-C₀ * (K : ℝ) ^ 2) ≤ T ^ 6 * (4 * (1 / 2 : ℝ) ^ D) :=
      hfloor.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))
    have hlog_le : -C₀ * (K : ℝ) ^ 2 ≤ Real.log (T ^ 6 * (4 * (1 / 2 : ℝ) ^ D)) := by
      have hl := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at hl
    have hlog_rhs : Real.log (T ^ 6 * (4 * (1 / 2 : ℝ) ^ D)) =
        6 * Real.log T - (((D : ℕ) : ℝ) - 2) * Real.log 2 := by
      rw [Real.log_mul (pow_ne_zero 6 hT_pos.ne') (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by positivity),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow,
        Real.log_pow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    rw [hlog_rhs] at hlog_le
    have h6logT : (((D : ℕ) : ℝ) - 2) * Real.log 2 - C₀ * (K : ℝ) ^ 2 ≤ 6 * Real.log T := by
      linarith only [hlog_le]
    have hN1 : 1 ≤ N := by
      by_contra! hN0
      have h0 : N = 0 := by omega
      have hT1 : T = 1 := by simp [T, h0]
      rw [hT1, Real.log_one, mul_zero] at h6logT
      exact (not_le_of_gt hgap) h6logT
    have hTN : T = (N : ℝ) := max_eq_right (by exact_mod_cast hN1)
    rw [hTN] at h6logT
    exact ⟨hN1, h6logT⟩

/-! ## Section 3: Octahedral Strong-Coupling Periodic Center and Return Tube -/

private def diagUnitCoords (n : ℕ) (l : PathLabel n) : ℝ :=
  if IsDiagLabel l then 1 else 0

private def octSpinFrame : Dephasing.GappedSpin.CentralCut.FreeAxis.SpinFrame :=
  Classical.choose (Dephasing.GappedSpin.CentralCut.FreeAxis.slope_frame 1 1
    ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩)

private theorem octSpinFrame_col_two (i : Fin 3) : octSpinFrame.R i 2 = 1 / Real.sqrt 3 := by
  obtain ⟨h22, h02, h12, _⟩ := Classical.choose_spec
    (Dephasing.GappedSpin.CentralCut.FreeAxis.slope_frame 1 1
      ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩)
  change 1 / 3 ≤ octSpinFrame.R 2 2 at h22
  change octSpinFrame.R 0 2 = 1 * octSpinFrame.R 2 2 at h02
  change octSpinFrame.R 1 2 = 1 * octSpinFrame.R 2 2 at h12
  rw [one_mul] at h02 h12
  have horth := congrFun (congrFun octSpinFrame.orthogonal 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq]
    at horth
  rw [h02, h12] at horth
  have hsq : (octSpinFrame.R 2 2) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
    rw [sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [horth]
  have hnn : 0 ≤ octSpinFrame.R 2 2 := (by norm_num : (0 : ℝ) ≤ 1 / 3).trans h22
  have hz : octSpinFrame.R 2 2 = 1 / Real.sqrt 3 :=
    (sq_eq_sq₀ hnn (by positivity)).mp hsq
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact h02.trans hz
  · exact h12.trans hz
  · exact hz
  · omega

/-- Coordinates of the `SO(3)`-rotated unit diagonal Ising Hamiltonian along the `(1, 1, 1)/√3`
octahedral spin axis: every onsite field equals `1/√3` and every bond coupling equals `1/3`. -/
def octahedralCoords (n : ℕ) : PrefixIndex n → ℝ :=
  fun i => Dephasing.GappedSpin.CentralCut.FreeAxis.rotateLabels octSpinFrame.R n
    (diagUnitCoords n) (pathCoeffEquiv n i)

private theorem octahedralCoords_values (n : ℕ) (i : PrefixIndex n) :
    (octahedralCoords n i = 1 / Real.sqrt 3 ∨ octahedralCoords n i = 1 / 3) ∧
      octahedralCoords n i ∈ Icc (1 / 3 : ℝ) (3 / 5) := by
  have hsqrt_lo : (5 / 3 : ℝ) ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqrt_hi : Real.sqrt 3 ≤ 3 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hinv_lo : 1 / 3 ≤ 1 / Real.sqrt 3 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt_hi
  have hinv_hi : 1 / Real.sqrt 3 ≤ 3 / 5 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 3) hsqrt_lo
    have h53 : (1 : ℝ) / (5 / 3) = 3 / 5 := by norm_num
    rwa [h53] at h
  unfold octahedralCoords
  generalize pathCoeffEquiv n i = l
  rcases l with ⟨s, a⟩ | ⟨e, a, b⟩
  · have hval : Dephasing.GappedSpin.CentralCut.FreeAxis.rotateLabels octSpinFrame.R n
        (diagUnitCoords n) (.inl (s, a)) = 1 / Real.sqrt 3 := by
      simp only [Dephasing.GappedSpin.CentralCut.FreeAxis.rotateLabels]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp only [diagUnitCoords, IsDiagLabel, if_true, mul_one, octSpinFrame_col_two]
      · intro j _ hj
        simp only [diagUnitCoords, IsDiagLabel, if_neg hj, mul_zero]
      · simp
    rw [hval]
    exact ⟨Or.inl rfl, hinv_lo, hinv_hi⟩
  · have hval : Dephasing.GappedSpin.CentralCut.FreeAxis.rotateLabels octSpinFrame.R n
        (diagUnitCoords n) (.inr (e, a, b)) = 1 / 3 := by
      simp only [Dephasing.GappedSpin.CentralCut.FreeAxis.rotateLabels]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · rw [Finset.sum_eq_single (2 : Fin 3)]
        · simp only [diagUnitCoords, IsDiagLabel, if_true, mul_one, octSpinFrame_col_two]
          rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        · intro k _ hk
          have hne : ((2 : Fin 3), k) ≠ (2, 2) := fun h => hk (Prod.mk.inj h).2
          simp only [diagUnitCoords, IsDiagLabel, if_neg hne, mul_zero]
        · simp
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (j, k) ≠ (2, 2) := fun h => hj (Prod.mk.inj h).1
        simp only [diagUnitCoords, IsDiagLabel, if_neg hne, mul_zero]
      · simp
    rw [hval]
    exact ⟨Or.inr rfl, le_rfl, by norm_num⟩

private theorem diagUnit_evolution_two_pi_int (n : ℕ) (m : ℤ) :
    unitaryEvolution (pathHamiltonian (WithLp.toLp 2 (diagUnitCoords n) : PathShell n))
      (2 * Real.pi * (m : ℝ)) = 1 := by
  let zTerm (l : PathLabel n) (q : FiniteQubitConfiguration (Fin (n + 2))) : ℤ :=
    if IsDiagLabel l then (if 0 ≤ diagSignOf l q then 1 else -1) else 0
  have hterm (l : PathLabel n) :
      ((diagUnitCoords n l : ℝ) : ℂ) • finitePauliMatrix (pathWord l) =
        Matrix.diagonal fun q => (((zTerm l q : ℤ) : ℝ) : ℂ) := by
    by_cases hl : IsDiagLabel l
    · rw [diagUnitCoords, if_pos hl, Complex.ofReal_one, one_smul,
        finitePauliMatrix_pathWord_of_isDiag hl]
      congr 1
      funext q
      dsimp only [zTerm]
      rw [if_pos hl]
      have habs := abs_diagSignOf l q
      by_cases hq : 0 ≤ diagSignOf l q
      · rw [if_pos hq]
        rw [abs_of_nonneg hq] at habs
        simp [habs]
      · have hneg : diagSignOf l q < 0 := lt_of_not_ge hq
        rw [if_neg hq]
        rw [abs_of_neg hneg] at habs
        have hm1 : diagSignOf l q = -1 := by linarith only [habs]
        simp [hm1]
    · simp only [diagUnitCoords, zTerm, if_neg hl, Complex.ofReal_zero, zero_smul,
        Int.cast_zero]
      exact Matrix.diagonal_zero.symm
  have hdiag : pathHamiltonian (WithLp.toLp 2 (diagUnitCoords n) : PathShell n) =
      Matrix.diagonal fun q => (((∑ l : PathLabel n, zTerm l q : ℤ) : ℝ) : ℂ) := by
    rw [pathHamiltonian_eq_sum]
    rw [Finset.sum_congr rfl fun l _ => hterm l]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.sum_apply, Matrix.diagonal_apply_eq, Int.cast_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun l _ => Matrix.diagonal_apply_eq _ _
    · rw [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hxy]
      exact Finset.sum_eq_zero fun l _ => Matrix.diagonal_apply_ne _ hxy
  rw [hdiag, unitaryEvolution_diagonal_phase]
  have hphase (q : FiniteQubitConfiguration (Fin (n + 2))) :
      Complex.exp ((-(2 * Real.pi * (m : ℝ) * ((∑ l : PathLabel n, zTerm l q : ℤ) : ℝ)) : ℝ) *
        Complex.I) = 1 := by
    let Z : ℤ := ∑ l : PathLabel n, zTerm l q
    have hexp : ((-(2 * Real.pi * (m : ℝ) * (Z : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((-m * Z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I (-m * Z)
  simpa only [hphase] using (Matrix.diagonal_one :
    Matrix.diagonal (fun _ : FiniteQubitConfiguration (Fin (n + 2)) => (1 : ℂ)) = 1)

private theorem octahedral_evolution_two_pi_int (n : ℕ) (m : ℤ) :
    unitaryEvolution (numberedGenerator n (octahedralCoords n)) (2 * Real.pi * (m : ℝ)) = 1 := by
  let u_diag : PathShell n := WithLp.toLp 2 (diagUnitCoords n)
  let u_oct : PathShell n := WithLp.toLp 2
    (Dephasing.GappedSpin.CentralCut.FreeAxis.rotateLabels octSpinFrame.R n u_diag.ofLp)
  have hgen : numberedGenerator n (octahedralCoords n) = pathHamiltonian u_oct :=
    numberedGenerator_shell u_oct
  let W := AccuracyScales.TenthPlateau.prodLocalMatrix (fun _ : Fin (n + 2) => octSpinFrame.U)
  have hW : W ∈ unitary (Reg (n + 2)) :=
    AccuracyScales.TenthPlateau.prodLocalMatrix_mem_unitary _ fun _ => octSpinFrame.unitary
  let V : Matrix.unitaryGroup (Fin (n + 2) → Bool) ℂ := ⟨W, hW⟩
  have hev := unitaryEvolution_conj W (pathHamiltonian u_diag) (Unitary.isUnit_coe (U := V))
    (2 * Real.pi * (m : ℝ))
  rw [inv_eq_star_of_mem_unitary hW, conjugate_path octSpinFrame u_diag] at hev
  rw [hgen]
  dsimp only [u_oct]
  rw [hev, diagUnit_evolution_two_pi_int n m, Matrix.mul_one, hW.2]

private def strongZeroGateReturnEvent (n : ℕ) (t ε : ℝ) : Set PathPauliDisorder :=
  {ω | (∀ i, prefixDisorderCoords n ω i ∈ Icc (1 / 20 : ℝ) 4) ∧
    pathGateDistance n 0 (prefixDisorderCoords n ω) t ≤ ε}

private theorem octahedral_shortcut_mass_lower (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (m : ℤ) :
    ((gaussianDensityFloor * ε) /
        (Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ))) ^ (12 * n + 15) ≤
      pathPauliDisorderLaw.real (strongZeroGateReturnEvent n (2 * Real.pi * (m : ℝ)) ε) := by
  haveI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw
    infer_instance
  have hcard : Fintype.card (PrefixIndex n) = 12 * n + 15 := card_prefixIndex n
  have hd_pos : (15 : ℝ) ≤ ((12 * n + 15 : ℕ) : ℝ) := by
    exact_mod_cast (show 15 ≤ 12 * n + 15 by omega)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hm0 : 0 ≤ |(m : ℝ)| := abs_nonneg _
  have h6 : 6 ≤ 2 * Real.pi * (|(m : ℝ)| + 1) := by nlinarith only [hpi, hm0]
  have hden_ge : 4 ≤ 2 * Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ) := by
    nlinarith only [h6, hd_pos]
  have hden_pos : 0 < 2 * Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ) := by
    linarith only [hden_ge]
  let ρ : ℝ := ε / (2 * Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ))
  have hρ0 : 0 ≤ ρ := div_nonneg hε0.le hden_pos.le
  have hρ_qtr : ρ ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right hε1 hden_pos.le).trans
      (one_div_le_one_div_of_le (by norm_num) hden_ge)
  let Q : Set (PrefixIndex n → ℝ) :=
    univ.pi fun i => Icc (octahedralCoords n i - ρ) (octahedralCoords n i + ρ)
  have hlo (i : PrefixIndex n) : -1 ≤ octahedralCoords n i - ρ := by
    linarith only [(octahedralCoords_values n i).2.1, hρ_qtr]
  have hhi (i : PrefixIndex n) : octahedralCoords n i + ρ ≤ 1 := by
    linarith only [(octahedralCoords_values n i).2.2, hρ_qtr]
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : prefixDisorderCoords n ⁻¹' Q ⊆
      strongZeroGateReturnEvent n (2 * Real.pi * (m : ℝ)) ε := by
    intro ω hω
    refine ⟨fun i => ?_, ?_⟩
    · have hyi := hω i (mem_univ i)
      have hc := (octahedralCoords_values n i).2
      exact ⟨by linarith only [hyi.1, hc.1, hρ_qtr], by linarith only [hyi.2, hc.2, hρ_qtr]⟩
    · have hbox : ∀ i, |prefixDisorderCoords n ω i - octahedralCoords n i| ≤ ρ := fun i => by
        have hyi := hω i (mem_univ i)
        exact abs_sub_le_iff.mpr ⟨by linarith only [hyi.2], by linarith only [hyi.1]⟩
      have hgen_le := numberedGenerator_box_le (prefixDisorderCoords n ω) (octahedralCoords n) hbox
      rw [hcard] at hgen_le
      have hduhamel := norm_unitaryEvolution_sub_le
        (numberedGenerator n (prefixDisorderCoords n ω)) (numberedGenerator n (octahedralCoords n))
        (prefixGenerator n (prefixDisorderCoords n ω)).2
        (prefixGenerator n (octahedralCoords n)).2 (2 * Real.pi * (m : ℝ))
      rw [octahedral_evolution_two_pi_int n m] at hduhamel
      have habs_t : |2 * Real.pi * (m : ℝ)| = 2 * Real.pi * |(m : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hmul_cancel : 2 * Real.pi * (|(m : ℝ)| + 1) * (((12 * n + 15 : ℕ) : ℝ) * ρ) = ε := by
        dsimp only [ρ]
        rw [← mul_assoc]
        exact mul_div_cancel₀ ε hden_pos.ne'
      have hnorm_le :
          ‖unitaryEvolution (numberedGenerator n (prefixDisorderCoords n ω))
            (2 * Real.pi * (m : ℝ)) - 1‖ ≤ ε := by
        calc
          _ ≤ |2 * Real.pi * (m : ℝ)| * (((12 * n + 15 : ℕ) : ℝ) * ρ) :=
            hduhamel.trans (mul_le_mul_of_nonneg_left hgen_le (abs_nonneg _))
          _ = 2 * Real.pi * |(m : ℝ)| * (((12 * n + 15 : ℕ) : ℝ) * ρ) := by rw [habs_t]
          _ ≤ 2 * Real.pi * (|(m : ℝ)| + 1) * (((12 * n + 15 : ℕ) : ℝ) * ρ) := by
            have hnn : 0 ≤ ((12 * n + 15 : ℕ) : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ0
            nlinarith only [hpi, hnn]
          _ = ε := hmul_cancel
      apply (hasProjectiveCircuitApproximation_iff_infDist _ 0 ε).mp
      refine ⟨1, norm_one, TwoQubitCircuit.one (n + 2), le_rfl, ?_⟩
      simpa only [TwoQubitCircuit.one_eval, OneMemClass.coe_one, one_smul] using hnorm_le
  have hcube := measure_pi_gaussian_shifted_cube_lower (octahedralCoords n) hρ0 hlo hhi
  rw [hcard] at hcube
  have hpre : pathPauliDisorderLaw.real (prefixDisorderCoords n ⁻¹' Q) =
      (Measure.pi fun _ : PrefixIndex n => ProbabilityTheory.gaussianReal 0 1).real Q :=
    (gaussian_pauli_prefix_coordinates_law n).measureReal_preimage hQ_meas.nullMeasurableSet
  have hmono := measureReal_mono hsub (measure_ne_top pathPauliDisorderLaw _)
  have hbase_eq : (2 * gaussianDensityFloor) * ρ =
      (gaussianDensityFloor * ε) /
        (Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ)) := by
    dsimp only [ρ]
    calc
      (2 * gaussianDensityFloor) *
          (ε / (2 * Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ))) =
        (2 * (gaussianDensityFloor * ε)) /
          (2 * (Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ))) := by ring
      _ = (gaussianDensityFloor * ε) /
          (Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ)) :=
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  rw [hbase_eq] at hcube
  exact (hcube.trans_eq hpre.symm).trans hmono

private theorem octahedral_shortcut_rate_zero (m : ℕ → ℕ)
    (hm_lim : Tendsto (fun n : ℕ =>
      (((n + 2 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1)) / (2 : ℝ) ^ (n + 2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      Real.log (pathPauliDisorderLaw.real
        (strongZeroGateReturnEvent n (2 * Real.pi * (m n : ℝ)) (1 / 10))) /
        (2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw
    infer_instance
  let c₀ : ℝ := (gaussianDensityFloor * (1 / 10 : ℝ)) / Real.pi
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    have hfl := gaussianDensityFloor_pos
    positivity
  let lb (n : ℕ) : ℝ :=
    (((12 * n + 15 : ℕ) : ℝ) * Real.log c₀ -
      ((12 * n + 15 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1) -
      ((12 * n + 15 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ (n + 2)
  have hlb_lim : Tendsto lb atTop (𝓝 0) := by
    have hp1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one] using
        (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2)
    have hp2 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using
        (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2)
    have hp1_mul : Tendsto (fun n : ℕ => 12 * |Real.log c₀| *
        (((n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp1.const_mul (12 * |Real.log c₀|)
    have hm_mul : Tendsto (fun n : ℕ => 12 *
        ((((n + 2 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1)) / (2 : ℝ) ^ (n + 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hm_lim.const_mul 12
    have hp2_mul : Tendsto (fun n : ℕ => 144 *
        (((n + 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (n + 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp2.const_mul 144
    have ht1 : Tendsto (fun n : ℕ => (((12 * n + 15 : ℕ) : ℝ) * Real.log c₀) /
        (2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hp1_mul
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (n + 2)), mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h12 : ((12 * n + 15 : ℕ) : ℝ) ≤ 12 * ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 12 * n + 15 ≤ 12 * (n + 2) by omega)
      calc
        ((12 * n + 15 : ℕ) : ℝ) * |Real.log c₀| ≤ (12 * ((n + 2 : ℕ) : ℝ)) * |Real.log c₀| :=
          mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
        _ = 12 * |Real.log c₀| * ((n + 2 : ℕ) : ℝ) := by ring
    have ht2 : Tendsto (fun n : ℕ =>
        (((12 * n + 15 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1)) / (2 : ℝ) ^ (n + 2))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_) hm_mul
      · have hm1 : (1 : ℝ) ≤ (m n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (m n)]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hm1)) (by positivity)
      · rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hm1 : (1 : ℝ) ≤ (m n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (m n)]
        have h12 : ((12 * n + 15 : ℕ) : ℝ) ≤ 12 * ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 12 * n + 15 ≤ 12 * (n + 2) by omega)
        calc
          ((12 * n + 15 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1) ≤
              (12 * ((n + 2 : ℕ) : ℝ)) * Real.log ((m n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h12 (Real.log_nonneg hm1)
          _ = 12 * (((n + 2 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1)) := by ring
    have ht3 : Tendsto (fun n : ℕ => ((12 * n + 15 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (n + 2))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hp2_mul
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h12 : ((12 * n + 15 : ℕ) : ℝ) ≤ 12 * ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 12 * n + 15 ≤ 12 * (n + 2) by omega)
      nlinarith only [h12, Nat.cast_nonneg (α := ℝ) (12 * n + 15)]
    have hcomb := (ht1.sub ht2).sub ht3
    simpa only [sub_zero, lb, sub_div] using hcomb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlb_lim tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · have hpE := octahedral_shortcut_mass_lower n (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num) (m n : ℤ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (m n))] at hpE
    have hbase_eq : (gaussianDensityFloor * (1 / 10 : ℝ)) /
        (Real.pi * ((m n : ℝ) + 1) * ((12 * n + 15 : ℕ) : ℝ)) =
        c₀ / (((m n : ℝ) + 1) * ((12 * n + 15 : ℕ) : ℝ)) := by
      dsimp only [c₀]
      rw [div_div, mul_assoc]
    rw [hbase_eq] at hpE
    have hpos_base : 0 < c₀ / (((m n : ℝ) + 1) * ((12 * n + 15 : ℕ) : ℝ)) := by positivity
    have hlogE := Real.log_le_log (pow_pos hpos_base (12 * n + 15)) hpE
    rw [Real.log_pow, Real.log_div hc₀.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlogE
    have hlog_d : Real.log ((12 * n + 15 : ℕ) : ℝ) ≤ ((12 * n + 15 : ℕ) : ℝ) :=
      Real.log_le_self (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith only [hlogE, hlog_d, Nat.cast_nonneg (α := ℝ) (12 * n + 15)]
  · have hp_le : pathPauliDisorderLaw.real
        (strongZeroGateReturnEvent n (2 * Real.pi * (m n : ℝ)) (1 / 10)) ≤ 1 := by
      simpa only [measureReal_def, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos measureReal_nonneg hp_le) (by positivity)

/-- **Octahedral strong-coupling periodic center and sub-doubly-exponential shortcut tube.**
1. Every coordinate of `octahedralCoords n` lies in `{1/3, 1/√3} ⊆ [1/20, 4]`, and
   `unitaryEvolution (numberedGenerator n (octahedralCoords n)) (2 * π * m) = 1` for all `m : ℤ`.
2. For every `n : ℕ`, `ε ∈ (0, 1]`, and `m : ℤ`, the strong-coupling `0`-gate return event at
   time `2 * π * m` has Gaussian probability at least
   `((gaussianDensityFloor * ε) / (π * (|m| + 1) * (12 * n + 15))) ^ (12 * n + 15)`.
3. Consequently, at fixed error `1/10`, along *every* integer sequence `m : ℕ → ℕ` with
   `((n + 2) * log (m n + 1)) / 2^(n + 2) → 0`, the normalized log-probability in dimension
   `2^(n + 2)` of a `0`-gate `1/10`-return inside `[1/20, 4]^(12n + 15)` converges to `0`. -/
theorem octahedralIsing_strongCoupling_periodic_return :
    (∀ n : ℕ, (∀ i : PrefixIndex n,
        (octahedralCoords n i = 1 / Real.sqrt 3 ∨ octahedralCoords n i = 1 / 3) ∧
        octahedralCoords n i ∈ Icc (1 / 20 : ℝ) 4) ∧
      ∀ m : ℤ,
        unitaryEvolution (numberedGenerator n (octahedralCoords n)) (2 * Real.pi * (m : ℝ)) = 1) ∧
    (∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ m : ℤ,
      ((gaussianDensityFloor * ε) /
          (Real.pi * (|(m : ℝ)| + 1) * ((12 * n + 15 : ℕ) : ℝ))) ^ (12 * n + 15) ≤
        pathPauliDisorderLaw.real
          {ω | (∀ i, pathPauliDisorderShell ω n (pathCoeffEquiv n i) ∈ Icc (1 / 20 : ℝ) 4) ∧
            pathGateDistance n 0 (fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i))
              (2 * Real.pi * (m : ℝ)) ≤ ε}) ∧
    (∀ m : ℕ → ℕ,
      Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * Real.log ((m n : ℝ) + 1)) / (2 : ℝ) ^ (n + 2))
        atTop (𝓝 0) →
      Tendsto (fun n : ℕ =>
        Real.log (pathPauliDisorderLaw.real
          {ω | (∀ i, pathPauliDisorderShell ω n (pathCoeffEquiv n i) ∈ Icc (1 / 20 : ℝ) 4) ∧
            pathGateDistance n 0 (fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i))
              (2 * Real.pi * (m n : ℝ)) ≤ 1 / 10}) /
          (2 : ℝ) ^ (n + 2))
        atTop (𝓝 0)) := by
  refine ⟨?_, fun n ε hε0 hε1 m => octahedral_shortcut_mass_lower n hε0 hε1 m,
    octahedral_shortcut_rate_zero⟩
  intro n
  refine ⟨fun i => ?_, octahedral_evolution_two_pi_int n⟩
  obtain ⟨hor, hbnd⟩ := octahedralCoords_values n i
  exact ⟨hor, ⟨(by norm_num : (1 / 20 : ℝ) ≤ 1 / 3).trans hbnd.1, hbnd.2.trans (by norm_num)⟩⟩

/-! ## Section 4: Bidirectional Reflected-Ascent Sandwich and Initial-Ramp Trap -/

private theorem harmonic_return_fit {n s : ℕ} (H : selfAdjoint (Reg n)) {v e : ℝ}
    (hfit : HasProjectiveCircuitApproximation n e s (unitaryEvolution H.val v)) :
    ∀ r : ℕ, HasProjectiveCircuitApproximation n ((r : ℝ) * e) (r * s)
      (unitaryEvolution H.val ((r : ℝ) * v))
  | 0 => by
      refine ⟨1, norm_one, TwoQubitCircuit.one n, Nat.zero_le _, ?_⟩
      rw [TwoQubitCircuit.one_eval, OneMemClass.coe_one, one_smul]
      simp [unitaryEvolution]
  | r + 1 => by
      have ih := harmonic_return_fit H hfit r
      obtain ⟨z, hz, W, hW, hdist⟩ := affordable_add_time H ih hfit
      have hgate : r * s + s = (r + 1) * s := by ring
      have herr : (r : ℝ) * e + e = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
      have htime : (r : ℝ) * v + v = ((r + 1 : ℕ) : ℝ) * v := by push_cast; ring
      refine ⟨z, hz, W, hW.trans_eq hgate, ?_⟩
      rw [← htime]
      exact hdist.trans_eq herr

private theorem initial_block_at_error {n P k : ℕ} (H : selfAdjoint (Reg n)) {σ w e : ℝ}
    (hinit : ∀ u ∈ Icc 0 σ, orbitCircuitDistance H P u ≤ 9 / 80)
    (hw : HasProjectiveCircuitApproximation n e k (unitaryEvolution H.val w))
    {t : ℝ} (ht : t ∈ Icc (w - σ) (w + σ)) :
    orbitCircuitDistance H (P + k) t ≤ 9 / 80 + e := by
  by_cases h : t ≤ w
  · have hu := hinit (w - t) ⟨sub_nonneg.mpr h, by linarith only [ht.1]⟩
    have hf := (reflected_distances H hw P (w - t)).1
    rw [sub_sub_cancel, Nat.add_comm k P] at hf
    linarith only [hu, hf]
  · have hu := hinit (t - w) ⟨sub_nonneg.mpr (le_of_not_ge h), by linarith only [ht.2]⟩
    have hf := distance_add H P (t - w) hw
    rw [sub_add_cancel] at hf
    linarith only [hu, hf]

private theorem deterministic_reflected_sandwich (n P s : ℕ) (x : PrefixIndex n → ℝ) :
    let σ := crossingOrigin n P (9 / 80) x
    let Δ := crossingWait n P s x
    let v := σ + Δ
    (∀ t ∈ Icc Δ (Δ + 2 * σ), pathGateDistance n (P + s) x t ≤ 17 / 80) ∧
    (9 / 80 ≤ pathGateDistance n P x σ → ∀ j, j + s ≤ P →
      1 / 80 ≤ pathGateDistance n j x Δ) ∧
    (∀ r : ℕ, ∀ t ∈ Icc ((r : ℝ) * v - σ) ((r : ℝ) * v + σ),
      pathGateDistance n (P + r * s) x t ≤ 9 / 80 + (r : ℝ) / 10) := by
  intro σ Δ v
  have hv_fit : HasProjectiveCircuitApproximation (n + 2) (1 / 10 : ℝ) s
      (unitaryEvolution (prefixGenerator n x).val v) :=
    (hasProjectiveCircuitApproximation_iff_infDist _ s (1 / 10 : ℝ)).mpr (first_wait_fit n P s x).2
  refine ⟨reflected_initial_segment n P s x, ?_, ?_⟩
  · intro hσ j hj
    have href := (reflected_distances (prefixGenerator n x) hv_fit P σ).2 j (by omega : s + j ≤ P)
    have hv_sub : v - σ = Δ := by dsimp only [v]; ring
    rw [hv_sub] at href
    change orbitCircuitDistance (prefixGenerator n x) P σ - 1 / 10 ≤
      orbitCircuitDistance (prefixGenerator n x) j Δ at href
    change 9 / 80 ≤ orbitCircuitDistance (prefixGenerator n x) P σ at hσ
    change 1 / 80 ≤ orbitCircuitDistance (prefixGenerator n x) j Δ
    linarith only [href, hσ]
  · intro r t ht
    have hr_fit := harmonic_return_fit (prefixGenerator n x) hv_fit r
    rw [show (r : ℝ) * (1 / 10 : ℝ) = (r : ℝ) / 10 by ring] at hr_fit
    exact initial_block_at_error (prefixGenerator n x) (fun _ hu => initial_sublevel n P x hu)
      hr_fit ht

private theorem gaussian_initial_ramp_trap :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let P := nearHilbertContinuousCircuitBudget K
      let x := prefixPoint k ω
      let σ₀ := crossingOrigin (k + 1) (P / 2) (1 / 80) x
      let σ := crossingOrigin (k + 1) P (9 / 80) x
      0 < σ₀ ∧ pathGateDistance (k + 1) (P / 2) x σ₀ = 1 / 80 ∧
      σ₀ + localCrossingWidth K < σ ∧
      ∀ t ∈ Icc σ₀ (σ₀ + localCrossingWidth K), pathGateDistance (k + 1) P x t < 9 / 80 := by
  filter_upwards [gaussian_first_crossing_local_width, gaussian_local_travel_at_error]
    with ω hfirst htravel
  filter_upwards [hfirst, htravel] with k hc htr
  intro K P x σ₀ σ
  let u := pathPauliDisorderShell ω (k + 1)
  let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u, isSelfAdjoint_pathHamiltonian u⟩
  have hd (j : ℕ) (t : ℝ) : pathGateDistance (k + 1) j x t = orbitCircuitDistance H j t := by
    unfold pathGateDistance orbitCircuitDistance
    rw [numberedGenerator_shell]
  obtain ⟨τ, hτ, he, hprior, _⟩ := hc
  have hw0 : 0 ≤ localCrossingWidth K := by dsimp only [localCrossingWidth]; positivity
  have hσ_eq : σ = τ := crossingOrigin_eq_of_first (hw0.trans hτ.le)
    ((hd P τ).trans he) (fun t ht => (hd P t).trans_lt (hprior t ht))
  have hσ0 : 0 ≤ σ := by rw [hσ_eq]; exact hw0.trans hτ.le
  have hd0 : orbitCircuitDistance H (P / 2) 0 < 1 / 80 := by
    have hid : orbitCircuitDistance H (P / 2) 0 ≤ 0 := by
      apply (hasProjectiveCircuitApproximation_iff_infDist _ (P / 2) (0 : ℝ)).mp
      refine ⟨1, norm_one, TwoQubitCircuit.one K, Nat.zero_le _, ?_⟩
      rw [TwoQubitCircuit.one_eval, OneMemClass.coe_one, one_smul]
      simp [unitaryEvolution]
    linarith only [hid]
  have hdσ : 1 / 80 ≤ orbitCircuitDistance H (P / 2) σ := by
    have hmono : orbitCircuitDistance H P σ ≤ orbitCircuitDistance H (P / 2) σ := by
      obtain ⟨z, hz, C, hC, hfit⟩ :=
        (hasProjectiveCircuitApproximation_iff_infDist _ (P / 2) _).mpr le_rfl
      exact (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp
        ⟨z, hz, C, hC.trans (Nat.div_le_self P 2), hfit⟩
    rw [hσ_eq] at hmono ⊢
    linarith only [he, hmono]
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq, hτ₀_min⟩ :=
    first_level (orbitCircuitDistance_lipschitz H (P / 2)).continuous hσ0 hd0 hdσ
  have hset_eq : {t : ℝ | 0 ≤ t ∧ 1 / 80 ≤ pathGateDistance (k + 1) (P / 2) x t} =
      {t : ℝ | 0 ≤ t ∧ 1 / 80 ≤ orbitCircuitDistance H (P / 2) t} := by
    ext t
    simp only [mem_setOf_eq]
    rw [hd (P / 2) t]
  have hσ₀_eq : σ₀ = τ₀ := by
    change sInf {t : ℝ | 0 ≤ t ∧ 1 / 80 ≤ pathGateDistance (k + 1) (P / 2) x t} = τ₀
    rw [hset_eq]
    exact hτ₀_min.csInf_eq
  have hfit0 : HasProjectiveCircuitApproximation K (1 / 80) (P / 2)
      (unitaryEvolution H.val σ₀) := by
    rw [hσ₀_eq]
    exact (hasProjectiveCircuitApproximation_iff_infDist _ (P / 2) (1 / 80 : ℝ)).mpr hτ₀_eq.le
  have hsep := htr (1 / 80) (by norm_num) σ σ₀ (by rw [hσ_eq]; exact he.ge) (P / 2) le_rfl hfit0
  have hdiff_nonneg : 0 ≤ σ - σ₀ := by rw [hσ₀_eq]; exact sub_nonneg.mpr hτ₀_mem.2
  rw [abs_of_nonneg hdiff_nonneg] at hsep
  refine ⟨by rw [hσ₀_eq]; exact hτ₀_mem.1, by rw [hd, hσ₀_eq]; exact hτ₀_eq,
    by linarith only [hsep], ?_⟩
  intro t ht
  rw [hd]
  refine hprior t ⟨?_, ?_⟩
  · have h0 : 0 < σ₀ := by rw [hσ₀_eq]; exact hτ₀_mem.1
    linarith only [h0, ht.1]
  · linarith only [ht.2, hsep, hσ_eq]

/-- **Bidirectional reflected-ascent sandwich and initial-ramp separation trap.**
1. Deterministically for every prefix `x : PrefixIndex n → ℝ`, with `σ = crossingOrigin n P (9/80) x`,
   `Δ = crossingWait n P s x`, and `v = σ + Δ`:
   - `pathGateDistance n (P + s) x t ≤ 17/80` across `t ∈ [Δ, Δ + 2σ]`;
   - whenever `9/80 ≤ pathGateDistance n P x σ` and `j + s ≤ P`, `1/80 ≤ pathGateDistance n j x Δ`;
   - for every harmonic `r : ℕ`, `pathGateDistance n (P + r * s) x t ≤ 9/80 + r / 10` across
     `t ∈ [r * v - σ, r * v + σ]`.
2. Almost surely eventually in `k` (`K = k + 3`, `P = nearHilbertContinuousCircuitBudget K`), the
   earlier half-budget crossing `σ₀ = crossingOrigin (k+1) (P/2) (1/80) (prefixPoint k ω)` obeys
   `0 < σ₀`, `pathGateDistance (k+1) (P/2) x σ₀ = 1/80`, `σ₀ + localCrossingWidth K < σ`, and
   `pathGateDistance (k+1) P x t < 9/80` throughout `[σ₀, σ₀ + localCrossingWidth K]`. -/
theorem reflected_first_wait_sandwich_and_ramp_trap :
    (∀ (n P s : ℕ) (x : PrefixIndex n → ℝ),
      let σ := crossingOrigin n P (9 / 80) x
      let Δ := crossingWait n P s x
      let v := σ + Δ
      (∀ t ∈ Icc Δ (Δ + 2 * σ), pathGateDistance n (P + s) x t ≤ 17 / 80) ∧
      (9 / 80 ≤ pathGateDistance n P x σ → ∀ j, j + s ≤ P →
        1 / 80 ≤ pathGateDistance n j x Δ) ∧
      (∀ r : ℕ, ∀ t ∈ Icc ((r : ℝ) * v - σ) ((r : ℝ) * v + σ),
        pathGateDistance n (P + r * s) x t ≤ 9 / 80 + (r : ℝ) / 10)) ∧
    (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let P := nearHilbertContinuousCircuitBudget K
      let x := prefixPoint k ω
      let σ₀ := crossingOrigin (k + 1) (P / 2) (1 / 80) x
      let σ := crossingOrigin (k + 1) P (9 / 80) x
      0 < σ₀ ∧ pathGateDistance (k + 1) (P / 2) x σ₀ = 1 / 80 ∧
      σ₀ + localCrossingWidth K < σ ∧
      ∀ t ∈ Icc σ₀ (σ₀ + localCrossingWidth K), pathGateDistance (k + 1) P x t < 9 / 80) :=
  ⟨deterministic_reflected_sandwich, gaussian_initial_ramp_trap⟩

/-! ## Section 5: Subdivided Elapsed-Wait Clocks and Full Return Excursions -/

private theorem gaussian_quarter_power_three_sixteenths :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k + 3
      let D := 2 ^ N
      let H := prefixShellSelfAdjoint ω k
      ∀ a τ : ℝ, τ ≠ 0 → ∀ᶠ M : ℕ in atTop, ∀ j ≤ D / (32 * (N + 1)),
        (timeLaw a τ M).real (SharpOccupation.visitSet H j (3 / 16)) < (1 / 4 : ℝ) ^ D := by
  let x : ℝ := 1 / 16
  have hx : x ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num [x]
  have htol : 3 / 16 ≤ zeroGateArcTolerance x :=
    (by norm_num [x] : (3 / 16 : ℝ) ≤ 3 * x).trans
      (three_mul_le_arcTolerance hx.1.le (by norm_num [x]))
  have hl : Real.log x + 32 * Real.log 2 / (32 : ℕ) < Real.log (1 / 4) := by
    dsimp only [x]
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num,
      show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  filter_upwards [gaussian_hilbert_budget] with ω hw
  filter_upwards [hw 32 (by decide) x hx (1 / 4) (by norm_num) hl] with k hk
  intro N D H a τ hτ
  filter_upwards [hk a τ hτ] with M hm j hj
  refine lt_of_le_of_lt ?_ (hm j hj)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro t ⟨c, hc, C, hC, he⟩
  exact ⟨c, hc, C, hC, he.trans htol⟩

private theorem excursion_and_wait_of_not_windowHits {N D C : ℕ}
    (hD : 8 ≤ D) (H : selfAdjoint (Reg N)) (P : ℕ) {u : ℝ}
    (hu : u ∉ windowHits H P (5 / 32) ((2 : ℝ) ^ D))
    (hk : ∀ b : ℝ, ∃ t ∈ Icc b (b + (2 : ℝ) ^ (D ^ C)),
      HasProjectiveCircuitApproximation N (1 / (2 : ℝ) ^ D) 0 (unitaryEvolution H.val t))
    {r : ℕ} (hr : r ≤ P) :
    PrecisionReturns.firstVisit H u r (1 / 10) - u ∈
        Ioc ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)) ∧
      InReturnExcursion H P r u ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)) := by
  have hd10 : (10 : ℝ) ≤ (2 : ℝ) ^ D :=
    (by norm_num : (10 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by norm_num) hD)
  have htol : 1 / (2 : ℝ) ^ D ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hd10
  have hvisit (b : ℝ) : ∃ t ∈ Icc b (b + (2 : ℝ) ^ (D ^ C)),
      HasProjectiveCircuitApproximation N (1 / 10 : ℝ) 0 (unitaryEvolution H.val t) := by
    obtain ⟨t, ht, z, hz, W, hW, hfit⟩ := hk b
    exact ⟨t, ht, z, hz, W, hW, hfit.trans htol⟩
  have hwin (t : ℝ) (ht : t ∈ Icc u (u + (2 : ℝ) ^ D)) :
      1 / 8 < orbitCircuitDistance H P t := by
    have hno : ¬HasProjectiveCircuitApproximation N (5 / 32 : ℝ) P (unitaryEvolution H.val t) :=
      fun hh => hu ⟨t, ht, hh⟩
    rw [hasProjectiveCircuitApproximation_iff_infDist] at hno
    change ¬orbitCircuitDistance H P t ≤ 5 / 32 at hno
    linarith only [lt_of_not_ge hno]
  refine ⟨⟨?_, ?_⟩, excursion_of_hard_window H hr (by positivity) hvisit hwin⟩
  · have hv := PrecisionReturns.firstVisit_isLeast H u r (by norm_num : (0 : ℝ) < 1 / 10)
    by_contra! hle
    obtain ⟨z, hz, W, hW, hfit⟩ := hv.1.2
    exact hu ⟨PrecisionReturns.firstVisit H u r (1 / 10),
      ⟨hv.1.1, by linarith only [hle]⟩, z, hz, W, hW.trans hr, hfit.trans (by norm_num)⟩
  · have hv := PrecisionReturns.firstVisit_isLeast H u r (by norm_num : (0 : ℝ) < 1 / 10)
    obtain ⟨t, ht, z, hz, W, hW, hfit⟩ := hvisit u
    have hh := hv.2 ⟨ht.1, z, hz, W, hW.trans (Nat.zero_le r), hfit⟩
    linarith only [hh, ht.2]

/-- **Subdivided elapsed-wait clocks and two-sided return excursions from `prefixCrossing k`.**
On almost every infinite Gaussian chain eventually in `k` (`K = k + 3`, `D = 2^K`,
`P = nearHilbertContinuousCircuitBudget K`, `σ = prefixCrossing k ω`), for every return budget
`s ≤ P / 2` and every clock subdivision `m ≥ 1`:
- `v = firstVisit H σ s (1/10)` strictly exceeds `σ + localCrossingWidth K`, tick `m` of the clock
  `t_n = σ + n * ((v - σ) / m)` lands at the exact `IsLeast` `(s, 1/10)`-return `v`, and every
  intermediate tick `1 ≤ n < m` avoids `visitSet H s (1/10)`;
- for sufficiently large `M`, at most `2 * (1/2)^D` of the ticks in `timeLaw σ ((v - σ) / m) M`
  fail to satisfy simultaneously across all `r ≤ P` both
  `firstVisit H u r (1/10) - u ∈ Ioc (2^D) (2^(D^C))` and
  `InReturnExcursion H P r u (2^D) (2^(D^C))`. -/
theorem gaussian_original_crossing_elapsed_clock_excursions :
    ∃ C : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k + 3
      let D := 2 ^ K
      let P := nearHilbertContinuousCircuitBudget K
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩
      let σ := prefixCrossing k ω
      localCrossingWidth K < σ ∧ orbitCircuitDistance H P σ = 9 / 80 ∧
      (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t < 9 / 80) ∧
      ∀ s ≤ P / 2,
        let v := PrecisionReturns.firstVisit H σ s (1 / 10)
        σ + localCrossingWidth K < v ∧
        IsLeast {t | σ ≤ t ∧ t ∈ SharpOccupation.visitSet H s (1 / 10)} v ∧
        ∀ m : ℕ, 1 ≤ m →
          let τ := (v - σ) / (m : ℝ)
          σ + (m : ℝ) * τ = v ∧
          (∀ n : ℕ, 1 ≤ n → n < m → σ + (n : ℝ) * τ ∉ SharpOccupation.visitSet H s (1 / 10)) ∧
          ∀ᶠ M : ℕ in atTop,
            (timeLaw σ τ M).real {u : ℝ | ¬(∀ r ≤ P,
              PrecisionReturns.firstVisit H u r (1 / 10) - u ∈
                Ioc ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)) ∧
              InReturnExcursion H P r u ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)))} ≤
              2 * (1 / 2 : ℝ) ^ D := by
  obtain ⟨C, hC⟩ := HighPrecision.gaussian_fine_scalar_windows
  refine ⟨C, ?_⟩
  filter_upwards [gaussian_first_crossing_local_width, gaussian_quarter_power_three_sixteenths,
    gaussian_unit_hit_enlargement, hC] with ω hfirst hocc hunit hupper
  filter_upwards [hfirst, hocc, hunit (1 / 32) (by norm_num), hupper,
    (tendsto_add_atTop_nat 3).eventually unit_overhead] with k hcross hq hu hk hpay
  intro K D P H σ
  obtain ⟨τ_c, hτ_c, he, hprior, hnext⟩ := hcross
  have hw0 : 0 ≤ localCrossingWidth K := by dsimp only [localCrossingWidth]; positivity
  have hd (t : ℝ) : pathGateDistance (k + 1) P (prefixPoint k ω) t = orbitCircuitDistance H P t := by
    unfold pathGateDistance orbitCircuitDistance
    rw [numberedGenerator_shell]
  have hσ_eq : σ = τ_c := crossingOrigin_eq_of_first (hw0.trans hτ_c.le)
    ((hd τ_c).trans he) (fun t ht => (hd t).trans_lt (hprior t ht))
  rw [← hσ_eq] at hτ_c he hprior hnext
  refine ⟨hτ_c, he, hprior, ?_⟩
  intro s hs v
  obtain ⟨w, hw_gt, hw_min⟩ := hnext s hs
  have hv_min := PrecisionReturns.firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)
  have hvw : v = w := hv_min.unique hw_min
  rw [← hvw] at hw_gt hw_min
  refine ⟨hw_gt, hw_min, ?_⟩
  intro m hm τ
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hv_gt_σ : σ < v := by linarith only [hw_gt, hw0]
  have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hv_gt_σ) hm_pos
  have hm_tick : σ + (m : ℝ) * τ = v := by
    dsimp only [τ]
    rw [mul_div_cancel₀ _ hm_pos.ne']
    ring
  refine ⟨hm_tick, ?_, ?_⟩
  · intro n _hn1 hnm hhit
    have hn_lt_m : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
    have htick_ge : σ ≤ σ + (n : ℝ) * τ :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hτ_pos.le)
    have htick_lt : σ + (n : ℝ) * τ < v := by
      rw [← hm_tick]
      linarith only [mul_lt_mul_of_pos_right hn_lt_m hτ_pos]
    exact htick_lt.not_ge (hw_min.2 ⟨htick_ge, hhit⟩)
  · have hD : 8 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k + 3 by omega)
    have hs_unit := hu P (5 / 32)
    norm_num only [show (5 / 32 : ℝ) + 1 / 32 = 3 / 16 by norm_num] at hs_unit
    have hb (c : ℝ) := (hq c τ hτ_pos.ne').mono fun M hM => hM (P + K ^ 4) hpay
    have hwin_bound := window_bound (W := (2 : ℝ) ^ D) (by positivity) (by positivity)
      hs_unit hb σ
    have hW1 : 1 ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    filter_upwards [hwin_bound] with M hM
    have hsub : {u : ℝ | ¬(∀ r ≤ P,
        PrecisionReturns.firstVisit H u r (1 / 10) - u ∈
          Ioc ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)) ∧
        InReturnExcursion H P r u ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)))} ⊆
        windowHits H P (5 / 32) ((2 : ℝ) ^ D) := by
      intro u hu_bad
      by_contra hu_good
      exact hu_bad fun r hr => excursion_and_wait_of_not_windowHits hD H P hu_good hk hr
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hM.trans ?_)
    calc
      ((2 : ℝ) ^ D + 1) * (1 / 4 : ℝ) ^ D ≤ (2 * (2 : ℝ) ^ D) * (1 / 4 : ℝ) ^ D :=
        mul_le_mul_of_nonneg_right (by linarith only [hW1]) (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ D := by
        rw [mul_assoc, ← mul_pow]
        norm_num

/-! ## Section 6: Single-Prefix Precision Waits and Multi-Block Corridor Transfer -/

private theorem first_crossing_exponential_slack_aux {γ α : ℝ}
    (hγ : 0 ≤ γ) (hγα : γ < α) (hα : α < 1) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k + 3
      let P := nearHilbertContinuousCircuitBudget N
      let x := prefixPoint k ω
      let L := ⌊(2 : ℝ) ^ (α * (N : ℝ))⌋₊
      L ≤ P ∧ (2 : ℝ) ^ (γ * (N : ℝ)) < crossingWait (k + 1) P (P - L) x := by
  filter_upwards [gaussian_crossing_budget_profile] with ω hw
  filter_upwards [hw, (tendsto_add_atTop_nat 3).eventually (binary_compiler_envelope hγ hγα),
    (tendsto_add_atTop_nat 3).eventually (binary_compiler_envelope (hγ.trans hγα.le) hα)]
    with k hk hsmall hlarge
  intro N P x L
  let u := (2 : ℝ) ^ (α * (N : ℝ))
  let F := (2 : ℝ) ^ (5 * N.sqrt + 17)
  let T := (2 : ℝ) ^ (γ * (N : ℝ))
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by dsimp only [N]; omega)
  have hF : 128 ≤ F :=
    (show (128 : ℝ) = 2 ^ 7 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega : 7 ≤ 5 * N.sqrt + 17))
  have hu : 0 < u := rpow_pos_of_pos (by norm_num) _
  have hL : (L : ℝ) ≤ u := Nat.floor_le hu.le
  have hD : (N : ℝ) * (1 + u) * F ≤ (2 : ℝ) ^ N := by
    simpa only [one_mul, rpow_natCast] using hlarge
  have hpay : (L : ℝ) * (64 * ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ N := by
    refine le_trans ?_ hD
    have h₁ := mul_le_mul hL (show 64 * ((N : ℝ) + 1) ≤ 128 * (N : ℝ) by linarith only [hN])
      (by positivity : 0 ≤ 64 * ((N : ℝ) + 1)) hu.le
    have h₂ := mul_le_mul_of_nonneg_left hF (show 0 ≤ (N : ℝ) * (1 + u) by positivity)
    linarith only [h₁, h₂, hN]
  have hj : L ≤ P :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 64 * (N + 1))).mpr (by exact_mod_cast hpay)
  refine ⟨hj, lt_of_not_ge fun h => ?_⟩
  obtain ⟨v, hv, hh⟩ := (crossingWait_le_iff (k + 1) P (P - L) x T).mp h
  let σ := crossingOrigin (k + 1) P (9 / 80) x
  have hdist : |v - σ| ≤ T := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith only [hv.2]
  have hcost : (N : ℝ) * (1 + |v - σ|) * F ≤ u :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdist)
      (Nat.cast_nonneg N)) (by positivity : 0 ≤ F)).trans hsmall
  have huN : u ≤ (2 : ℝ) ^ N := by
    have hr := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right hα.le (Nat.cast_nonneg (α := ℝ) N))
    simpa only [one_mul, rpow_natCast] using hr
  have hvol : (N : ℝ) * (1 + |v - σ|) ≤ (2 : ℝ) ^ N :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hF] : 1 ≤ F)).trans
      (hcost.trans huN)
  obtain ⟨j, hjcost, _hup, hlo⟩ := hk (v - σ) N hvol
  have hjL : j ≤ L := Nat.le_floor (hjcost.trans hcost)
  have hdown : P - L + j ≤ P :=
    (Nat.add_le_add_left hjL (P - L)).trans_eq (Nat.sub_add_cancel hj)
  have hno := hlo (P - L) hdown
  rw [show σ + (v - σ) = v by ring] at hno
  exact hno.not_ge hh

private theorem multiblock_exterior_avoidance (o : ℕ → PathPauliDisorder → ℝ)
    (ho : ∀ k, Measurable (o k)) :
    ∃ T : ℕ → ℕ, ∀ d : ℕ → PathPauliDisorder → ℝ, (∀ k, Measurable (d k)) →
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k + 3
        let D := 2 ^ K
        let M := 2 ^ (D / 2)
        (T k : ℝ) ≤ d k (eraseTerminal k ω) →
        ∀ m : Fin M, ∀ i : Fin (2 ^ D + 1),
          ¬HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
            (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
              (o k ω + (d k (eraseTerminal k ω) + (m.val : ℝ) * (2 : ℝ) ^ D + (i.val : ℝ)))) := by
  classical
  let good (k N : ℕ) := ∀ t : PathPauliDisorder → ℝ, Measurable t → (∀ ω, (N : ℝ) ≤ t ω) →
    pathPauliDisorderLaw (gridHit k (o k) t) ≤
      ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (2 ^ (k + 3) : ℕ))
  let T (k : ℕ) := if h : ∃ N, good k N then Nat.find h else 0
  refine ⟨T, ?_⟩
  intro d hd
  let M (k : ℕ) := 2 ^ (2 ^ (k + 3) / 2)
  let f (k : ℕ) (m : Fin (M k)) (ω : PathPauliDisorder) :=
    max (T k : ℝ) (d k ω) + (m.val : ℝ) * (2 : ℝ) ^ (2 ^ (k + 3) : ℕ)
  let U (k : ℕ) := ⋃ m : Fin (M k), gridHit k (o k) (f k m)
  let μ := pathPauliDisorderLaw
  haveI : IsProbabilityMeasure μ := by dsimp only [μ, pathPauliDisorderLaw]; infer_instance
  have hsum : Summable (fun k => (μ (U k)).toReal) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_norm_bounded_eventually_nat
    filter_upwards [uniform_exterior_threshold] with k hk
    have hT : good k (T k) := by
      have hg : ∃ N, good k N := hk (o k) (ho k)
      simpa only [T, dif_pos hg] using Nat.find_spec hg
    let D := 2 ^ (k + 3)
    have hcell (m : Fin (M k)) : μ (gridHit k (o k) (f k m)) ≤
        ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ D) :=
      hT (f k m) ((measurable_const.max (hd k)).add_const _) fun ω =>
        (le_max_left ..).trans (le_add_of_nonneg_right (by positivity))
    have hu_le : μ (U k) ≤
        ENNReal.ofReal (((M k : ℕ) : ℝ) * (4 * (1 / 2 : ℝ) ^ D)) := by
      have hs := (measure_iUnion_fintype_le μ (fun m => gridHit k (o k) (f k m))).trans
        (Finset.sum_le_sum fun m _ => hcell m)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      refine hs.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_le
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine hreal.trans ?_
    have hD_split : D / 2 + (D - D / 2) = D := Nat.add_sub_of_le (Nat.div_le_self D 2)
    have hrem : k + 2 ≤ D - D / 2 := by
      have hD_even : D = 2 * 2 ^ (k + 2) := by
        change 2 ^ (k + 3) = 2 * 2 ^ (k + 2)
        rw [pow_succ']
      have hhalf : D / 2 = 2 ^ (k + 2) := by omega
      have hdiff : D - D / 2 = 2 ^ (k + 2) := by omega
      rw [hdiff]
      exact (Nat.lt_two_pow_self (n := k + 2)).le
    calc
      ((M k : ℕ) : ℝ) * (4 * (1 / 2 : ℝ) ^ D) =
          4 * ((2 : ℝ) ^ (D / 2) * (1 / 2 : ℝ) ^ (D / 2 + (D - D / 2))) := by
        dsimp only [M, D]
        push_cast
        rw [hD_split]
        ring
      _ = 4 * (1 / 2 : ℝ) ^ (D - D / 2) := by
        rw [pow_add, ← mul_assoc ((2 : ℝ) ^ (D / 2)), ← mul_pow]
        norm_num
      _ ≤ 4 * (1 / 2 : ℝ) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hrem) (by norm_num)
      _ = _ := by rw [pow_add]; ring
  have havoid : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ U k := by
    apply ae_eventually_notMem
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [havoid] with ω hω
  filter_upwards [hω] with k hk K D M hd_ge m i hhit
  apply hk
  refine mem_iUnion.mpr ⟨m, i, ?_⟩
  have htime : o k ω + (f k m (eraseTerminal k ω) + (i.val : ℝ)) =
      o k ω + (d k (eraseTerminal k ω) + (m.val : ℝ) * (2 : ℝ) ^ D + (i.val : ℝ)) := by
    dsimp only [f, D, K]
    rw [max_eq_right hd_ge]
  change HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
      (o k ω + (f k m (eraseTerminal k ω) + (i.val : ℝ))))
  rwa [htime]

private theorem multiblock_wait_consequences {k : ℕ} (ω : PathPauliDisorder) {dk : ℝ}
    (hav_c : ∀ m : Fin (2 ^ (2 ^ (k + 3) / 2)), ∀ i : Fin (2 ^ (2 ^ (k + 3)) + 1),
      ¬HasProjectiveCircuitApproximation (k + 3) (9 / 80)
        (2 ^ (k + 3) / (32 * (k + 3 + 1)))
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
          (prefixCrossing k ω + (dk + (m.val : ℝ) * (2 : ℝ) ^ (2 ^ (k + 3) : ℕ) + (i.val : ℝ)))))
    (hu : ∀ s ε, windowHits (prefixShellSelfAdjoint ω k) s ε 1 ⊆
      SharpOccupation.visitSet (prefixShellSelfAdjoint ω k) (s + (k + 3) ^ 4) (ε + 1 / 80))
    (hpay : nearHilbertContinuousCircuitBudget (k + 3) + (k + 3) ^ 4 ≤
      2 ^ (k + 3) / (32 * (k + 3 + 1)))
    {s : ℕ} (hs : s ≤ nearHilbertContinuousCircuitBudget (k + 3)) :
    PrecisionReturns.firstVisit (prefixShellSelfAdjoint ω k) (prefixCrossing k ω) s (1 / 10) -
      prefixCrossing k ω ∉
      Icc dk (dk + ((2 ^ (2 ^ (k + 3) / 2) : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) := by
  intro hmem
  let D := 2 ^ (k + 3)
  let M := 2 ^ (D / 2)
  let H := prefixShellSelfAdjoint ω k
  let σ := prefixCrossing k ω
  let v := PrecisionReturns.firstVisit H σ s (1 / 10)
  have hv := PrecisionReturns.firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)
  have hshift_nonneg : 0 ≤ v - (σ + dk) := by linarith only [hmem.1]
  have hshift_hi : v - (σ + dk) ≤ ((M * 2 ^ D : ℕ) : ℝ) := by
    push_cast
    linarith only [hmem.2]
  have hj_le : ⌊v - (σ + dk)⌋₊ ≤ M * 2 ^ D := by
    have hf := Nat.floor_mono hshift_hi
    rwa [Nat.floor_natCast] at hf
  obtain ⟨m, i, hmi⟩ := nat_split_grid (Nat.two_pow_pos (D / 2)) (Nat.two_pow_pos D) hj_le
  have hlo : ((m.val * 2 ^ D + i.val : ℕ) : ℝ) ≤ v - (σ + dk) := by
    rw [hmi]
    exact Nat.floor_le hshift_nonneg
  have hhi : v - (σ + dk) < ((m.val * 2 ^ D + i.val : ℕ) : ℝ) + 1 := by
    rw [hmi]
    exact Nat.lt_floor_add_one _
  let anchor := σ + (dk + (m.val : ℝ) * (2 : ℝ) ^ D + (i.val : ℝ))
  have hanchor_eq : anchor = σ + dk + ((m.val * 2 ^ D + i.val : ℕ) : ℝ) := by
    dsimp only [anchor]
    push_cast
    ring
  have hlocal : anchor ∈ windowHits H s (1 / 10) 1 :=
    ⟨v, ⟨by rw [hanchor_eq]; linarith only [hlo],
      by rw [hanchor_eq]; linarith only [hhi]⟩, hv.1.2⟩
  obtain ⟨z, hz, W, hW, hfit⟩ := hu s (1 / 10) hlocal
  exact hav_c m i ⟨z, hz, W, hW.trans ((Nat.add_le_add_right hs _).trans hpay),
    hfit.trans (by norm_num)⟩

private theorem multiblock_corridor_transfer {k C : ℕ} (ω : PathPauliDisorder) {dk : ℝ}
    (hav_z : ∀ m : Fin (2 ^ (2 ^ (k + 3) / 2)), ∀ i : Fin (2 ^ (2 ^ (k + 3)) + 1),
      ¬HasProjectiveCircuitApproximation (k + 3) (9 / 80)
        (2 ^ (k + 3) / (32 * (k + 3 + 1)))
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1)))
          ((0 : ℝ) + (dk + (m.val : ℝ) * (2 : ℝ) ^ (2 ^ (k + 3) : ℕ) + (i.val : ℝ)))))
    (hu : ∀ s ε, windowHits (prefixShellSelfAdjoint ω k) s ε 1 ⊆
      SharpOccupation.visitSet (prefixShellSelfAdjoint ω k) (s + (k + 3) ^ 4) (ε + 1 / 80))
    (hk_up : ∀ b : ℝ, ∃ u ∈ Icc b (b + (2 : ℝ) ^ ((2 ^ (k + 3) : ℕ) ^ C)),
      HasProjectiveCircuitApproximation (k + 3) (1 / (2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) 0
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k + 1))) u))
    (hpay : nearHilbertContinuousCircuitBudget (k + 3) + (k + 3) ^ 4 ≤
      2 ^ (k + 3) / (32 * (k + 3 + 1)))
    (hσ_mem : prefixCrossing k ω ∈
      Icc dk (dk + ((2 ^ (2 ^ (k + 3) / 2) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (k + 3) : ℕ)))
    {s : ℕ} (hs : s ≤ nearHilbertContinuousCircuitBudget (k + 3)) :
    PrecisionReturns.firstVisit (prefixShellSelfAdjoint ω k) (prefixCrossing k ω) s (1 / 10) -
      prefixCrossing k ω ∈
      Ioc ((2 : ℝ) ^ (2 ^ (k + 3) : ℕ)) ((2 : ℝ) ^ ((2 ^ (k + 3) : ℕ) ^ C)) := by
  let D := 2 ^ (k + 3)
  let M := 2 ^ (D / 2)
  let H := prefixShellSelfAdjoint ω k
  let σ := prefixCrossing k ω
  let v := PrecisionReturns.firstVisit H σ s (1 / 10)
  have hv := PrecisionReturns.firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)
  have hM_pos : 0 < M := Nat.two_pow_pos (D / 2)
  constructor
  · by_contra! hshort
    have hshift_nonneg : 0 ≤ v - dk := by linarith only [hv.1.1, hσ_mem.1]
    have hM_sub : ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ D + (2 : ℝ) ^ D = ((M * 2 ^ D : ℕ) : ℝ) := by
      have h1 : (M - 1) * 2 ^ D + 2 ^ D = M * 2 ^ D :=
        (Nat.succ_mul (M - 1) (2 ^ D)).symm.trans
          (congrArg (· * 2 ^ D) (Nat.sub_add_cancel hM_pos))
      exact_mod_cast h1
    have hshift_hi : v - dk ≤ ((M * 2 ^ D : ℕ) : ℝ) := by
      linarith only [hshort, hσ_mem.2, hM_sub]
    have hj_le : ⌊v - dk⌋₊ ≤ M * 2 ^ D := by
      have hf := Nat.floor_mono hshift_hi
      rwa [Nat.floor_natCast] at hf
    obtain ⟨m, i, hmi⟩ := nat_split_grid hM_pos (Nat.two_pow_pos D) hj_le
    have hlo : ((m.val * 2 ^ D + i.val : ℕ) : ℝ) ≤ v - dk := by
      rw [hmi]
      exact Nat.floor_le hshift_nonneg
    have hhi : v - dk < ((m.val * 2 ^ D + i.val : ℕ) : ℝ) + 1 := by
      rw [hmi]
      exact Nat.lt_floor_add_one _
    let anchor := (0 : ℝ) + (dk + (m.val : ℝ) * (2 : ℝ) ^ D + (i.val : ℝ))
    have hanchor_eq : anchor = dk + ((m.val * 2 ^ D + i.val : ℕ) : ℝ) := by
      dsimp only [anchor]
      push_cast
      ring
    have hlocal : anchor ∈ windowHits H s (1 / 10) 1 :=
      ⟨v, ⟨by rw [hanchor_eq]; linarith only [hlo],
        by rw [hanchor_eq]; linarith only [hhi]⟩, hv.1.2⟩
    obtain ⟨z, hz, W, hW, hfit⟩ := hu s (1 / 10) hlocal
    exact hav_z m i ⟨z, hz, W, hW.trans ((Nat.add_le_add_right hs _).trans hpay),
      hfit.trans (by norm_num)⟩
  · obtain ⟨u, htime, z, hz, W, hW, hfit⟩ := hk_up σ
    have hD : 8 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k + 3 by omega)
    have hd10 : (10 : ℝ) ≤ (2 : ℝ) ^ D :=
      (by norm_num : (10 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by norm_num) hD)
    have htol : 1 / (2 : ℝ) ^ D ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hd10
    have hh := hv.2 ⟨htime.1, z, hz, W, hW.trans (Nat.zero_le s), hfit.trans htol⟩
    linarith only [hh, htime.2]

/-- **Single-prefix deterministic-precision waits and multi-block `2^(D + D/2)` corridor transfer
anchored directly at `prefixCrossing k`.**
1. Directly on prefix `K = k + 3` from its own first crossing `σ = prefixCrossing k ω`:
   - deterministic precisions `δ k ∈ (0, 1/(k+1)]` satisfy `2^D < firstVisit H σ s ε - σ` and
     `firstVisit H σ s ε ≤ (σ + 1) * (⌈2π / ε⌉₊ + 1)^(D - 1)` for all `s ≤ (D - 3) / 16` and
     `ε ∈ (0, δ k]` (and `firstVisit H σ s ε - σ ≤ 2^(D^C)` whenever `1 / 2^D ≤ ε`);
   - at fixed error `1/10`, for every `0 ≤ γ < α < 1` and every `s ≤ P - ⌊2^(α K)⌋₊`,
     `firstVisit H σ s (1/10) - σ ∈ Ioc (2^(γ K)) (2^(D^C))`.
2. Deterministic thresholds `T_cross` and `T_zero` stretch exterior exclusion to `2^(D / 2)`
   contiguous `2^D`-blocks:
   - whenever `T_cross k ≤ d k (eraseTerminal k ω)`, for all `s ≤ P`,
     `firstVisit H σ s (1/10) - σ ∉ Icc (d k (eraseTerminal k ω)) (d k (eraseTerminal k ω) + 2^(D/2) * 2^D)`;
   - whenever `T_zero k ≤ d k (eraseTerminal k ω)` and
     `σ ∈ Icc (d k (eraseTerminal k ω)) (d k (eraseTerminal k ω) + (2^(D/2) - 1) * 2^D)`,
     at **fixed error `1/10`** directly from `σ = prefixCrossing k ω`,
     `∀ s ≤ P, firstVisit H σ s (1/10) - σ ∈ Ioc (2^D) (2^(D^C))`. -/
theorem gaussian_original_crossing_precision_and_corridor_wait :
    ∃ (C : ℕ) (δ : ℕ → ℝ) (T_cross T_zero : ℕ → ℕ),
      (∀ k, 0 < δ k ∧ δ k ≤ 1 / ((k : ℝ) + 1)) ∧
      (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k + 3
        let D := 2 ^ K
        let H : selfAdjoint (SharpOccupation.Register K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩
        let σ := prefixCrossing k ω
        ∀ s ≤ (D - 3) / 16, ∀ ε ∈ Ioc (0 : ℝ) (δ k),
          (2 : ℝ) ^ D < PrecisionReturns.firstVisit H σ s ε - σ ∧
          PrecisionReturns.firstVisit H σ s ε ≤
            (σ + 1) * ((⌈2 * Real.pi / ε⌉₊ + 1 : ℕ) : ℝ) ^ (D - 1) ∧
          (1 / (2 : ℝ) ^ D ≤ ε → PrecisionReturns.firstVisit H σ s ε - σ ≤ (2 : ℝ) ^ (D ^ C))) ∧
      (∀ {γ α : ℝ}, 0 ≤ γ → γ < α → α < 1 →
        ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
          let K := k + 3
          let D := 2 ^ K
          let P := nearHilbertContinuousCircuitBudget K
          let H : selfAdjoint (SharpOccupation.Register K) :=
            ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩
          let σ := prefixCrossing k ω
          let L := ⌊(2 : ℝ) ^ (α * (K : ℝ))⌋₊
          L ≤ P ∧ ∀ s ≤ P - L,
            PrecisionReturns.firstVisit H σ s (1 / 10) - σ ∈
              Ioc ((2 : ℝ) ^ (γ * (K : ℝ))) ((2 : ℝ) ^ (D ^ C))) ∧
      (∀ d : ℕ → PathPauliDisorder → ℝ, (∀ k, Measurable (d k)) →
        ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
          let K := k + 3
          let D := 2 ^ K
          let P := nearHilbertContinuousCircuitBudget K
          let H : selfAdjoint (SharpOccupation.Register K) :=
            ⟨pathHamiltonian (pathPauliDisorderShell ω (k + 1)), isSelfAdjoint_pathHamiltonian _⟩
          let σ := prefixCrossing k ω
          let dk := d k (eraseTerminal k ω)
          ((T_cross k : ℝ) ≤ dk → ∀ s ≤ P,
            PrecisionReturns.firstVisit H σ s (1 / 10) - σ ∉
              Icc dk (dk + ((2 ^ (D / 2) : ℕ) : ℝ) * (2 : ℝ) ^ D)) ∧
          ((T_zero k : ℝ) ≤ dk →
            σ ∈ Icc dk (dk + ((2 ^ (D / 2) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ D) →
            ∀ s ≤ P, PrecisionReturns.firstVisit H σ s (1 / 10) - σ ∈
              Ioc ((2 : ℝ) ^ D) ((2 : ℝ) ^ (D ^ C)))) := by
  obtain ⟨C, hC⟩ := HighPrecision.gaussian_fine_scalar_windows
  obtain ⟨δ, hδ, hlate⟩ := gaussian_first_dip_after_deadlines
    (fun k ω => prefixCrossing k ω + (2 : ℝ) ^ (2 ^ (k + 3) : ℕ))
    (fun k => (measurable_prefixCrossing k).add_const _)
  obtain ⟨T_cross, hT_cross⟩ := multiblock_exterior_avoidance prefixCrossing
    measurable_prefixCrossing
  obtain ⟨T_zero, hT_zero⟩ := multiblock_exterior_avoidance (fun _ _ => 0)
    (fun _ => measurable_const)
  refine ⟨C, δ, T_cross, T_zero, hδ, ?_, ?_, ?_⟩
  · filter_upwards [hlate, gaussian_positive_prefix_crossing_aux, hC] with ω hω hpos hupper
    filter_upwards [hω, hpos, hupper] with k hk hσ_pos hk_up
    intro K D H σ s hs ε hε
    have hH_eq : prefixGenerator (k + 1) (prefixPoint k ω) = H := prefixGenerator_eq_shell ω k
    have hdip : prefixCrossing k ω + (2 : ℝ) ^ D < prefixDip k s ε ω := hk hσ_pos s hs ε hε
    unfold prefixDip at hdip
    rw [hH_eq] at hdip
    have hv := PrecisionReturns.firstVisit_isLeast H σ s hε.1
    refine ⟨by linarith only [hdip], ?_, ?_⟩
    · have hD_pos : 0 < D := Nat.two_pow_pos K
      let e : (Fin K → Bool) ≃ Fin ((D - 1) + 1) := (Fintype.equivFin _).trans
        (finCongr (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega))
      let Q : ℕ := ⌈2 * Real.pi / ε⌉₊
      obtain ⟨u, hu, z, hz, W, hW, hfit⟩ := projective_operator_zero_gate_return_after e H σ Q
      have htol : 2 * Real.pi / (Q + 1 : ℝ) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have hQ : 2 * Real.pi / ε ≤ (Q : ℝ) := Nat.le_ceil _
        have hQ' := (div_le_iff₀ hε.1).mp hQ
        linarith only [hQ', hε.1]
      have habs : |σ| = σ := abs_of_pos hσ_pos
      rw [habs] at hu
      have hvisit_u : u ∈ PrecisionReturns.visitSet H σ s ε :=
        ⟨by linarith only [hu.1], z, hz, W, hW.trans (Nat.zero_le s), hfit.trans htol⟩
      exact (hv.2 hvisit_u).trans (by exact_mod_cast hu.2)
    · intro hε_ge
      obtain ⟨u, htime, z, hz, W, hW, hfit⟩ := hk_up σ
      have hh := hv.2 ⟨htime.1, z, hz, W, hW.trans (Nat.zero_le s), hfit.trans hε_ge⟩
      linarith only [hh, htime.2]
  · intro γ α hγ hγα hα
    filter_upwards [first_crossing_exponential_slack_aux hγ hγα hα, hC] with ω hslack hupper
    filter_upwards [hslack, hupper] with k hk hk_up
    intro K D P H σ L
    obtain ⟨hLP, hwait⟩ := hk
    refine ⟨hLP, fun s hs => ⟨?_, ?_⟩⟩
    · have hant := crossingWait_antitone (j := P) hs (prefixPoint k ω)
      have heq_wait : crossingWait (k + 1) P s (prefixPoint k ω) =
          PrecisionReturns.firstVisit H σ s (1 / 10) - σ := by
        dsimp only [crossingWait]
        rw [prefixGenerator_eq_shell ω k]
        rfl
      exact (hwait.trans_le hant).trans_eq heq_wait
    · have hv := PrecisionReturns.firstVisit_isLeast H σ s (by norm_num : (0 : ℝ) < 1 / 10)
      obtain ⟨u, htime, z, hz, W, hW, hfit⟩ := hk_up σ
      have hD : 8 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k + 3 by omega)
      have hd10 : (10 : ℝ) ≤ (2 : ℝ) ^ D :=
        (by norm_num : (10 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by norm_num) hD)
      have htol : 1 / (2 : ℝ) ^ D ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hd10
      have hh := hv.2 ⟨htime.1, z, hz, W, hW.trans (Nat.zero_le s), hfit.trans htol⟩
      linarith only [hh, htime.2]
  · intro d hd
    filter_upwards [hT_cross d hd, hT_zero d hd, gaussian_unit_hit_enlargement, hC]
      with ω hcr hzr hunit hupper
    filter_upwards [hcr, hzr, hunit (1 / 80) (by norm_num), hupper,
      (tendsto_add_atTop_nat 3).eventually unit_overhead] with k hav_c hav_z hu hk_up hpay
    intro K D P H σ dk
    exact ⟨fun hdk _s hs => multiblock_wait_consequences ω (hav_c hdk) hu hpay hs,
      fun hdk hσ_mem _s hs => multiblock_corridor_transfer ω (hav_z hdk) hu hk_up hpay hσ_mem hs⟩

#print axioms original_crossing_forecast_dichotomy
#print axioms octahedralIsing_strongCoupling_periodic_return
#print axioms reflected_first_wait_sandwich_and_ramp_trap
#print axioms gaussian_original_crossing_elapsed_clock_excursions
#print axioms gaussian_original_crossing_precision_and_corridor_wait

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
