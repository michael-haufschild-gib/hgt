import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadPlateau.SupportedNet
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw

/-!
# At almost all late dates every fit has spread of order K

For energies without rational relations beyond the trace, a fixed unitary W
captures, at arc tolerance y < 1/2, a set of dates of density D y^(D-1). The
net of the unitaries of spread R has at most spreadNetBound points, so the
dates at which some unitary of spread R fits the evolution at error
2 sin(πx/2) have upper density at most spreadNetBound · D y^(D-1) for every
y > x. The identity has spread zero, so these dates contain the returns to the
identity, of density D x^(D-1).

When 16^R K^6 ≤ 2^K the logarithm of the net size is O(D/K⁴) = o(D). On the
Gaussian chain the fraction of fit dates is then between l^D and b^D for all
l < x < b: below spread (K - 6 log₂ K)/4 fits are as rare as returns to the
identity, to leading exponential order in D.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadPlateau
open SharpOccupation
noncomputable section

/-- Dates at which some unitary of spread R is within ε of the evolution up to a phase. -/
def spreadVisitSet {n : ℕ} (H : selfAdjoint (Register n)) (R : ℕ) (ε : ℝ) : Set ℝ :=
  {t | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ V : Register n, V ∈ unitary (Register n) ∧ HasSpread R V ∧
    ‖unitaryEvolution H.val t-c • V‖ ≤ ε}

/-- Fraction of the observation interval [a, T] at which a fit of spread R exists. -/
def spreadFraction {n : ℕ} (H : selfAdjoint (Register n)) (R : ℕ) (ε a T : ℝ) : ℝ :=
  volume.real (spreadVisitSet H R ε ∩ Icc a T)/(T-a)

/-- Upper occupation bound: the net times the capture density of one unitary. -/
theorem spreadFraction_eventually_lt {n : ℕ} (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (R : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (a b : ℝ)
    (hb : spreadNetBound n R (zeroGateArcTolerance y-zeroGateArcTolerance x)*
      zeroGateArcDensity (2^n) y < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R (zeroGateArcTolerance x) a T < b := by
  classical
  obtain ⟨δ,hδdef⟩ : ∃ δ, δ = zeroGateArcTolerance y-zeroGateArcTolerance x := ⟨_,rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact sub_pos.mpr (strictMonoOn_zeroGateArcTolerance ⟨hx,(hxy.trans hy).le⟩
      ⟨hx.trans hxy.le,hy.le⟩ hxy)
  obtain ⟨F,hcover,hcard⟩ := exists_spread_net n R hδ
  choose ψ hψ using unitary_visits_subset_shifted H
  let A (w : F) := shiftedTimes H (ψ w.1) y
  have hsub : spreadVisitSet H R (zeroGateArcTolerance x) ⊆ ⋃ w : F, A w := by
    rintro t ⟨c,hc,V,hV,hs,he⟩
    obtain ⟨W,hW,z,hz,hclose⟩ := hcover V hV hs
    refine mem_iUnion.mpr ⟨⟨W,hW⟩,hψ W y (hx.trans hxy.le) hy t (c*z)
      (by rw [norm_mul,hc,hz,one_mul]) ?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (unitaryEvolution H.val t) (c • V)
      ((c*z) • (W : Register n))
    have h2 : ‖c • V-(c*z) • (W : Register n)‖ ≤ δ := by
      rw [mul_smul, ← smul_sub, norm_smul, hc, one_mul]
      exact hclose
    exact htri.trans ((add_le_add he h2).trans_eq (by rw [hδdef]; ring))
  have htime (w : F) := shiftedTimes_occupation H hmax (ψ w.1) ⟨y,hx.trans hxy.le,hy.le⟩ a
  let p := zeroGateArcDensity (2^n) y
  have hsum : Tendsto (fun T : ℝ => ∑ w : F, volume.real (A w ∩ Icc a T)/(T-a)) atTop
      (𝓝 ((F.card:ℝ)*p)) := by
    simpa [A,p] using tendsto_finsetSum Finset.univ (fun (w : F) _ => htime w)
  have hNp : 0 ≤ p := by
    dsimp [p,zeroGateArcDensity]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx.trans hxy.le) _)
  have hb' : spreadNetBound n R δ*p < b := by rw [hδdef]; exact hb
  have hlim := hsum.eventually_lt_const ((mul_le_mul_of_nonneg_right hcard hNp).trans_lt hb')
  filter_upwards [hlim,eventually_gt_atTop a] with T ht hT
  apply lt_of_le_of_lt _ ht
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hT.le)
  let B (w : F) := A w ∩ Icc a T
  have hI : (⋃ w : F, B w) ⊆ Icc a T := iUnion_subset fun _ => inter_subset_right
  apply (measureReal_mono (s₂ := ⋃ w : F, B w) _
    (measure_ne_top_of_subset hI measure_Icc_lt_top.ne)).trans (measureReal_iUnion_fintype_le B)
  rintro t ⟨ht,htI⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hsub ht)
  exact mem_iUnion.mpr ⟨w,hw,htI⟩

/-- The identity has spread zero, so returns to the identity are fit dates. -/
theorem visitSet_zero_subset {n : ℕ} (H : selfAdjoint (Register n)) (R : ℕ) (ε : ℝ) :
    visitSet H 0 ε ⊆ spreadVisitSet H R ε := by
  rintro t ⟨c,hc,C,hC,he⟩
  refine ⟨c,hc,1,one_mem _,fun S Y hY => ?_,?_⟩
  · rw [one_mul, star_one, mul_one]
    exact hY.mono (subset_thicken R S)
  · simpa [zeroGateCircuit_eval C hC] using he

/-- Lower occupation bound from the returns to the identity. -/
theorem spreadFraction_eventually_gt {n : ℕ} (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (R : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) (a l : ℝ) (hl : l < zeroGateArcDensity (2^n) x) :
    ∀ᶠ T : ℝ in atTop, l < spreadFraction H R (zeroGateArcTolerance x) a T := by
  filter_upwards [(zero_visitFraction_tendsto H hmax ⟨x,hx⟩ a).eventually_const_lt hl,
    eventually_gt_atTop a] with T hT hTa
  apply hT.trans_le
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hTa.le)
  exact measureReal_mono (inter_subset_inter_left _ (visitSet_zero_subset H R _))
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)

/-- The logarithm of the net size is O(D/K⁴) when 16^R K^6 ≤ 2^K. -/
private theorem log_spreadNetBound_le {N R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (hR : 16^R*N^6 ≤ 2^N) :
    Real.log (spreadNetBound N R δ) ≤ 24*(Real.log (32/δ+3)+2)*2^N/(N:ℝ)^4 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N:ℝ) ≠ 0 := by positivity
  have hF : (16:ℝ)^R*(N:ℝ)^6 ≤ 2^N := by exact_mod_cast hR
  have h4 : (4:ℝ)^(2*R+1) = 4*16^R := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have h16 : (16:ℝ)^R ≤ 2^N :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN1)) hF
  have hQ1 : (1:ℝ) ≤ ((N:ℝ)+1)*2^N :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hN1]) (one_le_pow₀ (by norm_num))
  have hM : (spreadMesh N R δ : ℝ) ≤ 4*((N:ℝ)+1)*4^(2*R+1)/δ+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [h4] at hM
  have hd0 : 0 ≤ 32/δ := by positivity
  have hbase : ((2*spreadMesh N R δ+1 : ℕ) : ℝ) ≤ (32/δ+3)*(((N:ℝ)+1)*2^N) := by
    push_cast
    have hdiv : 32*((N:ℝ)+1)*16^R/δ ≤ 32/δ*(((N:ℝ)+1)*2^N) := by
      calc 32*((N:ℝ)+1)*16^R/δ = 32/δ*(((N:ℝ)+1)*16^R) := by ring
        _ ≤ 32/δ*(((N:ℝ)+1)*2^N) := by gcongr
    calc 2*(spreadMesh N R δ:ℝ)+1 ≤ 2*(4*((N:ℝ)+1)*(4*16^R)/δ+1)+1 := by linarith only [hM]
      _ = 32*((N:ℝ)+1)*16^R/δ+3 := by ring
      _ ≤ 32/δ*(((N:ℝ)+1)*2^N)+3*(((N:ℝ)+1)*2^N) := add_le_add hdiv (by linarith only [hQ1])
      _ = (32/δ+3)*(((N:ℝ)+1)*2^N) := by ring
  have hc1 : (1:ℝ) ≤ 32/δ+3 := by linarith only [hd0]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  have hpos : (0:ℝ) < ((2*spreadMesh N R δ+1 : ℕ) : ℝ) := by positivity
  have hlogbase : Real.log ((2*spreadMesh N R δ+1 : ℕ) : ℝ) ≤ (Real.log (32/δ+3)+2)*N := by
    have h1 : Real.log ((N:ℝ)+1) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (N:ℝ)+1)
      linarith only [this]
    have h2 : (N:ℝ)*Real.log 2 ≤ N := by nlinarith only [hlog2, hN1]
    have hl1 := Real.log_nonneg hc1
    calc Real.log ((2*spreadMesh N R δ+1 : ℕ) : ℝ) ≤ Real.log ((32/δ+3)*(((N:ℝ)+1)*2^N)) :=
          Real.log_le_log hpos hbase
      _ = Real.log (32/δ+3)+Real.log ((N:ℝ)+1)+N*Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ Real.log (32/δ+3)+N+N := by linarith only [h1, h2]
      _ ≤ (Real.log (32/δ+3)+2)*N := by nlinarith only [hl1, hN1]
  have he : ((4^(2*R+1)*(3*N) : ℕ) : ℝ) ≤ 12*2^N/(N:ℝ)^5 := by
    push_cast
    rw [h4, le_div_iff₀ (by positivity)]
    calc 4*16^R*(3*(N:ℝ))*(N:ℝ)^5 = 12*((16:ℝ)^R*(N:ℝ)^6) := by ring
      _ ≤ 12*2^N := by linarith only [hF]
  have hl0 : 0 ≤ Real.log ((2*spreadMesh N R δ+1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*spreadMesh N R δ+1))
  unfold spreadNetBound
  rw [Real.log_pow, Nat.cast_pow, Real.log_pow]
  have h2 : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [h2]
  calc ((4^(2*R+1)*(3*N) : ℕ) : ℝ)*(2*Real.log ((2*spreadMesh N R δ+1 : ℕ) : ℝ))
      ≤ (12*2^N/(N:ℝ)^5)*(2*((Real.log (32/δ+3)+2)*N)) :=
        mul_le_mul he (by linarith only [hlogbase]) (by linarith only [hl0]) (by positivity)
    _ = 24*(Real.log (32/δ+3)+2)*2^N/(N:ℝ)^4 := by
        field_simp
        ring

/-- For y < b the net size times the capture density is eventually below b^D,
uniformly in the spreads R with 16^R N^6 ≤ 2^N. -/
theorem spread_bound_small {y b δ : ℝ} (hy : 0 < y) (hyb : y < b) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 16^R*N^6 ≤ 2^N →
      spreadNetBound N R δ*zeroGateArcDensity (2^N) y < b^(2^N) := by
  have hb : 0 < b := hy.trans hyb
  have hg : 0 < Real.log b-Real.log y := sub_pos.mpr (Real.log_lt_log hy hyb)
  obtain ⟨c,hcdef⟩ : ∃ c : ℝ, c = Real.log (32/δ+3)+2 := ⟨_,rfl⟩
  have hE2 : ∀ᶠ N : ℕ in atTop, 24*c/(N:ℝ)^4 < (Real.log b-Real.log y)/2 := by
    have ht : Tendsto (fun N : ℕ => 24*c/(N:ℝ)^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    exact ht.eventually_lt_const (by linarith only [hg])
  have hE3 : ∀ᶠ N : ℕ in atTop,
      Real.log 2*((N:ℝ)^1/(2:ℝ)^N)-Real.log y*(1/(2:ℝ)^N) < (Real.log b-Real.log y)/2 := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1:ℝ) < 2)
    have h2 : Tendsto (fun N : ℕ => 1/(2:ℝ)^N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h3 := (h1.const_mul (Real.log 2)).sub (h2.const_mul (Real.log y))
    rw [mul_zero, mul_zero, sub_zero] at h3
    exact h3.eventually_lt_const (by linarith only [hg])
  filter_upwards [hE2, hE3, eventually_ge_atTop 1] with N h2 h3 hN R hR
  have hX : 0 < spreadNetBound N R δ := by
    unfold spreadNetBound
    positivity
  have hP : 0 < zeroGateArcDensity (2^N) y := by
    unfold zeroGateArcDensity
    positivity
  have hQ : (0:ℝ) < 2^N := by positivity
  have hA := log_spreadNetBound_le hδ hN hR
  rw [← hcdef] at hA
  have hlogP : Real.log (zeroGateArcDensity (2^N) y) =
      N*Real.log 2+2^N*Real.log y-Real.log y := by
    have hD : ((2^N : ℕ) : ℝ) = 2^N := by push_cast; ring
    have hD1 : ((2^N-1 : ℕ) : ℝ) = 2^N-1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      ring
    rw [zeroGateArcDensity, Real.log_mul (by positivity) (by positivity), Real.log_pow, hD, hD1,
      Real.log_pow]
    ring
  have hC : 24*c*2^N/(N:ℝ)^4 < 2^N*Real.log b/2-2^N*Real.log y/2 := by
    calc 24*c*2^N/(N:ℝ)^4 = 2^N*(24*c/(N:ℝ)^4) := by ring
      _ < 2^N*((Real.log b-Real.log y)/2) := mul_lt_mul_of_pos_left h2 hQ
      _ = 2^N*Real.log b/2-2^N*Real.log y/2 := by ring
  have hD : (N:ℝ)*Real.log 2-Real.log y < 2^N*Real.log b/2-2^N*Real.log y/2 := by
    have e : Real.log 2*((N:ℝ)^1/(2:ℝ)^N)-Real.log y*(1/(2:ℝ)^N) =
        ((N:ℝ)*Real.log 2-Real.log y)/2^N := by
      field_simp
    rw [e, div_lt_iff₀ hQ] at h3
    calc (N:ℝ)*Real.log 2-Real.log y < (Real.log b-Real.log y)/2*2^N := h3
      _ = 2^N*Real.log b/2-2^N*Real.log y/2 := by ring
  have hfin : Real.log (spreadNetBound N R δ)+Real.log (zeroGateArcDensity (2^N) y) <
      2^N*Real.log b := by
    rw [hlogP]
    linarith only [hA, hC, hD]
  rw [← Real.exp_log (mul_pos hX hP), ← Real.exp_log (pow_pos hb (2^N)), Real.exp_lt_exp,
    Real.log_mul hX.ne' hP.ne', Real.log_pow]
  push_cast
  exact hfin

/-- **Plateau of the spread.** Almost surely, for all large K = N, every error
ε < √2 and all 0 < l < x_ε < b: for every spread R with 16^R N^6 ≤ 2^N and every
origin, the fraction of dates in [a, T] at which some unitary of spread R is
within ε of the evolution up to a phase is eventually between l^D and b^D. -/
theorem gaussian_spread_plateau :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ l b : ℝ, 0 < l →
      l < physicalArc ε → physicalArc ε < b →
      ∀ᶠ k : ℕ in atTop,
        let N := k+3
        let D := 2^N
        let H : selfAdjoint (Register N) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ R : ℕ, 16^R*N^6 ≤ 2^N → ∀ a : ℝ, ∀ᶠ T : ℝ in atTop,
          l^D < spreadFraction H R ε a T ∧ spreadFraction H R ε a T < b^D := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro ε hε l b hl hlx hxb
  obtain ⟨harc,htol⟩ := physicalArc_spec hε.1 hε.2
  have hm := lt_min hxb harc.2
  obtain ⟨y,hxy,hyb,hy2⟩ : ∃ y, physicalArc ε < y ∧ y < b ∧ y < 1/2 :=
    ⟨(physicalArc ε+min b (1/2))/2, by linarith only [hm],
      by linarith only [hm, min_le_left b (1/2)], by linarith only [hm, min_le_right b (1/2)]⟩
  have hδ : 0 < zeroGateArcTolerance y-zeroGateArcTolerance (physicalArc ε) :=
    sub_pos.mpr (strictMonoOn_zeroGateArcTolerance ⟨harc.1.le,harc.2.le⟩
      ⟨(harc.1.trans hxy).le,hy2.le⟩ hxy)
  filter_upwards [(tendsto_add_atTop_nat 3).eventually
    (spread_bound_small (harc.1.trans hxy) hyb hδ)] with k hk
  intro N D H R hR a
  have hmax := hω k
  have hlow : l^D < zeroGateArcDensity (2^N) (physicalArc ε) := by
    have hx1 : physicalArc ε ≤ 1 := by linarith only [harc.2]
    have hD1 : 1 ≤ D := Nat.one_le_two_pow
    calc l^D < (physicalArc ε)^D := pow_lt_pow_left₀ hlx hl.le (Nat.one_le_iff_ne_zero.mp hD1)
      _ ≤ (physicalArc ε)^(D-1) := pow_le_pow_of_le_one harc.1.le hx1 (Nat.sub_le D 1)
      _ ≤ (D:ℝ)*(physicalArc ε)^(D-1) :=
          le_mul_of_one_le_left (pow_nonneg harc.1.le _) (by exact_mod_cast hD1)
  rw [← htol]
  filter_upwards [spreadFraction_eventually_gt H hmax R ⟨harc.1.le,harc.2.le⟩ a (l^D) hlow,
    spreadFraction_eventually_lt H hmax R harc.1.le hxy hy2 a (b^D) (hk R hR)] with T h1 h2
  exact ⟨h1,h2⟩

#print axioms gaussian_spread_plateau

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadPlateau
