import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.PolynomialHorizon
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.GaussianWindows

/-!
# The horizon of the linear spread floor

The clean window of 4m+2 bonds tolerates errors of order 1/m in its
couplings up to the date m/2. Take blocks of 16m+13 rows and the box of
half-width η_m = 1/(1050 (m+1)(16m+11)) around the reference, scaled by
λ_k = 2^(-k-1). The box has Gaussian mass at least (2 φ η_m λ_k)^(12(16m+13)),
φ the density floor on [-1,1], so among

  N(m,k) = ⌈8 · 4^(m+k) / (2 φ η_m λ_k)^(12(16m+13))⌉

independent blocks none is in the box with probability at most 2/4^(m+k).
By Borel-Cantelli, almost surely all but finitely many pairs (m,k) have a
block in their box among the first N(m,k), hence in every chain of
(16m+13) N(m,k) ≤ (10⁵ (m+1)² 2^k)^(200(m+1)) sites. Therefore

  almost surely, for all large K: whenever (10⁵ (m+1)² 2^k)^(200(m+1)) ≤ K - 2
  and m - 1 ≤ t/2^k ≤ m, no unitary V of spread r, 16(r+2) ≤ m, has
  ‖exp(-itH) - zV‖ ≤ 1/20 for a phase z.

For k = 0 the spread of a fit at the date t is above t/16 - 2 as long as
(10⁵ (t+2)²)^(200(t+2)) ≤ K - 2; the scales k ≥ 1 keep the floor of the window
of 4m+2 bonds at the dates near m 2^k.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator Classical ENNReal
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
open private interval_mass from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.PolynomialHorizon
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
private abbrev WIndex (m : ℕ) := Fin (4*(4*m+1)+9) × PathPauliDirections
private abbrev WBlock (m : ℕ) := WIndex m → ℝ

section Box

/-- Half-width of the box of the window of 4m+2 bonds. -/
def wideRadius (m : ℕ) : ℝ := 1/(1050*((m:ℝ)+1)*(16*(m:ℝ)+11))

theorem wideRadius_pos (m : ℕ) : 0 < wideRadius m := by
  unfold wideRadius
  positivity

theorem wideRadius_le_one (m : ℕ) : wideRadius m ≤ 1 := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold wideRadius
  rw [div_le_one (by positivity)]
  nlinarith only [hm,mul_nonneg hm hm]

/-- The tolerance of the wide box is negligible up to the date m/2. -/
theorem wideRadius_date (m : ℕ) : (m:ℝ)*(21*(16*(m:ℝ)+11)*wideRadius m) ≤ 1/50 := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have e : 21*(16*(m:ℝ)+11)*wideRadius m=1/(50*((m:ℝ)+1)) := by
    unfold wideRadius
    rw [mul_one_div,div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e,mul_one_div,div_le_iff₀ (by positivity)]
  linarith only [hm]

/-- The k-th scale. -/
def wideScale (k : ℕ) : ℝ := 1/2^(k+1)

theorem wideScale_pos (k : ℕ) : 0 < wideScale k := by
  unfold wideScale
  positivity

theorem wideScale_le_half (k : ℕ) : wideScale k ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num)
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_ne_zero k))

theorem wideScale_date (k : ℕ) (t : ℝ) : 2*(wideScale k*t)=t/2^k := by
  unfold wideScale
  rw [pow_succ]
  field_simp

/-- The box of the window of 4m+2 bonds, scaled by lam. -/
def wideBox (m : ℕ) (lam : ℝ) : Set (WBlock m) :=
  Set.univ.pi fun j => Set.Icc (lam*(boxCentre (4*m+1) j-wideRadius m))
    (lam*(boxCentre (4*m+1) j+wideRadius m))

theorem measurableSet_wideBox (m : ℕ) (lam : ℝ) : MeasurableSet (wideBox m lam) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc

/-- Mass of the scaled box per unit of scale and per coordinate. -/
def wideRate (m : ℕ) : ℝ := 2*gaussianDensityFloor*wideRadius m

theorem wideRate_pos (m : ℕ) : 0 < wideRate m := by
  have h1 := gaussianDensityFloor_pos
  have h2 := wideRadius_pos m
  unfold wideRate
  positivity

/-- **Mass of a scaled wide box.** -/
theorem wideBox_mass (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1/2) :
    (wideRate m*lam)^(12*(4*(4*m+1)+9)) ≤
      (Measure.infinitePi fun _ : WIndex m => gaussianReal 0 1).real (wideBox m lam) := by
  have hr := wideRadius_pos m
  have hlr : lam*wideRadius m ≤ 1/2 := by
    have h := mul_le_mul hlam' (wideRadius_le_one m) hr.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [h]
  have hcoord (j : WIndex m) : ENNReal.ofReal (wideRate m*lam) ≤ gaussianReal 0 1
      (Set.Icc (lam*(boxCentre (4*m+1) j-wideRadius m))
        (lam*(boxCentre (4*m+1) j+wideRadius m))) := by
    have hc : boxCentre (4*m+1) j= -1 ∨ boxCentre (4*m+1) j=0 := by
      unfold boxCentre
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h := interval_mass (l := lam*(boxCentre (4*m+1) j-wideRadius m))
      (u := lam*(boxCentre (4*m+1) j+wideRadius m))
      (by rcases hc with h | h <;> rw [h] <;> linarith only [hlr,hlam,hlam'])
      (by rcases hc with h | h <;> rw [h] <;> linarith only [hlr,hlam,hlam'])
    have e : gaussianDensityFloor*(lam*(boxCentre (4*m+1) j+wideRadius m)-
        lam*(boxCentre (4*m+1) j-wideRadius m))=wideRate m*lam := by
      unfold wideRate
      ring
    rwa [e] at h
  have hbase : 0 ≤ wideRate m*lam := (mul_pos (wideRate_pos m) hlam).le
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.infinitePi_eq_pi,wideBox,Measure.pi_pi]
  refine le_trans ?_ (Finset.prod_le_prod' (s := Finset.univ) fun i _ => hcoord i)
  rw [Finset.prod_const,Finset.card_univ,card_blockIndex (4*m+1),←ENNReal.ofReal_pow hbase]

end Box

section Counts

/-- Number of blocks searched for the window of 4m+2 bonds at the scale k. -/
def blocksNeeded (m k : ℕ) : ℕ :=
  ⌈8*(4:ℝ)^(m+k)/(wideRate m*wideScale k)^(12*(4*(4*m+1)+9))⌉₊

/-- Length of a chain containing these blocks. -/
def windowReach (m k : ℕ) : ℕ := (4*(4*m+1)+9)*blocksNeeded m k

theorem blocksNeeded_mass (m k : ℕ) :
    8*(4:ℝ)^(m+k) ≤ (blocksNeeded m k:ℝ)*
      (Measure.infinitePi fun _ : WIndex m => gaussianReal 0 1).real
        (wideBox m (wideScale k)) := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a=(wideRate m*wideScale k)^(12*(4*(4*m+1)+9)) := ⟨_,rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact pow_pos (mul_pos (wideRate_pos m) (wideScale_pos k)) _
  have h1 : 8*(4:ℝ)^(m+k)/a ≤ (blocksNeeded m k:ℝ) := by
    rw [ha]
    exact Nat.le_ceil _
  have h2 := wideBox_mass m (wideScale_pos k) (wideScale_le_half k)
  rw [←ha] at h2
  have h3 : 8*(4:ℝ)^(m+k) ≤ (blocksNeeded m k:ℝ)*a := (div_le_iff₀ ha0).mp h1
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- The disorders with no block in the box of (m,k) among the first
blocksNeeded m k blocks. -/
private def missing (m k : ℕ) : Set PathPauliDisorder :=
  {ω | ∀ i < blocksNeeded m k,
    (fun b : WIndex m => ω (blockCoord (4*m+1) (i,b))) ∉ wideBox m (wideScale k)}

private theorem missing_le (m k : ℕ) :
    pathPauliDisorderLaw (missing m k) ≤ ENNReal.ofReal (2/4^(m+k)) := by
  let μ : Measure (WBlock m) := Measure.infinitePi fun _ => gaussianReal 0 1
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hread : MeasurePreserving (fun (ω : PathPauliDisorder) (i : ℕ) (b : WIndex m) =>
      ω (blockCoord (4*m+1) (i,b))) pathPauliDisorderLaw (Measure.infinitePi fun _ : ℕ => μ) :=
    SpanningDensity.FixedHorizon.disjoint_window_law (gaussianReal 0 1) (blockCoord (4*m+1))
      (blockCoord_injective (4*m+1))
  have hmass : 8*(4:ℝ)^(m+k) ≤ (blocksNeeded m k:ℝ)*μ.real (wideBox m (wideScale k)) :=
    blocksNeeded_mass m k
  have hpos : 0 < (blocksNeeded m k:ℝ)*μ.real (wideBox m (wideScale k)) :=
    lt_of_lt_of_le (by positivity) hmass
  have htail := iid_box_count_lower_tail μ (measurableSet_wideBox m (wideScale k))
    (blocksNeeded m k) hpos
  have hsub : missing m k ⊆ (fun (ω : PathPauliDisorder) (i : ℕ) (b : WIndex m) =>
      ω (blockCoord (4*m+1) (i,b))) ⁻¹' {x : ℕ → WBlock m |
        (((Finset.range (blocksNeeded m k)).filter
          (fun i => x i ∈ wideBox m (wideScale k))).card : ℝ) <
            blocksNeeded m k*μ.real (wideBox m (wideScale k))/2} := by
    intro ω hω
    have h0 : (Finset.range (blocksNeeded m k)).filter
        (fun i => (fun b : WIndex m => ω (blockCoord (4*m+1) (i,b))) ∈
          wideBox m (wideScale k))=∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi => hω i (Finset.mem_range.mp hi)
    change (((Finset.range (blocksNeeded m k)).filter
        (fun i => (fun b : WIndex m => ω (blockCoord (4*m+1) (i,b))) ∈
          wideBox m (wideScale k))).card : ℝ) < _
    rw [h0,Finset.card_empty,Nat.cast_zero]
    exact half_pos hpos
  refine (measure_mono hsub).trans ((Measure.le_map_apply hread.measurable.aemeasurable _).trans ?_)
  rw [hread.map_eq]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : (0:ℝ) < 4^(m+k) := by positivity
  rw [div_le_div_iff₀ hpos h4]
  linarith only [hmass,h4]

/-- **All windows and scales at once.** Almost surely, for all large j, each
pair (m, j-m), m ≤ j, has a block in its box among the first
blocksNeeded m (j-m) blocks. -/
theorem wide_window_counts :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop, ∀ m ≤ j, ∃ i < blocksNeeded m (j-m),
      ∀ b, ω (blockCoord (4*m+1) (i,b)) ∈ Set.Icc
        (wideScale (j-m)*(boxCentre (4*m+1) b-wideRadius m))
        (wideScale (j-m)*(boxCentre (4*m+1) b+wideRadius m)) := by
  let bad (j : ℕ) : Set PathPauliDisorder := ⋃ m ∈ Finset.range (j+1), missing m (j-m)
  have hrisk (j : ℕ) : pathPauliDisorderLaw (bad j) ≤ ENNReal.ofReal 2*(2:ℝ≥0∞)⁻¹^j := by
    have h2j : (0:ℝ) < 2^j := by positivity
    have hj1 : ((j+1:ℕ):ℝ) ≤ 2^j := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))
    have h4 : (4:ℝ)^j=2^j*2^j := by
      rw [←mul_pow]
      norm_num
    have hr : ((j+1:ℕ):ℝ)*(2/4^j) ≤ 2*(2⁻¹:ℝ)^j := by
      have e : ((j+1:ℕ):ℝ)*(2/4^j)=(((j+1:ℕ):ℝ)/2^j)*(2*(2⁻¹:ℝ)^j) := by
        rw [h4,inv_pow]
        field_simp
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one h2j).mpr hj1)
    calc pathPauliDisorderLaw (bad j)
        ≤ ∑ m ∈ Finset.range (j+1), pathPauliDisorderLaw (missing m (j-m)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.range (j+1), ENNReal.ofReal (2/4^j) :=
          Finset.sum_le_sum fun m hm => by
            have h := missing_le m (j-m)
            rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
      _ = ENNReal.ofReal (((j+1:ℕ):ℝ)*(2/4^j)) := by
          rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2*(2⁻¹:ℝ)^j) := ENNReal.ofReal_le_ofReal hr
      _ = ENNReal.ofReal 2*(2:ℝ≥0∞)⁻¹^j := by
          rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
          norm_num
  have hBC : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j in atTop, ω ∉ bad j := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hrisk)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  filter_upwards [hBC] with ω hω
  filter_upwards [hω] with j hj m hm
  by_contra hcon
  exact hj (Set.mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
    fun i hi hmem => hcon ⟨i,hi,fun b => Set.mem_univ_pi.mp hmem b⟩⟩)

end Counts

/-- **Reach of the windows.** Almost surely, for all large chains of
K = n+2 sites: whenever the chain contains the blocks searched for the pair
(m,k), no unitary of spread r, 16(r+2) ≤ m, is within 1/20 of exp(-itH) up
to a phase at the dates m - 1 ≤ t/2^k ≤ m. -/
theorem gaussian_ballistic_reach :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, windowReach m k ≤ n+2 →
      ∀ t : ℝ, (m:ℝ)-1 ≤ t/2^k → t/2^k ≤ m → ∀ r : ℕ, 16*(r+2) ≤ m → ∀ V : Reg (n+2),
        V ∈ unitary (Reg (n+2)) → HasSpread r V → ∀ z : ℂ, ‖z‖=1 →
          1/20 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  have hall : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ p : ℕ × ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ i, (4*(4*p.1+1)+9)*(i+1) ≤ n+2 ∧ ∀ b, ω (blockCoord (4*p.1+1) (i,b)) ∈ Set.Icc
        (wideScale p.2*(boxCentre (4*p.1+1) b-wideRadius p.1))
        (wideScale p.2*(boxCentre (4*p.1+1) b+wideRadius p.1)) :=
    ae_all_iff.mpr fun p => block_in_box_eventually (4*p.1+1) _ _ (fun b =>
      mul_lt_mul_of_pos_left (by linarith only [wideRadius_pos p.1]) (wideScale_pos p.2))
  filter_upwards [wide_window_counts,hall] with ω hBC hpairs
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hBC
  filter_upwards [(eventually_all_finset (Finset.range j₀ ×ˢ Finset.range j₀)).mpr
    fun p _ => hpairs p] with n hn m k hreach t ht1 ht2 r hr V hV hspread z hz
  have hblock : ∃ i, (4*(4*m+1)+9)*(i+1) ≤ n+2 ∧ ∀ b, ω (blockCoord (4*m+1) (i,b)) ∈ Set.Icc
      (wideScale k*(boxCentre (4*m+1) b-wideRadius m))
      (wideScale k*(boxCentre (4*m+1) b+wideRadius m)) := by
    rcases lt_or_ge (m+k) j₀ with h | h
    · exact hn (m,k) (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
    · obtain ⟨i,hi,hb⟩ := hj₀ (m+k) h m (Nat.le_add_right m k)
      rw [Nat.add_sub_cancel_left] at hi hb
      exact ⟨i,(Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)).trans hreach,hb⟩
  obtain ⟨i,hi,hb⟩ := hblock
  refine ballistic_floor_of_scaled_box ω (wideScale_pos k) (wideRadius_pos m).le
    (wideRadius_date m) hr hi hb ?_ ?_ hV hspread hz
  · rw [wideScale_date]
    exact ht1
  · rw [wideScale_date]
    exact ht2

section Explicit

/-- The density floor of the standard Gaussian on [-1,1] exceeds 1/5. -/
theorem gaussianDensityFloor_ge : 1/5 ≤ gaussianDensityFloor := by
  have hs : √(2*π) ≤ 251/100 := by
    have h : 2*π ≤ (251/100:ℝ)^2 := by linarith only [Real.pi_lt_d2]
    calc √(2*π) ≤ √((251/100:ℝ)^2) := Real.sqrt_le_sqrt h
      _ = 251/100 := Real.sqrt_sq (by norm_num)
  have hs0 : 0 < √(2*π) := Real.sqrt_pos.mpr (by positivity)
  have he0 := Real.exp_pos (1/2)
  have he : Real.exp (1/2) ≤ 5/3 := by
    have h1 : Real.exp (1/2)*Real.exp (1/2)=Real.exp 1 := by
      rw [←Real.exp_add]
      norm_num
    by_contra hc
    push Not at hc
    have h3 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 5/3) hc
    rw [h1] at h3
    linarith only [h3,Real.exp_one_lt_d9]
  have hneg : Real.exp (-(1:ℝ)/2)=(Real.exp (1/2))⁻¹ := by
    rw [←Real.exp_neg]
    congr 1
    ring
  have hp := mul_le_mul hs he he0.le (by norm_num : (0:ℝ) ≤ 251/100)
  unfold gaussianDensityFloor
  rw [hneg,←mul_inv,←one_div]
  exact one_div_le_one_div_of_le (mul_pos hs0 he0) (by linarith only [hp])

/-- **Length of chain needed for the pair (m,k).** -/
theorem windowReach_le (m k : ℕ) :
    (windowReach m k:ℝ) ≤ ((10:ℝ)^5*((m:ℝ)+1)^2*2^k)^(200*(m+1)) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d=12*(4*(4*m+1)+9) := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X : ℝ, X=(10:ℝ)^5*((m:ℝ)+1)^2*2^k := ⟨_,rfl⟩
  rw [←hX]
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h2k : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hm1 : (1:ℝ) ≤ ((m:ℝ)+1)^2 := one_le_pow₀ (by linarith only [hm0])
  have hXge : (10:ℝ)^5*((m:ℝ)+1)^2 ≤ X := by
    rw [hX]
    exact le_mul_of_one_le_right (by positivity) h2k
  have hX2k : (2:ℝ)^k ≤ X := by
    rw [hX]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hm1])
  have hX1 : (1:ℝ) ≤ X := h2k.trans hX2k
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le one_pos hX1
  have hX16 : 16*((m:ℝ)+1) ≤ X := by nlinarith only [hXge,hm0,mul_nonneg hm0 hm0]
  have hX9 : (9:ℝ) ≤ X := by linarith only [hXge,hm1]
  have hX4 : (4:ℝ) ≤ X := by linarith only [hX9]
  -- the mass of one coordinate
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a=wideRate m*wideScale k := ⟨_,rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact mul_pos (wideRate_pos m) (wideScale_pos k)
  have haX : 1 ≤ a*X := by
    have e : a*X=gaussianDensityFloor*((10:ℝ)^5*((m:ℝ)+1)/(1050*(16*(m:ℝ)+11))) := by
      rw [ha,hX,wideRate,wideRadius,wideScale,pow_succ]
      field_simp
    have h1 : (5:ℝ) ≤ (10:ℝ)^5*((m:ℝ)+1)/(1050*(16*(m:ℝ)+11)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hm0]
    rw [e]
    calc (1:ℝ)=1/5*5 := by norm_num
      _ ≤ _ := mul_le_mul gaussianDensityFloor_ge h1 (by norm_num) gaussianDensityFloor_pos.le
  have hinv : 1/a^d ≤ X^d := by
    rw [div_le_iff₀ (pow_pos ha0 d)]
    calc (1:ℝ) ≤ (a*X)^d := one_le_pow₀ haX
      _ = X^d*a^d := by rw [mul_pow,mul_comm]
  have hNdef : blocksNeeded m k=⌈8*(4:ℝ)^(m+k)/a^d⌉₊ := by
    rw [ha,hd]
    rfl
  have hN : (blocksNeeded m k:ℝ) < 8*4^(m+k)/a^d+1 := by
    rw [hNdef]
    exact Nat.ceil_lt_add_one (div_nonneg (by positivity) (pow_nonneg ha0.le d))
  have h8 : 8*(4:ℝ)^(m+k)/a^d ≤ 8*4^(m+k)*X^d := by
    rw [←mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h4k : (4:ℝ)^k=(2^k)^2 := by
    rw [←pow_mul,mul_comm,pow_mul]
    norm_num
  have h4 : (4:ℝ)^(m+k) ≤ X^m*X^2 := by
    rw [pow_add,h4k]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hX4 m)
      (pow_le_pow_left₀ (by positivity) hX2k 2) (by positivity) (pow_nonneg hX0.le m)
  have hXd : (1:ℝ) ≤ X^d := one_le_pow₀ hX1
  have hG0 : (0:ℝ) ≤ X^m*X^2 := mul_nonneg (pow_nonneg hX0.le m) (pow_nonneg hX0.le 2)
  have hG1 : (1:ℝ) ≤ X^m*X^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1) (one_le_pow₀ hX1)
  have hB : (blocksNeeded m k:ℝ) ≤ X^(m+d+3) := by
    have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hX0.le d)
    have h6 := one_le_mul_of_one_le_of_one_le hG1 hXd
    have h7 := mul_le_mul_of_nonneg_right hX9 (mul_nonneg hG0 (pow_nonneg hX0.le d))
    calc (blocksNeeded m k:ℝ) ≤ 9*(X^m*X^2*X^d) := by linarith only [hN,h8,h5,h6]
      _ ≤ X*(X^m*X^2*X^d) := h7
      _ = X^(m+d+3) := by ring
  have hW : (windowReach m k:ℝ)=(16*(m:ℝ)+13)*(blocksNeeded m k:ℝ) := by
    unfold windowReach
    push_cast
    ring
  calc (windowReach m k:ℝ)=(16*(m:ℝ)+13)*(blocksNeeded m k:ℝ) := hW
    _ ≤ X*X^(m+d+3) := mul_le_mul (by linarith only [hX16]) hB (Nat.cast_nonneg _) hX0.le
    _ = X^(m+d+4) := by ring
    _ ≤ X^(200*(m+1)) := pow_le_pow_right₀ hX1 (by omega)

/-- **Horizon of the linear spread floor.** Almost surely, for all large
chains of K = n+2 sites: if (10⁵ (m+1)² 2^k)^(200(m+1)) ≤ n and
m - 1 ≤ t/2^k ≤ m, then no unitary of spread r, 16(r+2) ≤ m, is within 1/20
of exp(-itH) up to a phase. -/
theorem gaussian_ballistic_horizon :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ,
      ((10:ℝ)^5*((m:ℝ)+1)^2*2^k)^(200*(m+1)) ≤ n → ∀ t : ℝ, (m:ℝ)-1 ≤ t/2^k → t/2^k ≤ m →
        ∀ r : ℕ, 16*(r+2) ≤ m → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) → HasSpread r V →
          ∀ z : ℂ, ‖z‖=1 →
            1/20 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  filter_upwards [gaussian_ballistic_reach] with ω hω
  filter_upwards [hω] with n hn m k hK
  have h : windowReach m k ≤ n := by exact_mod_cast (windowReach_le m k).trans hK
  exact hn m k (by omega)

end Explicit

#print axioms gaussian_ballistic_reach
#print axioms gaussian_ballistic_horizon
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
