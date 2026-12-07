import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ScaledWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.BlockCount
import GaloisForLFunctions.HTGeometry.GaussianSmallBallLowerBound

/-!
# Unitaries of bounded spread do not fit on polynomial horizons

At the date t the windows whose couplings have size t_R/t are still short:
they act as the windows of the short-date theory at the date t_R. A block
of 4R+9 rows lies in the box scaled by λ ≤ 1/2 with probability at least
(ρ_R λ)^d, d = 12(4R+9), so among K^(1-o(1)) blocks every scale down to
K^(-1/(d+2)) is represented. Borel-Cantelli along chains of dyadic length,
for all dyadic scales at once, gives constants c, C with

  almost surely, for all large K: for every t > 0 with c ≤ K t^(R+1) and
  C t^(d+2) ≤ K, every unitary V of spread R has ‖exp(-itH) - zV‖ > 2/5
  for all phases z.

After the first interval t ≲ K^(-1/(R+1)) a unitary of spread R never fits
again before t ≍ K^(1/(d+2)).
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator Classical ENNReal
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
private abbrev BlockIndex (R : ℕ) := Fin (4*R+9) × PathPauliDirections
private abbrev Block (R : ℕ) := BlockIndex R → ℝ

section Mass

/-- The box of one block, scaled by lam. -/
def scaledBox (R : ℕ) (lam : ℝ) : Set (Block R) :=
  Set.univ.pi fun j => Set.Icc (lam*(boxCentre R j-boxRadius R)) (lam*(boxCentre R j+boxRadius R))

theorem measurableSet_scaledBox (R : ℕ) (lam : ℝ) : MeasurableSet (scaledBox R lam) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc

theorem card_blockIndex (R : ℕ) : Fintype.card (BlockIndex R)=12*(4*R+9) := by
  have h : Fintype.card PathPauliDirections=12 := by
    simp [PathPauliDirections,Fintype.card_sum,Fintype.card_prod]
  rw [Fintype.card_prod,Fintype.card_fin,h,Nat.mul_comm]

theorem boxRadius_le_one (R : ℕ) : boxRadius R ≤ 1 := by
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have h1 : spreadEps R ≤ 1 := by
    have h2 : (1:ℝ) ≤ (2*((R:ℝ)+2))^(R+1) := one_le_pow₀ (by linarith only [hR])
    unfold spreadEps
    rw [div_le_one (by positivity)]
    nlinarith only [h2,hR,mul_nonneg hR (zero_le_one.trans h2)]
  unfold boxRadius
  exact (div_le_self (spreadEps_pos R).le (by linarith only [hR])).trans h1

theorem spreadTime_le_half (R : ℕ) : spreadTime R ≤ 1/2 := by
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hA : (1:ℝ) ≤ ((R+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (R+1)
  have hE : (1:ℝ) ≤ (2*((R:ℝ)+2))^(R+2) := one_le_pow₀ (by linarith only [hR])
  have hF : (0:ℝ) ≤ 100*spreadCount R^2*(2*((R:ℝ)+2))^(2*R+3) := by positivity
  have hAE : (1:ℝ) ≤ ((R+1).factorial:ℝ)*(2*((R:ℝ)+2))^(R+2) :=
    one_le_mul_of_one_le_of_one_le hA hE
  unfold spreadTime
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hAE,hF])

/-- The standard Gaussian charges an interval inside [-1,1] at least in
proportion to its length. -/
private theorem interval_mass {l u : ℝ} (hl : -1 ≤ l) (hu : u ≤ 1) :
    ENNReal.ofReal (gaussianDensityFloor*(u-l)) ≤ gaussianReal 0 1 (Set.Icc l u) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ measurableSet_Icc]
  have h : ∀ x ∈ Set.Icc l u, ENNReal.ofReal gaussianDensityFloor ≤ gaussianPDF 0 1 x := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal
      (gaussianPDFReal_ge_floor (abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hu⟩))
  exact (setLIntegral_mono' measurableSet_Icc h).trans_eq' (by
    rw [setLIntegral_const,Real.volume_Icc,ENNReal.ofReal_mul gaussianDensityFloor_pos.le])

/-- Mass of the scaled box per unit of scale and per coordinate. -/
def boxRate (R : ℕ) : ℝ := 2*gaussianDensityFloor*boxRadius R

theorem boxRate_pos (R : ℕ) : 0 < boxRate R := by
  have h1 := gaussianDensityFloor_pos
  have h2 := boxRadius_pos R
  unfold boxRate
  positivity

/-- **Mass of a scaled box.** -/
theorem scaledBox_mass (R : ℕ) {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1/2) :
    (boxRate R*lam)^(12*(4*R+9)) ≤
      (Measure.infinitePi fun _ : BlockIndex R => gaussianReal 0 1).real (scaledBox R lam) := by
  have hr := boxRadius_pos R
  have hlr : lam*boxRadius R ≤ 1/2 := by
    have h := mul_le_mul hlam' (boxRadius_le_one R) hr.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [h]
  have hcoord (j : BlockIndex R) : ENNReal.ofReal (boxRate R*lam) ≤ gaussianReal 0 1
      (Set.Icc (lam*(boxCentre R j-boxRadius R)) (lam*(boxCentre R j+boxRadius R))) := by
    have hc : boxCentre R j= -1 ∨ boxCentre R j=0 := by
      unfold boxCentre
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h := interval_mass (l := lam*(boxCentre R j-boxRadius R))
      (u := lam*(boxCentre R j+boxRadius R))
      (by rcases hc with h | h <;> rw [h] <;> linarith only [hlr,hlam,hlam'])
      (by rcases hc with h | h <;> rw [h] <;> linarith only [hlr,hlam,hlam'])
    have e : gaussianDensityFloor*(lam*(boxCentre R j+boxRadius R)-
        lam*(boxCentre R j-boxRadius R))=boxRate R*lam := by
      unfold boxRate
      ring
    rwa [e] at h
  have hbase : 0 ≤ boxRate R*lam := (mul_pos (boxRate_pos R) hlam).le
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.infinitePi_eq_pi,scaledBox,Measure.pi_pi]
  refine le_trans ?_ (Finset.prod_le_prod' (s := Finset.univ) fun i _ => hcoord i)
  rw [Finset.prod_const,Finset.card_univ,card_blockIndex,←ENNReal.ofReal_pow hbase]

end Mass

section Counts

/-- The k-th scale: windows at this scale serve the dates in (2^(k-1), 2^k]. -/
def scaleAt (R k : ℕ) : ℝ := spreadTime R/2^k

theorem scaleAt_pos (R k : ℕ) : 0 < scaleAt R k := div_pos (spreadTime_pos R) (by positivity)

theorem scaleAt_le_half (R k : ℕ) : scaleAt R k ≤ 1/2 :=
  (div_le_self (spreadTime_pos R).le (one_le_pow₀ (by norm_num))).trans (spreadTime_le_half R)

/-- Number of the first M blocks lying in the box at scale lam. -/
private def boxCount (R : ℕ) (lam : ℝ) (M : ℕ) (x : ℕ → Block R) : ℕ :=
  ((Finset.range M).filter (fun i => x i ∈ scaledBox R lam)).card

/-- **All scales at once.** With d = 12(4R+9): almost surely, for all large
j, each of the scales k ≤ j has at least N' blocks in its box among the
first M₀ 2^((d+2)j) blocks. -/
theorem scaled_box_counts (R N' : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop, ∀ k ≤ j,
      (N':ℝ) ≤ (((Finset.range (M₀*2^((12*(4*R+9)+2)*j))).filter (fun i => ∀ b,
        ω (blockCoord R (i,b)) ∈ Set.Icc (scaleAt R k*(boxCentre R b-boxRadius R))
          (scaleAt R k*(boxCentre R b+boxRadius R)))).card:ℝ) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d=12*(4*R+9) := ⟨_,rfl⟩
  rw [←hd]
  let μ : Measure (Block R) := Measure.infinitePi fun _ => gaussianReal 0 1
  let ν : Measure (ℕ → Block R) := Measure.infinitePi fun _ => μ
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hread : MeasurePreserving (fun (ω : PathPauliDisorder) (i : ℕ) (b : BlockIndex R) =>
      ω (blockCoord R (i,b))) pathPauliDisorderLaw ν :=
    SpanningDensity.FixedHorizon.disjoint_window_law (gaussianReal 0 1) (blockCoord R)
      (blockCoord_injective R)
  -- mass of the box at the scale k
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a=boxRate R*spreadTime R := ⟨_,rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact mul_pos (boxRate_pos R) (spreadTime_pos R)
  have hmass (k : ℕ) : (a/2^k)^d ≤ μ.real (scaledBox R (scaleAt R k)) := by
    have h := scaledBox_mass R (scaleAt_pos R k) (scaleAt_le_half R k)
    rw [←hd] at h
    have e : boxRate R*scaleAt R k=a/2^k := by
      rw [ha,scaleAt]
      ring
    rwa [e] at h
  -- the number of blocks
  obtain ⟨M₀,hM₀def⟩ : ∃ M₀ : ℕ, M₀=⌈(2*(N':ℝ)+2)/a^d⌉₊+1 := ⟨_,rfl⟩
  have hM₀ : 2*(N':ℝ)+2 ≤ (M₀:ℝ)*a^d := by
    have h1 : (2*(N':ℝ)+2)/a^d ≤ (M₀:ℝ) := by
      rw [hM₀def]
      push_cast
      linarith only [Nat.le_ceil ((2*(N':ℝ)+2)/a^d)]
    exact (div_le_iff₀ (pow_pos ha0 d)).mp h1
  have hM₀pos : 0 < M₀ := by
    rw [hM₀def]
    exact Nat.succ_pos _
  let bad (j : ℕ) : Set (ℕ → Block R) :=
    {x | ∃ k ≤ j, (boxCount R (scaleAt R k) (M₀*2^((d+2)*j)) x:ℝ) < N'}
  have hrisk (j : ℕ) : ν (bad j) ≤ ENNReal.ofReal 2*(2:ℝ≥0∞)⁻¹^j := by
    have h2j : (0:ℝ) < 2^j := by positivity
    have hN0 : (0:ℝ) ≤ N' := Nat.cast_nonneg N'
    have h6 : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
    have hA (k : ℕ) (hk : k ≤ j) :
        ν {x : ℕ → Block R | (boxCount R (scaleAt R k) (M₀*2^((d+2)*j)) x:ℝ) < N'} ≤
          ENNReal.ofReal (2/4^j) := by
      have e1 : (2:ℝ)^((d+2)*j)=(2^j)^d*4^j := by
        rw [add_mul,pow_add,pow_mul' 2 d j,pow_mul 2 2 j]
        norm_num
      have hle : a ≤ a/2^k*2^j := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) ha0.le
      have e2 : a^d ≤ (a/2^k)^d*(2^j)^d := by
        rw [←mul_pow]
        exact pow_le_pow_left₀ ha0.le hle d
      have hm : (2*(N':ℝ)+2)*4^j ≤
          ((M₀*2^((d+2)*j):ℕ):ℝ)*μ.real (scaledBox R (scaleAt R k)) := by
        have h3 := mul_le_mul_of_nonneg_left (hmass k)
          (by positivity : (0:ℝ) ≤ (M₀:ℝ)*((2^j)^d*4^j))
        have h4 := mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ (M₀:ℝ)*4^j)
        have h5 := mul_le_mul_of_nonneg_right hM₀ (by positivity : (0:ℝ) ≤ 4^j)
        push_cast
        rw [e1]
        linarith only [h3,h4,h5]
      have hpos : 0 < ((M₀*2^((d+2)*j):ℕ):ℝ)*μ.real (scaledBox R (scaleAt R k)) :=
        lt_of_lt_of_le (by positivity) hm
      have h := iid_box_count_lower_tail μ (measurableSet_scaledBox R (scaleAt R k))
        (M₀*2^((d+2)*j)) hpos
      refine ((measure_mono ?_).trans h).trans (ENNReal.ofReal_le_ofReal ?_)
      · intro x hx
        have hx' : (boxCount R (scaleAt R k) (M₀*2^((d+2)*j)) x:ℝ) < N' := hx
        have h7 : (N':ℝ) ≤ (2*(N':ℝ)+2)*4^j/2 := by
          have h8 := mul_le_mul_of_nonneg_left h6 hN0
          linarith only [h8,h6]
        exact lt_of_lt_of_le hx' (h7.trans (div_le_div_of_nonneg_right hm (by norm_num)))
      · rw [div_le_div_iff₀ hpos (by positivity)]
        have h9 := mul_le_mul_of_nonneg_right (by linarith only [hN0] : (2:ℝ) ≤ 2*(N':ℝ)+2)
          (by positivity : (0:ℝ) ≤ 4^j)
        linarith only [hm,h9]
    have hsub : bad j ⊆ ⋃ k ∈ Finset.range (j+1),
        {x : ℕ → Block R | (boxCount R (scaleAt R k) (M₀*2^((d+2)*j)) x:ℝ) < N'} := by
      rintro x ⟨k,hk,hx⟩
      exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hx⟩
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
    calc ν (bad j) ≤ ν (⋃ k ∈ Finset.range (j+1),
          {x : ℕ → Block R | (boxCount R (scaleAt R k) (M₀*2^((d+2)*j)) x:ℝ) < N'}) :=
          measure_mono hsub
      _ ≤ ∑ k ∈ Finset.range (j+1),
          ν {x : ℕ → Block R | (boxCount R (scaleAt R k) (M₀*2^((d+2)*j)) x:ℝ) < N'} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (j+1), ENNReal.ofReal (2/4^j) :=
          Finset.sum_le_sum fun k hk => hA k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ENNReal.ofReal (((j+1:ℕ):ℝ)*(2/4^j)) := by
          rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2*(2⁻¹:ℝ)^j) := ENNReal.ofReal_le_ofReal hr
      _ = ENNReal.ofReal 2*(2:ℝ≥0∞)⁻¹^j := by
          rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
          norm_num
  have hBC : ∀ᵐ x ∂ν, ∀ᶠ j in atTop, x ∉ bad j := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hrisk)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  refine ⟨M₀,hM₀pos,?_⟩
  filter_upwards [hread.quasiMeasurePreserving.ae hBC] with ω hω
  filter_upwards [hω] with j hj k hk
  have e : (Finset.range (M₀*2^((d+2)*j))).filter (fun i => ∀ b, ω (blockCoord R (i,b)) ∈
        Set.Icc (scaleAt R k*(boxCentre R b-boxRadius R))
          (scaleAt R k*(boxCentre R b+boxRadius R)))=
      (Finset.range (M₀*2^((d+2)*j))).filter
        (fun i => (fun b => ω (blockCoord R (i,b))) ∈ scaledBox R (scaleAt R k)) :=
    Finset.filter_congr fun i _ => Set.mem_univ_pi.symm
  rw [e]
  exact not_lt.mp fun h => hj ⟨k,hk,h⟩

end Counts

/-- **Spread floor on polynomial horizons.** For each R there are c, C > 0
such that almost surely, for all large chains of K = n+2 sites and every
date t > 0 with c ≤ n t^(R+1) and C t^(12(4R+9)+2) ≤ n, no unitary of
spread R is within 2/5 of exp(-itH) up to a phase. -/
theorem gaussian_spread_floor_polynomial (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, 0 < t → c ≤ (n:ℝ)*t^(R+1) → C*t^(12*(4*R+9)+2) ≤ n → ∀ V : Reg (n+2),
        V ∈ unitary (Reg (n+2)) → HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  have hT := spreadTime_pos R
  have hc₁ := spreadCount_pos R
  obtain ⟨hq,hae⟩ := gaussian_disjoint_box_half_mass (blockCoord R) (blockCoord_injective R)
    (fun j => spreadTime R*(boxCentre R j-boxRadius R))
    (fun j => spreadTime R*(boxCentre R j+boxRadius R))
    (fun j => by linarith only [mul_pos hT (boxRadius_pos R)])
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q=gaussianBoxMass
      (fun j => spreadTime R*(boxCentre R j-boxRadius R))
      (fun j => spreadTime R*(boxCentre R j+boxRadius R))/2 := ⟨_,rfl⟩
  rw [←hqd] at hq hae
  obtain ⟨N',hN'⟩ : ∃ N' : ℕ, N'=⌈2*spreadCount R*(2/spreadTime R)^(R+1)⌉₊ := ⟨_,rfl⟩
  obtain ⟨M₀,hM₀,hdy⟩ := scaled_box_counts R N'
  obtain ⟨D,hD⟩ : ∃ D : ℕ, D=12*(4*R+9)+2 := ⟨_,rfl⟩
  rw [←hD] at hdy ⊢
  have hM₀r : (0:ℝ) < M₀ := by exact_mod_cast hM₀
  refine ⟨4*(4*(R:ℝ)+9)*spreadCount R/(q*spreadTime R^(R+1)),by positivity,
    (4*(R:ℝ)+9)*M₀*2^D,by positivity,?_⟩
  filter_upwards [hae,hdy] with ω hω hjev
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hjev
  have htend : Tendsto (fun n : ℕ => (n+2)/(4*R+9)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(4*R+9)*b,fun n hn =>
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [mul_comm]
        omega)⟩
  filter_upwards [htend.eventually hω,eventually_ge_atTop (2*(4*R+9)),
    eventually_ge_atTop ((4*R+9)*(M₀*2^(D*j₀)))] with n hQ hn hn₀
  intro t ht hc hC V hV hspread z hz
  rcases le_or_gt t 1 with ht1 | ht1
  · -- dates up to one: the windows at the scale t_R
    have hm1 : (4*R+9)*((n+2)/(4*R+9)) ≤ n+2 := Nat.mul_div_le _ _
    have hm2 : n ≤ 2*((4*R+9)*((n+2)/(4*R+9))) := by
      have h := Nat.lt_mul_div_succ (n+2) (show 0 < 4*R+9 by omega)
      have e : (4*R+9)*((n+2)/(4*R+9)+1)=(4*R+9)*((n+2)/(4*R+9))+(4*R+9) := by ring
      omega
    have hm2' : (n:ℝ) ≤ 2*((4*(R:ℝ)+9)*(((n+2)/(4*R+9) : ℕ):ℝ)) := by exact_mod_cast hm2
    have key : ∀ S : Finset ℕ, q*(((n+2)/(4*R+9) : ℕ):ℝ) ≤ (S.card:ℝ) →
        (∀ k ∈ S, k < (n+2)/(4*R+9) ∧ ∀ j, ω (blockCoord R (k,j)) ∈
          Set.Icc (spreadTime R*(boxCentre R j-boxRadius R))
            (spreadTime R*(boxCentre R j+boxRadius R))) →
        2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
      intro S hcardS hS
      refine spread_floor_of_scaled_boxes ω R hT S (fun k hk => ⟨?_,(hS k hk).2⟩) ht
        (mul_le_of_le_one_right hT.le ht1) ?_ hV hspread hz
      · exact (Nat.mul_le_mul_left (4*R+9) (Nat.succ_le_of_lt (hS k hk).1)).trans hm1
      · have h1 : 4*(4*(R:ℝ)+9)*spreadCount R ≤ (n:ℝ)*t^(R+1)*(q*spreadTime R^(R+1)) :=
          (div_le_iff₀ (by positivity)).mp hc
        rw [mul_pow]
        have hX : 0 ≤ spreadTime R^(R+1)*t^(R+1) := by positivity
        have h2 := mul_le_mul_of_nonneg_right hm2' (mul_nonneg hq.le hX)
        have h4 := mul_le_mul_of_nonneg_right hcardS hX
        have hL : (0:ℝ) < 2*(4*(R:ℝ)+9) := by positivity
        have h5 := mul_le_mul_of_nonneg_left h4 hL.le
        refine le_of_mul_le_mul_left ?_ hL
        linarith only [h1,h2,h5]
    exact key _ hQ fun k hk => ⟨mem_range.mp (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  · -- later dates: the windows at the scale t_R/2^k with 2^(k-1) ≤ t < 2^k
    obtain ⟨m,hm_lo,hm_hi⟩ := exists_nat_pow_near ht1.le (by norm_num : (1:ℝ) < 2)
    obtain ⟨j,hjdef⟩ : ∃ j : ℕ, j=max (m+1) j₀ := ⟨_,rfl⟩
    have hkj : m+1 ≤ j := by
      rw [hjdef]
      exact le_max_left _ _
    have hj₀j : j₀ ≤ j := by
      rw [hjdef]
      exact le_max_right _ _
    -- the blocks used fit into the chain
    have hsize : (4*R+9)*(M₀*2^(D*j)) ≤ n+2 := by
      rcases le_total (m+1) j₀ with h | h
      · rw [hjdef,max_eq_right h]
        exact hn₀.trans (Nat.le_add_right _ _)
      · rw [hjdef,max_eq_left h]
        have h2m : (2:ℝ)^(D*(m+1))=2^D*(2^m)^D := by
          rw [mul_add,mul_one,pow_add,pow_mul' 2 D m]
          ring
        have hpow : ((2:ℝ)^m)^D ≤ t^D := pow_le_pow_left₀ (by positivity) hm_lo D
        have h3 := mul_le_mul_of_nonneg_left hpow
          (by positivity : (0:ℝ) ≤ (4*(R:ℝ)+9)*M₀*2^D)
        have hnat : (((4*R+9)*(M₀*2^(D*(m+1))) : ℕ):ℝ) ≤ (n:ℝ) := by
          push_cast
          rw [h2m]
          linarith only [h3,hC]
        exact (Nat.cast_le.mp hnat).trans (Nat.le_add_right _ _)
    have hlamt : scaleAt R (m+1)*t ≤ spreadTime R := by
      rw [scaleAt,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hm_hi.le hT.le
    have hlow : spreadTime R/2 ≤ scaleAt R (m+1)*t := by
      rw [scaleAt,div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ]
      have h := mul_le_mul_of_nonneg_left hm_lo hT.le
      linarith only [h]
    have key : ∀ S : Finset ℕ, (N':ℝ) ≤ (S.card:ℝ) →
        (∀ i ∈ S, i < M₀*2^(D*j) ∧ ∀ b, ω (blockCoord R (i,b)) ∈
          Set.Icc (scaleAt R (m+1)*(boxCentre R b-boxRadius R))
            (scaleAt R (m+1)*(boxCentre R b+boxRadius R))) →
        2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
      intro S hcardS hS
      refine spread_floor_of_scaled_boxes ω R (scaleAt_pos R (m+1)) S
        (fun i hi => ⟨?_,(hS i hi).2⟩) ht hlamt ?_ hV hspread hz
      · exact (Nat.mul_le_mul_left (4*R+9) (Nat.succ_le_of_lt (hS i hi).1)).trans hsize
      · have hY : 0 ≤ (scaleAt R (m+1)*t)^(R+1) :=
          pow_nonneg (mul_nonneg (scaleAt_pos R (m+1)).le ht.le) _
        have hpow2 : (spreadTime R/2)^(R+1) ≤ (scaleAt R (m+1)*t)^(R+1) :=
          pow_le_pow_left₀ (by positivity) hlow _
        have hN : 2*spreadCount R*(2/spreadTime R)^(R+1) ≤ (N':ℝ) := by
          rw [hN']
          exact Nat.le_ceil _
        have e : (2/spreadTime R)^(R+1)*(spreadTime R/2)^(R+1)=1 := by
          rw [←mul_pow,show 2/spreadTime R*(spreadTime R/2)=1 by field_simp,one_pow]
        have h3 := mul_le_mul_of_nonneg_right hN
          (by positivity : (0:ℝ) ≤ (spreadTime R/2)^(R+1))
        have h3' : 2*spreadCount R ≤ (N':ℝ)*(spreadTime R/2)^(R+1) := by
          calc 2*spreadCount R=2*spreadCount R*((2/spreadTime R)^(R+1)*(spreadTime R/2)^(R+1)) := by
                rw [e,mul_one]
            _ = 2*spreadCount R*(2/spreadTime R)^(R+1)*(spreadTime R/2)^(R+1) := by ring
            _ ≤ _ := h3
        have h1 := mul_le_mul_of_nonneg_right hcardS hY
        have h2 := mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg N' : (0:ℝ) ≤ N')
        linarith only [h1,h2,h3']
    exact key _ (hj₀ j hj₀j (m+1) hkj) fun i hi =>
      ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

#print axioms scaled_box_counts
#print axioms gaussian_spread_floor_polynomial
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
