import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.TailFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.Horizon

/-!
# At a fixed date the spread of a fit grows like log K / log log K

Fix R, put B = 4R+4 and cut the rows of the disorder into blocks of 4B+9 rows.
A block serves the scale λ_k = 2^(-k-1) when all its 12(4B+9) couplings lie
within λ_k η_B of λ_k times the centre of the box (η_B = 1/(200(B+1))); the
box has Gaussian mass at least (2 φ η_B λ_k)^(12(4B+9)). The floor from
windows of relative accuracy 1/B needs N_R = ⌈66 (R+1)!/T_B^(R+1)⌉ such
blocks for the dates 2^k T_B ≤ t ≤ 2^(k+1) T_B, T_B = 1/(64(B+2)²). Among

  M(R,k) = ⌈(2 N_R + 8 · 4^(R+k)) / (2 φ η_B λ_k)^(12(4B+9))⌉

independent blocks fewer than N_R lie in the box with probability at most
2/4^(R+k). By Borel-Cantelli over the pairs (R,k):

  almost surely, for all large K: if (10⁴ (R+1) 2^k)^(200(R+2)) ≤ K - 2 and
  2^k T_B ≤ t ≤ 2^(k+1) T_B, no unitary V of spread R has
  ‖exp(-itH) - zV‖ ≤ 2/5 for a phase z.

At a fixed date t the scale with 2^k ≤ t/T_B gives the condition
(10⁸ (R+1)³ (t+1))^(200(R+2)) ≤ K - 2; the finitely many R with T_B > t are
covered by the polynomial floor. Hence almost surely, at every date t > 0 and
for all large K, every unitary within 2/5 of exp(-itH) has spread at least of
order log K / log log K: the scale of the tail of the light cone.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator Classical ENNReal
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
open private interval_mass from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.PolynomialHorizon
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
private abbrev TIndex (R : ℕ) := Fin (4*(4*R+4)+9) × PathPauliDirections
private abbrev TBlock (R : ℕ) := TIndex R → ℝ

/-- **Many blocks in a fixed box.** Almost surely every long chain contains
at least N blocks of 4R+9 rows whose couplings lie in a given box. -/
theorem blocks_in_box_eventually (R N : ℕ) (lo hi : Fin (4*R+9) × PathPauliDirections → ℝ)
    (hbox : ∀ j, lo j < hi j) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, (N:ℝ) ≤ S.card ∧
      ∀ k ∈ S, (4*R+9)*(k+1) ≤ n+2 ∧ ∀ j, ω (blockCoord R (k,j)) ∈ Set.Icc (lo j) (hi j) := by
  obtain ⟨hq,hae⟩ := gaussian_disjoint_box_half_mass (blockCoord R) (blockCoord_injective R)
    lo hi hbox
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q=gaussianBoxMass lo hi/2 := ⟨_,rfl⟩
  rw [←hqd] at hq hae
  filter_upwards [hae] with ω hω
  have htend : Tendsto (fun n : ℕ => (n+2)/(4*R+9)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(4*R+9)*b,fun n hn =>
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [mul_comm]
        omega)⟩
  have htend' : Tendsto (fun n : ℕ => q*(((n+2)/(4*R+9) : ℕ):ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hq (tendsto_natCast_atTop_atTop.comp htend)
  filter_upwards [htend.eventually hω,htend'.eventually_ge_atTop (N:ℝ)] with n hQ hN
  refine ⟨(Finset.range ((n+2)/(4*R+9))).filter
    (fun k => ∀ j, ω (blockCoord R (k,j)) ∈ Set.Icc (lo j) (hi j)),hN.trans hQ,fun k hk => ?_⟩
  exact ⟨(Nat.mul_le_mul_left (4*R+9) (Nat.succ_le_of_lt
    (mem_range.mp (mem_filter.mp hk).1))).trans (Nat.mul_div_le _ _),(mem_filter.mp hk).2⟩

section Box

theorem tailRadius_le_one (B : ℕ) : tailRadius B ≤ 1 := by
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  unfold tailRadius
  rw [div_le_one (by positivity)]
  linarith only [hB]

/-- The box of the window of 4R+5 bonds, scaled by lam. -/
def tailBox (R : ℕ) (lam : ℝ) : Set (TBlock R) :=
  Set.univ.pi fun j => Set.Icc (lam*(boxCentre (4*R+4) j-tailRadius (4*R+4)))
    (lam*(boxCentre (4*R+4) j+tailRadius (4*R+4)))

theorem measurableSet_tailBox (R : ℕ) (lam : ℝ) : MeasurableSet (tailBox R lam) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc

/-- Mass of the scaled box per unit of scale and per coordinate. -/
def tailRate (R : ℕ) : ℝ := 2*gaussianDensityFloor*tailRadius (4*R+4)

theorem tailRate_pos (R : ℕ) : 0 < tailRate R := by
  have h1 := gaussianDensityFloor_pos
  have h2 := tailRadius_pos (4*R+4)
  unfold tailRate
  positivity

/-- **Mass of a scaled tail box.** -/
theorem tailBox_mass (R : ℕ) {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1/2) :
    (tailRate R*lam)^(12*(4*(4*R+4)+9)) ≤
      (Measure.infinitePi fun _ : TIndex R => gaussianReal 0 1).real (tailBox R lam) := by
  have hr := tailRadius_pos (4*R+4)
  have hlr : lam*tailRadius (4*R+4) ≤ 1/2 := by
    have h := mul_le_mul hlam' (tailRadius_le_one (4*R+4)) hr.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [h]
  have hcoord (j : TIndex R) : ENNReal.ofReal (tailRate R*lam) ≤ gaussianReal 0 1
      (Set.Icc (lam*(boxCentre (4*R+4) j-tailRadius (4*R+4)))
        (lam*(boxCentre (4*R+4) j+tailRadius (4*R+4)))) := by
    have hc : boxCentre (4*R+4) j= -1 ∨ boxCentre (4*R+4) j=0 := by
      unfold boxCentre
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h := interval_mass (l := lam*(boxCentre (4*R+4) j-tailRadius (4*R+4)))
      (u := lam*(boxCentre (4*R+4) j+tailRadius (4*R+4)))
      (by rcases hc with h | h <;> rw [h] <;> linarith only [hlr,hlam,hlam'])
      (by rcases hc with h | h <;> rw [h] <;> linarith only [hlr,hlam,hlam'])
    have e : gaussianDensityFloor*(lam*(boxCentre (4*R+4) j+tailRadius (4*R+4))-
        lam*(boxCentre (4*R+4) j-tailRadius (4*R+4)))=tailRate R*lam := by
      unfold tailRate
      ring
    rwa [e] at h
  have hbase : 0 ≤ tailRate R*lam := (mul_pos (tailRate_pos R) hlam).le
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.infinitePi_eq_pi,tailBox,Measure.pi_pi]
  refine le_trans ?_ (Finset.prod_le_prod' (s := Finset.univ) fun i _ => hcoord i)
  rw [Finset.prod_const,Finset.card_univ,card_blockIndex (4*R+4),←ENNReal.ofReal_pow hbase]

end Box

section Counts

/-- Number of good blocks needed against spread R. -/
def tailGood (R : ℕ) : ℕ := ⌈tailCount R (4*R+4)⌉₊

/-- Number of blocks searched for the spread R at the scale k. -/
def tailSearch (R k : ℕ) : ℕ :=
  ⌈(2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k))/(tailRate R*wideScale k)^(12*(4*(4*R+4)+9))⌉₊

/-- Length of a chain containing these blocks. -/
def tailReach (R k : ℕ) : ℕ := (4*(4*R+4)+9)*tailSearch R k

theorem tailSearch_mass (R k : ℕ) :
    2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k) ≤ (tailSearch R k:ℝ)*
      (Measure.infinitePi fun _ : TIndex R => gaussianReal 0 1).real
        (tailBox R (wideScale k)) := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a=(tailRate R*wideScale k)^(12*(4*(4*R+4)+9)) := ⟨_,rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact pow_pos (mul_pos (tailRate_pos R) (wideScale_pos k)) _
  have h1 : (2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k))/a ≤ (tailSearch R k:ℝ) := by
    rw [ha]
    exact Nat.le_ceil _
  have h2 := tailBox_mass R (wideScale_pos k) (wideScale_le_half k)
  rw [←ha] at h2
  have h3 : 2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k) ≤ (tailSearch R k:ℝ)*a := (div_le_iff₀ ha0).mp h1
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- The disorders with fewer than N_R blocks in the box of (R,k) among the
first tailSearch R k blocks. -/
private def scarce (R k : ℕ) : Set PathPauliDisorder :=
  {ω | (((Finset.range (tailSearch R k)).filter (fun i =>
    (fun b : TIndex R => ω (blockCoord (4*R+4) (i,b))) ∈ tailBox R (wideScale k))).card : ℝ) <
      tailGood R}

private theorem scarce_le (R k : ℕ) :
    pathPauliDisorderLaw (scarce R k) ≤ ENNReal.ofReal (2/4^(R+k)) := by
  let μ : Measure (TBlock R) := Measure.infinitePi fun _ => gaussianReal 0 1
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hread : MeasurePreserving (fun (ω : PathPauliDisorder) (i : ℕ) (b : TIndex R) =>
      ω (blockCoord (4*R+4) (i,b))) pathPauliDisorderLaw (Measure.infinitePi fun _ : ℕ => μ) :=
    SpanningDensity.FixedHorizon.disjoint_window_law (gaussianReal 0 1) (blockCoord (4*R+4))
      (blockCoord_injective (4*R+4))
  have hmass : 2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k) ≤
      (tailSearch R k:ℝ)*μ.real (tailBox R (wideScale k)) := tailSearch_mass R k
  have h4 : (0:ℝ) < 4^(R+k) := by positivity
  have hG0 : (0:ℝ) ≤ tailGood R := Nat.cast_nonneg _
  have hpos : 0 < (tailSearch R k:ℝ)*μ.real (tailBox R (wideScale k)) := by
    linarith only [hmass,h4,hG0]
  have htail := iid_box_count_lower_tail μ (measurableSet_tailBox R (wideScale k))
    (tailSearch R k) hpos
  have hsub : scarce R k ⊆ (fun (ω : PathPauliDisorder) (i : ℕ) (b : TIndex R) =>
      ω (blockCoord (4*R+4) (i,b))) ⁻¹' {x : ℕ → TBlock R |
        (((Finset.range (tailSearch R k)).filter
          (fun i => x i ∈ tailBox R (wideScale k))).card : ℝ) <
            tailSearch R k*μ.real (tailBox R (wideScale k))/2} := by
    intro ω hω
    have hω' : (((Finset.range (tailSearch R k)).filter (fun i =>
        (fun b : TIndex R => ω (blockCoord (4*R+4) (i,b))) ∈ tailBox R (wideScale k))).card : ℝ) <
          tailGood R := hω
    show (((Finset.range (tailSearch R k)).filter (fun i =>
        (fun b : TIndex R => ω (blockCoord (4*R+4) (i,b))) ∈ tailBox R (wideScale k))).card : ℝ) <
          tailSearch R k*μ.real (tailBox R (wideScale k))/2
    linarith only [hω',hmass,h4]
  refine (measure_mono hsub).trans ((Measure.le_map_apply hread.measurable.aemeasurable _).trans ?_)
  rw [hread.map_eq]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ hpos h4]
  linarith only [hmass,h4,hG0]

/-- **All spreads and scales at once.** Almost surely, for all large j, each
pair (R, j-R), R ≤ j, has at least N_R blocks in its box among the first
tailSearch R (j-R) blocks. -/
theorem tail_window_counts :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop, ∀ R ≤ j,
      (tailGood R:ℝ) ≤ (((Finset.range (tailSearch R (j-R))).filter (fun i =>
        (fun b : TIndex R => ω (blockCoord (4*R+4) (i,b))) ∈
          tailBox R (wideScale (j-R)))).card : ℝ) := by
  let bad (j : ℕ) : Set PathPauliDisorder := ⋃ R ∈ Finset.range (j+1), scarce R (j-R)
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
        ≤ ∑ R ∈ Finset.range (j+1), pathPauliDisorderLaw (scarce R (j-R)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _R ∈ Finset.range (j+1), ENNReal.ofReal (2/4^j) :=
          Finset.sum_le_sum fun R hR => by
            have h := scarce_le R (j-R)
            rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hR))] at h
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
  filter_upwards [hω] with j hj R hR
  by_contra hcon
  push Not at hcon
  exact hj (Set.mem_iUnion₂.mpr ⟨R,Finset.mem_range.mpr (Nat.lt_succ_of_le hR),hcon⟩)

end Counts

theorem wideScale_tail_dates {k : ℕ} {T t : ℝ} (h1 : 2^k*T ≤ t) (h2 : t ≤ 2^(k+1)*T) :
    T/2 ≤ wideScale k*t ∧ wideScale k*t ≤ T := by
  have hp : (0:ℝ) < 2^(k+1) := by positivity
  have e : wideScale k*t=t/2^(k+1) := by
    unfold wideScale
    ring
  have e2 : (2:ℝ)^(k+1)=2*2^k := by ring
  rw [e]
  constructor
  · rw [le_div_iff₀ hp,e2]
    linarith only [h1]
  · rw [div_le_iff₀ hp,mul_comm]
    exact h2

/-- **Reach of the tail windows.** Almost surely, for all large chains of
K = n+2 sites: whenever the chain contains the blocks searched for the pair
(R,k), no unitary of spread R is within 2/5 of exp(-itH) up to a phase at the
dates 2^k T_B ≤ t ≤ 2^(k+1) T_B, B = 4R+4. -/
theorem gaussian_tail_reach :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ R k : ℕ, tailReach R k ≤ n+2 →
      ∀ t : ℝ, 2^k*tailDate (4*R+4) ≤ t → t ≤ 2^(k+1)*tailDate (4*R+4) → ∀ V : Reg (n+2),
        V ∈ unitary (Reg (n+2)) → HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  have hall : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ p : ℕ × ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset ℕ, (tailGood p.1:ℝ) ≤ S.card ∧ ∀ i ∈ S, (4*(4*p.1+4)+9)*(i+1) ≤ n+2 ∧
        ∀ b, ω (blockCoord (4*p.1+4) (i,b)) ∈ Set.Icc
          (wideScale p.2*(boxCentre (4*p.1+4) b-tailRadius (4*p.1+4)))
          (wideScale p.2*(boxCentre (4*p.1+4) b+tailRadius (4*p.1+4))) :=
    ae_all_iff.mpr fun p => blocks_in_box_eventually (4*p.1+4) (tailGood p.1) _ _ (fun b =>
      mul_lt_mul_of_pos_left (by linarith only [tailRadius_pos (4*p.1+4)]) (wideScale_pos p.2))
  filter_upwards [tail_window_counts,hall] with ω hBC hpairs
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hBC
  filter_upwards [(eventually_all_finset (Finset.range j₀ ×ˢ Finset.range j₀)).mpr
    fun p _ => hpairs p] with n hn R k hreach t ht1 ht2 V hV hspread z hz
  have hblocks : ∃ S : Finset ℕ, (tailGood R:ℝ) ≤ S.card ∧ ∀ i ∈ S,
      (4*(4*R+4)+9)*(i+1) ≤ n+2 ∧ ∀ b, ω (blockCoord (4*R+4) (i,b)) ∈ Set.Icc
        (wideScale k*(boxCentre (4*R+4) b-tailRadius (4*R+4)))
        (wideScale k*(boxCentre (4*R+4) b+tailRadius (4*R+4))) := by
    rcases lt_or_ge (R+k) j₀ with h | h
    · exact hn (R,k) (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
    · have hc := hj₀ (R+k) h R (Nat.le_add_right R k)
      rw [Nat.add_sub_cancel_left] at hc
      refine ⟨_,hc,fun i hi => ⟨?_,fun b => Set.mem_univ_pi.mp (mem_filter.mp hi).2 b⟩⟩
      have hi' := mem_range.mp (mem_filter.mp hi).1
      exact (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi')).trans hreach
  obtain ⟨S,hS,hSb⟩ := hblocks
  obtain ⟨hd1,hd2⟩ := wideScale_tail_dates ht1 ht2
  refine tail_floor_of_scaled_boxes ω (R := R) (B := 4*R+4) le_rfl (wideScale_pos k) S hSb hd1 hd2
    ?_ hV hspread hz
  exact (Nat.le_ceil _).trans hS

section Explicit

/-- **Length of chain needed for the pair (R,k).** -/
theorem tailReach_le (R k : ℕ) :
    (tailReach R k:ℝ) ≤ ((10:ℝ)^4*((R:ℝ)+1)*2^k)^(200*(R+2)) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d=12*(4*(4*R+4)+9) := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X : ℝ, X=(10:ℝ)^4*((R:ℝ)+1)*2^k := ⟨_,rfl⟩
  rw [←hX]
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have h2k : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hXge : (10:ℝ)^4*((R:ℝ)+1) ≤ X := by
    rw [hX]
    exact le_mul_of_one_le_right (by positivity) h2k
  have hX2k : (2:ℝ)^k ≤ X := by
    rw [hX]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith only [hR0])
  have hX1 : (1:ℝ) ≤ X := h2k.trans hX2k
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le one_pos hX1
  have hXR : (R:ℝ)+1 ≤ X := by linarith only [hXge,hR0]
  have hX142 : (142:ℝ) ≤ X := by linarith only [hXge,hR0]
  have hX4 : (4:ℝ) ≤ X := by linarith only [hX142]
  have hX50 : 2*(16*(R:ℝ)+25) ≤ X := by linarith only [hXge,hR0]
  -- the mass of one coordinate
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a=tailRate R*wideScale k := ⟨_,rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact mul_pos (tailRate_pos R) (wideScale_pos k)
  have haX : 1 ≤ a*X := by
    have e : a*X=gaussianDensityFloor*(50*((R:ℝ)+1)/(4*(R:ℝ)+5)) := by
      rw [ha,hX,tailRate,tailRadius,wideScale,pow_succ]
      push_cast
      field_simp
      ring
    have h1 : (5:ℝ) ≤ 50*((R:ℝ)+1)/(4*(R:ℝ)+5) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hR0]
    rw [e]
    calc (1:ℝ)=1/5*5 := by norm_num
      _ ≤ _ := mul_le_mul gaussianDensityFloor_ge h1 (by norm_num) gaussianDensityFloor_pos.le
  have hinv : 1/a^d ≤ X^d := by
    rw [div_le_iff₀ (pow_pos ha0 d)]
    calc (1:ℝ) ≤ (a*X)^d := one_le_pow₀ haX
      _ = X^d*a^d := by rw [mul_pow,mul_comm]
  -- the number of good blocks
  have hcount : tailCount R (4*R+4) ≤ 66*X^(3*R+3) := by
    have hF : (((R+1).factorial:ℕ):ℝ) ≤ X^(R+1) := by
      have h := Nat.factorial_le_pow (R+1)
      have h' : (((R+1).factorial:ℕ):ℝ) ≤ ((R:ℝ)+1)^(R+1) := by exact_mod_cast h
      exact h'.trans (pow_le_pow_left₀ (by positivity) hXR _)
    have hT : 1/tailDate (4*R+4) ≤ X^2 := by
      rw [tailDate,one_div_one_div]
      push_cast
      have h := mul_le_mul hXge hXge (by positivity) (by positivity)
      nlinarith only [h,hR0]
    have hTp : (1/tailDate (4*R+4))^(R+1) ≤ (X^2)^(R+1) :=
      pow_le_pow_left₀ (by rw [one_div]; exact (inv_pos.mpr (tailDate_pos _)).le) hT _
    have e : tailCount R (4*R+4)=66*((R+1).factorial:ℝ)*(1/tailDate (4*R+4))^(R+1) := by
      rw [tailCount,_root_.one_div_pow]
      ring
    rw [e]
    calc 66*((R+1).factorial:ℝ)*(1/tailDate (4*R+4))^(R+1) ≤ 66*X^(R+1)*(X^2)^(R+1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hTp
            (pow_nonneg (by rw [one_div]; exact (inv_pos.mpr (tailDate_pos _)).le) _)
            (by positivity)
      _ = 66*X^(3*R+3) := by ring
  have hXp : (1:ℝ) ≤ X^(3*R+3) := one_le_pow₀ hX1
  have hgood : (tailGood R:ℝ) ≤ 67*X^(3*R+3) := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ tailCount R (4*R+4) by
      unfold tailCount
      exact div_nonneg (by positivity) (pow_nonneg (tailDate_pos _).le _))
    change (⌈tailCount R (4*R+4)⌉₊:ℝ) ≤ _
    linarith only [h,hcount,hXp]
  have h4k : (4:ℝ)^k=(2^k)^2 := by
    rw [←pow_mul,mul_comm,pow_mul]
    norm_num
  have h4 : (4:ℝ)^(R+k) ≤ X^(3*R+3) := by
    have h1 : (4:ℝ)^(R+k) ≤ X^R*X^2 := by
      rw [pow_add,h4k]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hX4 R)
        (pow_le_pow_left₀ (by positivity) hX2k 2) (by positivity) (pow_nonneg hX0.le R)
    have h2 : X^R*X^2 ≤ X^(3*R+3) := by
      rw [←pow_add]
      exact pow_le_pow_right₀ hX1 (by omega)
    linarith only [h1,h2]
  have hnum : 2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k) ≤ X^(3*R+4) := by
    have e : X^(3*R+4)=X*X^(3*R+3) := by ring
    have h := mul_le_mul_of_nonneg_right hX142 (by linarith only [hXp] : (0:ℝ) ≤ X^(3*R+3))
    linarith only [hgood,h4,e,h]
  have hXd : (1:ℝ) ≤ X^d := one_le_pow₀ hX1
  have hSdef : tailSearch R k=⌈(2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k))/a^d⌉₊ := by
    rw [ha,hd]
    rfl
  have hS : (tailSearch R k:ℝ) < (2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k))/a^d+1 := by
    rw [hSdef]
    exact Nat.ceil_lt_add_one (div_nonneg (by positivity) (pow_nonneg ha0.le d))
  have h8 : (2*(tailGood R:ℝ)+8*(4:ℝ)^(R+k))/a^d ≤ X^(3*R+4)*X^d := by
    rw [←mul_one_div]
    exact mul_le_mul hnum hinv (by positivity) (by positivity)
  have hP1 : (1:ℝ) ≤ X^(3*R+4)*X^d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1) hXd
  have hB : (tailSearch R k:ℝ) ≤ 2*(X^(3*R+4)*X^d) := by linarith only [hS,h8,hP1]
  have hW : (tailReach R k:ℝ)=(16*(R:ℝ)+25)*(tailSearch R k:ℝ) := by
    unfold tailReach
    push_cast
    ring
  calc (tailReach R k:ℝ)=(16*(R:ℝ)+25)*(tailSearch R k:ℝ) := hW
    _ ≤ (16*(R:ℝ)+25)*(2*(X^(3*R+4)*X^d)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (2*(16*(R:ℝ)+25))*(X^(3*R+4)*X^d) := by ring
    _ ≤ X*(X^(3*R+4)*X^d) := mul_le_mul_of_nonneg_right hX50 (by positivity)
    _ = X^(3*R+5+d) := by ring
    _ ≤ X^(200*(R+2)) := pow_le_pow_right₀ hX1 (by omega)

/-- **Horizon of the tail floor.** Almost surely, for all large chains of
K = n+2 sites: if (10⁴ (R+1) 2^k)^(200(R+2)) ≤ n and 2^k T ≤ t ≤ 2^(k+1) T,
T = 1/(64(4R+6)²), then no unitary of spread R is within 2/5 of exp(-itH) up
to a phase. -/
theorem gaussian_tail_horizon :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ R k : ℕ,
      ((10:ℝ)^4*((R:ℝ)+1)*2^k)^(200*(R+2)) ≤ n → ∀ t : ℝ, 2^k*tailDate (4*R+4) ≤ t →
        t ≤ 2^(k+1)*tailDate (4*R+4) → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) →
          HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
            2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  filter_upwards [gaussian_tail_reach] with ω hω
  filter_upwards [hω] with n hn R k hK
  have h : tailReach R k ≤ n := by exact_mod_cast (tailReach_le R k).trans hK
  exact hn R k (by omega)

/-- **The spread of a fit at a fixed date.** Almost surely, at every date
t > 0, for all large chains of K = n+2 sites: no unitary of spread R with
(10⁸ (R+1)³ (t+1))^(200(R+2)) ≤ n is within 2/5 of exp(-itH) up to a phase.
At a fixed date the spread of every fit is at least of order
log K / log log K. -/
theorem gaussian_fixed_date_spread_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, ∀ R : ℕ,
      ((10:ℝ)^8*((R:ℝ)+1)^3*(t+1))^(200*(R+2)) ≤ n → ∀ V : Reg (n+2),
        V ∈ unitary (Reg (n+2)) → HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  choose c hc C hC hae using gaussian_spread_floor_polynomial
  filter_upwards [gaussian_tail_horizon,ae_all_iff.mpr hae] with ω hω hpoly t ht
  obtain ⟨R₀,hR₀⟩ : ∃ R₀ : ℕ, R₀=⌈1/t⌉₊ := ⟨_,rfl⟩
  -- the finitely many spreads below R₀: the polynomial floor
  have hev : ∀ R ∈ Finset.range R₀, ∀ᶠ n : ℕ in atTop, ∀ V : Reg (n+2),
      V ∈ unitary (Reg (n+2)) → HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
        2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ :=
    fun R _ => by
      have htR : 0 < t^(R+1) := by positivity
      have h1 : ∀ᶠ n : ℕ in atTop, c R ≤ (n:ℝ)*t^(R+1) :=
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (c R/t^(R+1))).mono fun n hn => by
          rwa [div_le_iff₀ htR] at hn
      have h2 : ∀ᶠ n : ℕ in atTop, C R*t^(12*(4*R+9)+2) ≤ n :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      filter_upwards [hpoly R,h1,h2] with n hn hn1 hn2 V hV hspread z hz
      exact hn t ht hn1 hn2 V hV hspread z hz
  filter_upwards [hω,(eventually_all_finset _).mpr hev] with n hn hfin R hR V hV hspread z hz
  rcases lt_or_ge R R₀ with hRR | hRR
  · exact hfin R (mem_range.mpr hRR) V hV hspread z hz
  -- a scale with 2^k T ≤ t < 2^(k+1) T
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hRt : 1 ≤ t*R := by
    have h : 1/t ≤ R := (Nat.le_ceil _).trans (by rw [←hR₀]; exact_mod_cast hRR)
    rwa [div_le_iff₀ ht,mul_comm] at h
  obtain ⟨T,hT⟩ : ∃ T : ℝ, T=tailDate (4*R+4) := ⟨_,rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    exact tailDate_pos _
  have hTinv : 1/T=64*(4*(R:ℝ)+6)^2 := by
    rw [hT,tailDate,one_div_one_div]
    push_cast
    ring
  have hTt : 1 ≤ t/T := by
    rw [div_eq_mul_one_div,hTinv]
    have h : (R:ℝ) ≤ 64*(4*(R:ℝ)+6)^2 := by nlinarith only [hR0]
    have h' := mul_le_mul_of_nonneg_left h ht.le
    linarith only [h',hRt]
  obtain ⟨k,hk1,hk2⟩ := exists_nat_pow_near hTt (by norm_num : (1:ℝ) < 2)
  have hd1 : 2^k*T ≤ t := by rwa [le_div_iff₀ hT0] at hk1
  have hd2 : t ≤ 2^(k+1)*T := by
    have h := (div_lt_iff₀ hT0).mp hk2
    linarith only [h]
  refine hn R k ?_ t (by rw [←hT]; exact hd1) (by rw [←hT]; exact hd2) V hV hspread z hz
  -- the reach condition
  have h2k : (2:ℝ)^k ≤ 2304*((R:ℝ)+1)^2*(t+1) := by
    have h1 : t/T=t*(64*(4*(R:ℝ)+6)^2) := by rw [div_eq_mul_one_div,hTinv]
    have h2 : 64*(4*(R:ℝ)+6)^2 ≤ 2304*((R:ℝ)+1)^2 := by nlinarith only [hR0]
    have h3 := mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : t*(2304*((R:ℝ)+1)^2) ≤ (t+1)*(2304*((R:ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    linarith only [hk1,h1,h3,h4]
  have hbase : (10:ℝ)^4*((R:ℝ)+1)*2^k ≤ (10:ℝ)^8*((R:ℝ)+1)^3*(t+1) := by
    have h := mul_le_mul_of_nonneg_left h2k (by positivity : (0:ℝ) ≤ (10:ℝ)^4*((R:ℝ)+1))
    have h' : (10:ℝ)^4*((R:ℝ)+1)*(2304*((R:ℝ)+1)^2*(t+1)) ≤ (10:ℝ)^8*((R:ℝ)+1)^3*(t+1) := by
      have e : (10:ℝ)^4*((R:ℝ)+1)*(2304*((R:ℝ)+1)^2*(t+1))=
          2304*(10:ℝ)^4*(((R:ℝ)+1)^3*(t+1)) := by ring
      have e2 : (10:ℝ)^8*((R:ℝ)+1)^3*(t+1)=(10:ℝ)^8*(((R:ℝ)+1)^3*(t+1)) := by ring
      rw [e,e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h,h']
  exact (pow_le_pow_left₀ (by positivity) hbase _).trans hR

end Explicit

#print axioms gaussian_tail_reach
#print axioms gaussian_tail_horizon
#print axioms gaussian_fixed_date_spread_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
