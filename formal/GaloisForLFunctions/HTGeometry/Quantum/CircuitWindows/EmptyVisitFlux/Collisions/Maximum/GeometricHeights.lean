import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.MaximumIntervals.CriticalHeights
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.MaximumIntervals.ToleranceCover
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactSynthesis.DimensionBounds.MaximumWindows

/-! # Polynomially many critical heights detect relative drops of the orbit maximum -/
open Set Filter MeasureTheory Metric Topology
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open AccuracyScales.MaximumIntervals

/-- k+1 relative steps double the gate budget. -/
def tierRatio (k : ℕ) : ℝ := (2:ℝ)^(((k:ℝ)+1)⁻¹)

/-- Indices through the full synthesis cap. -/
def tierIndices (k : ℕ) : Finset ℕ := Finset.range ((k+1)*(6*(k+3))+1)

/-- Integer gate budgets on the geometric grid. -/
def tierBudget (k j : ℕ) : ℕ := ⌊(tierRatio k)^j⌋₊

theorem tierRatio_tendsto_one : Tendsto tierRatio atTop (𝓝 1) := by
  have h := (Real.continuous_const_rpow (by norm_num : (2:ℝ)≠0)).tendsto (0:ℝ)
  have ha : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  unfold tierRatio
  simpa only [Function.comp_def,Real.rpow_zero] using h.comp (tendsto_inv_atTop_zero.comp ha)

private theorem tierRatio_gt_one (k : ℕ) : 1 < tierRatio k :=
  Real.one_lt_rpow (by norm_num : 1 < (2:ℝ)) (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))

private theorem tierRatio_pow (k : ℕ) : (tierRatio k)^(k+1)=(2:ℝ) := by
  unfold tierRatio
  rw [←Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),Nat.cast_add,Nat.cast_one,
    inv_mul_cancel₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one).ne',Real.rpow_one]

private theorem bracket (k n : ℕ) (hcap : n ≤ 2^(6*(k+3))) :
    ∃ j∈tierIndices k, n ≤ tierBudget k j ∧ (tierBudget k j:ℝ) ≤ tierRatio k*((n:ℝ)+1) := by
  let r := tierRatio k
  have hr : 1 < r := tierRatio_gt_one k
  have hbase : r^(k+1)=(2:ℝ) := tierRatio_pow k
  have he : ∃ j : ℕ, (n:ℝ) ≤ r^j := by
    refine ⟨(k+1)*(6*(k+3)),?_⟩
    rw [pow_mul,hbase]
    exact_mod_cast hcap
  let j := Nat.find he
  have hj : (n:ℝ) ≤ r^j := Nat.find_spec he
  refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' he ?_)),
    Nat.le_floor hj,(Nat.floor_le (pow_nonneg (zero_lt_one.trans hr).le j)).trans ?_⟩
  · rw [pow_mul,hbase]
    exact_mod_cast hcap
  · cases heq : j with
    | zero =>
      simp only [pow_zero]
      exact one_le_mul_of_one_le_of_one_le hr.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    | succ l =>
      have hm : l < Nat.find he := by change l < j; omega
      have hl : r^l < (n:ℝ) := lt_of_not_ge (Nat.find_min he hm)
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (hl.trans (lt_add_one _)).le (zero_lt_one.trans hr).le

private theorem spanning_height {K n s m : ℕ} (H : selfAdjoint (DiagonalSynthesis.Register K))
    {ε δ : ℝ} (hm : IsRecurrentOrbitCircuitMaximumAt H ε m)
    (hn : IsRecurrentOrbitCircuitMaximumAt H (ε+δ) n) (hns : n ≤ s) (hsm : s < m) :
    ε < criticalHeight H s ∧ criticalHeight H s ≤ ε+δ := by
  obtain ⟨t,ht⟩ := required_at_some_date hm
  have hu : ε+δ ∈ upperBounds (range (orbitCircuitDistance H s)) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨z,hz,C,hc,hd⟩ := hn.1 u
    exact (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hc.trans hns,hd⟩
  have hfar : ε < orbitCircuitDistance H s t := lt_of_not_ge (fun h =>
    hsm.not_ge (ht s ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr h)))
  exact ⟨hfar.trans_le (le_csSup ⟨_,hu⟩ (mem_range_self t)),csSup_le (range_nonempty _) hu⟩

/-- Every relative drop of size 2^(1/(k+1)) places one geometric budget's
critical height between the two specified errors. -/
theorem height_of_relative_drop (k : ℕ) (H : selfAdjoint (DiagonalSynthesis.Register (k+3)))
    {ε δ : ℝ} {m n : ℕ} (he : 0 ≤ ε+δ) (hm : IsRecurrentOrbitCircuitMaximumAt H ε m)
    (hn : IsRecurrentOrbitCircuitMaximumAt H (ε+δ) n) (hdrop : tierRatio k*((n:ℝ)+1) < m) :
    ∃ j∈tierIndices k, ε < criticalHeight H (tierBudget k j) ∧ criticalHeight H (tierBudget k j) ≤ ε+δ := by
  have hcap := DiagonalSynthesis.MultiplexedPhases.maximum_le_dimension_squared (by omega) H he hn
  have hbin : 35*(2^(k+3))^2 ≤ (2:ℕ)^(6*(k+3)) := by
    calc 35*(2^(k+3))^2 ≤ 2^6*(2^(k+3))^2 := Nat.mul_le_mul_right _ (by norm_num : 35 ≤ (2:ℕ)^6)
         _ = 2^(6+(k+3)*2) := by rw [pow_add (2:ℕ) 6 ((k+3)*2),pow_mul (2:ℕ) (k+3) 2]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨j,hj,h₁,h₂⟩ := bracket k n (hcap.trans hbin)
  exact ⟨j,hj,spanning_height H hm hn h₁ (by exact_mod_cast h₂.trans_lt hdrop)⟩

/-- The one-sided tolerance intervals detecting a drop occupy at most
one error increment per tested geometric budget, even when they overlap. -/
theorem tier_cover_length (k : ℕ) (h : ℕ→ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    volume.real (⋃ j∈tierIndices k, Ico (h j-δ) (h j)) ≤ ((k+1)*(6*(k+3))+1:ℕ)*δ := by
  have hmass (j : ℕ) : volume.real (Ico (h j-δ) (h j))=δ := by
    rw [Measure.real,Real.volume_Ico,sub_sub_cancel,ENNReal.toReal_ofReal hδ]
  apply (measureReal_biUnion_finset_le (μ:=volume) (tierIndices k) (fun j => Ico (h j-δ) (h j))).trans
  simp only [hmass,Finset.sum_const,tierIndices,Finset.card_range,nsmul_eq_mul,le_refl]

/-- Exponentially thin neighborhoods of the polynomial-sized grid have
a zero-dimensional limsup, uniformly in the supplied heights. -/
theorem dimH_frequent_tier_heights (h : ℕ→ℕ→ℝ) :
    dimH {e : ℝ | ∃ᶠ k : ℕ in atTop, ∃ j∈tierIndices k, |e-h k j| ≤ Real.pi/(2:ℝ)^(k+3)}=0 := by
  apply le_antisymm ?_ bot_le
  apply dimH_le
  intro d hd
  by_contra hle
  have hs : 0 < (d:ℝ) := by
    have hh : (0:ℝ≥0∞) < (d:ℝ≥0∞) := lt_of_not_ge hle
    exact_mod_cast hh
  let r (k : ℕ) : ℝ := Real.pi*(1/2:ℝ)^k
  let z := (1/2:ℝ)^(d:ℝ)
  let C := (2*Real.pi)^(d:ℝ)
  let w (k : ℕ) := 20*((k:ℝ)+1)^2*C*z^k
  have hz₀ : 0 ≤ z := Real.rpow_nonneg (by norm_num) _
  have hz₁ : z < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  have hz : ‖z‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hz₀]
  have hs₀ := summable_geometric_of_lt_one hz₀ hz₁
  have hs₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hz
  have hs₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hz
  have hw : Summable w := by
    have hh := ((hs₂.add (hs₁.mul_left 2)).add hs₀).mul_left (20*C)
    apply hh.congr
    intro k
    dsimp only [w,Pi.add_apply]
    ring
  let X := {e : ℝ | ∃ᶠ k : ℕ in atTop, ∃ j∈tierIndices k, |e-h k j| ≤ Real.pi/(2:ℝ)^(k+3)}
  have hcost (k : ℕ) : ((tierIndices k).card:ℝ)*(2*r k)^(d:ℝ) ≤ w k := by
    have hdim : ((tierIndices k).card:ℝ) ≤ 20*((k:ℝ)+1)^2 := by
      simp only [tierIndices,Finset.card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      nlinarith only [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    have hscale : (2*r k)^(d:ℝ)=C*z^k := by
      unfold r C z
      rw [←mul_assoc,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by norm_num),
        ←Real.rpow_mul_natCast (by norm_num),mul_comm (k:ℝ) (d:ℝ)]
    rw [hscale]
    exact (mul_le_mul_of_nonneg_right hdim (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hz₀ _))).trans_eq (by ring)
  have hshort (k : ℕ) : Real.pi/(2:ℝ)^(k+3) ≤ r k := by
    change _ ≤ Real.pi*(1/2:ℝ)^k
    rw [one_div,inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hzero := ArithmeticDiscreteness.hausdorffMeasure_eq_zero_of_tail_covers (Complex.ofReal '' X)
    tierIndices (fun k j => (h k j:ℂ)) r w (d:ℝ) hs (fun k => by dsimp only [r]; positivity)
    (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) Real.pi_pos.le)
    (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul Real.pi)
    (fun k => by dsimp only [w,C]; positivity) hw hcost (by
      rintro N _ ⟨e,he,rfl⟩
      obtain ⟨k,hk,j,hj,hnear⟩ := frequently_atTop.mp he N
      refine mem_iUnion₂.mpr ⟨k,hk,mem_iUnion₂.mpr ⟨j,hj,?_⟩⟩
      rw [mem_closedBall,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
      exact hnear.trans (hshort k))
  rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl hs.le)] at hzero
  exact ENNReal.zero_ne_top (hzero.symm.trans hd)

#print axioms tier_cover_length
#print axioms height_of_relative_drop
#print axioms dimH_frequent_tier_heights
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
