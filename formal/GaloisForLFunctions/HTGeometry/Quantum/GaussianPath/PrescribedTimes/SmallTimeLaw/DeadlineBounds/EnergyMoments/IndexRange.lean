import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.GaussianWeights

/-! # Relevant energy moment orders for a dilated Gaussian event -/

open MeasureTheory Real Set
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
open private weight_bounds from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.GaussianWeights
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Moment orders below this cutoff carry exponentially small total weight. -/
def lowerOrder (m : ℕ) (T : ℝ) := ⌊(T^2-1)/4⌋₊*m

/-- The omitted tail above this cutoff carries exponentially small total weight. -/
def upperOrder (m : ℕ) (T : ℝ) := ⌈2*(T^2-1)⌉₊*m

private theorem normalizer {T b c : ℝ} (ht : 0<T) (hc : 0<c) (he : T^2-b*(T^2-1)=c) :
    0<1-b*(1-T⁻¹^2) ∧ T⁻¹/sqrt (1-b*(1-T⁻¹^2))=1/sqrt c := by
  have h : 1-b*(1-T⁻¹^2)=c/T^2 := by rw [←he]; field_simp
  rw [h,sqrt_div hc.le,sqrt_sq ht.le]
  exact ⟨div_pos hc (sq_pos_of_pos ht),by field_simp⟩

private theorem remove_factor {β factor η e : ℝ} (hfactor : 0<factor) (he : 0≤e) {n m : ℕ}
    (hf : factor≤β^n) (h : β^(n*m)*e≤(factor*η)^m) : e≤η^m := by
  apply (mul_le_mul_iff_right₀ (pow_pos hfactor m)).mp
  rw [←mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hfactor.le hf m) he).trans
  simpa only [pow_mul] using h

/-- Both discarded ranges have exponentially small weight, uniformly over all events.
Bernoulli's inequality over one block of orders supplies the factor per coordinate. -/
theorem discarded_orders (A : Set (ι → ℝ)) (hA : MeasurableSet A) {T : ℝ} (hT : 2≤T) :
    let m := Fintype.card ι
    let p := (law ι).real ((fun x : ι → ℝ => T • x) ⁻¹' A)
    p-score A T⁻¹ (upperOrder m T) ∈ Icc 0 ((3/4:ℝ)^m) ∧
      score A T⁻¹ (lowerOrder m T) ∈ Icc 0 ((20/21:ℝ)^m) := by
  intro m p
  let g := T^2-1
  have ht : 0<T := by linarith only [hT]
  have hg : 1≤g := by dsimp only [g]; nlinarith only [hT,sq_nonneg (T-2)]
  have hg' := zero_lt_one.trans_le hg
  have hq : T⁻¹∈Ioc (0:ℝ) 1 := ⟨inv_pos.mpr ht,inv_le_one_of_one_le₀ (by linarith only [hT])⟩
  let d := 1/(2*g)
  have hd : 0<d := div_pos zero_lt_one (by positivity)
  have hprod : d*g=1/2 := by dsimp only [d]; field_simp
  let R := ⌈2*g⌉₊
  let L := ⌊g/4⌋₊
  have hR : 1≤(R:ℝ)*d := by
    rw [show (R:ℝ)*d=(R:ℝ)/(2*g) by dsimp only [d]; ring,one_le_div (by positivity)]
    exact Nat.le_ceil _
  have hL : (L:ℝ)*d≤1/8 := by
    calc
      _ ≤ g/4*d := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hd.le
      _ = _ := by linarith only [hprod]
  have hi := normalizer (b:=1+d) (c:=1/2) ht (by norm_num) (by change T^2-(1+d)*g=1/2; dsimp only [g] at *; linarith only [hprod])
  have lo := normalizer (b:=1-d) (c:=3/2) ht (by norm_num) (by change T^2-(1-d)*g=3/2; dsimp only [g] at *; linarith only [hprod])
  have hb : 1≤1+d := le_add_of_nonneg_right hd.le
  have hc : 1-d∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (show 0<2*g by positivity)).mpr (by linarith only [hg])),sub_le_self _ hd.le⟩
  obtain ⟨hpos,hH⟩ := score_remainder A hA hq hb hi.1 (R*m)
  simp only [inv_inv,hi.2] at hpos hH
  have hJ := score_head A hq hc lo.1 (L*m)
  rw [lo.2] at hJ
  have hn : 0≤score A T⁻¹ (L*m) := mul_nonneg (pow_nonneg hq.1.le _) (integral_nonneg fun x =>
    weight_nonneg _ ((weight_bounds (ι:=ι) hq (L*m)).1 x))
  refine ⟨⟨hpos,remove_factor (factor:=2) (by norm_num) hpos ?_ (hH.trans ?_)⟩,
    ⟨hn,remove_factor (factor:=7/8) (by norm_num) hn ?_ (hJ.trans ?_)⟩⟩
  · linarith only [one_add_mul_le_pow (a:=d) (by linarith only [hd]) R,hR]
  · apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (sqrt_pos.mpr (by norm_num))]
    have h : (2/3:ℝ)≤sqrt (1/2) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h]
  · have hf := one_add_mul_le_pow (a:= -d) (by linarith only [hc.1]) L
    rw [←sub_eq_add_neg] at hf
    linarith only [hL,hf]
  · apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (sqrt_pos.mpr (by norm_num))]
    have h : (6/5:ℝ)≤sqrt (3/2) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h]

end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
