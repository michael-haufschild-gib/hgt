import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.NarrowAxes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.LargeCharge

/-! # Centered cubes on every lattice through the identity -/

open Finset Set Filter MeasureTheory Real Topology
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
open BoundedCharge
noncomputable section

private theorem readout_product {I : Type} [Fintype I] [DecidableEq I] (m : I→ℤ) (p : I)
    (B : ℕ) (hB : ∑ i, (m i).natAbs≤B) {y : ℝ} (hy : 0<y) (hy' : y≤1) :
    (ENNReal.ofReal y)^Fintype.card I*(ENNReal.ofReal (((B:ℝ)+1)⁻¹))^B ≤
      ∏ i, ENNReal.ofReal (readoutWidth m p B y i) := by
  let S := univ.filter (fun j : {j : I // j≠p} => m j≠0)
  have hs : S.card≤B := calc
    S.card = ∑ _j ∈ S, 1 := by simp
    _ ≤ ∑ j ∈ S, (m j.val).natAbs := sum_le_sum fun j hj =>
      Int.natAbs_pos.mpr (mem_filter.mp hj).2
    _ ≤ ∑ j : {j : I // j≠p}, (m j.val).natAbs := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ ∑ i, (m i).natAbs := by
      rw [←Fintype.sum_subtype_add_sum_subtype (fun i : I => i≠p) (fun i => (m i).natAbs)]
      exact Nat.le_add_right _ _
    _ ≤ B := hB
  let a := ENNReal.ofReal (((B:ℝ)+1)⁻¹)
  have ha : a≤1 := ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) B]))
  have hw (i) : ENNReal.ofReal (readoutWidth m p B y i)=ENNReal.ofReal y*(if i∈S then a else 1) := by
    by_cases hm : m i.val=0 <;> simp [readoutWidth,S,hm,a,ENNReal.ofReal_mul hy.le]
  simp only [hw,prod_mul_distrib,prod_const,card_univ,prod_ite_mem,Finset.univ_inter]
  exact mul_le_mul' (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr hy') (Fintype.card_subtype_le _))
    (pow_le_pow_right_of_le_one' ha hs)

/-- A centered cube of side y keeps at least a fixed multiple of its
ambient Haar volume on every nonzero clock through the identity. The
constant is independent of dimension, step, frequencies and resonance. -/
theorem origin_cube_floor {y : ℝ} (hy : 0<y) (hy' : y≤1) :
    ∃ c : ℝ≥0∞, 0<c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I]
      (ω : I→ℝ), RationallyIndependentFrequency ω → ∀ τ : ℝ, τ≠0 →
      (ENNReal.ofReal y)^Fintype.card I*c ≤ atTop.liminf (fun N =>
        (integerClockPrefixLaw (fun n => finiteClockPhasePoint ω ((n:ℝ)*τ)) N : Measure (UnitAddTorus I)) (arcBox 0 (fun _ => y))) := by
  let B := ⌈2/y⌉₊
  let a := ENNReal.ofReal (((B:ℝ)+1)⁻¹)
  let c := min ((ENNReal.ofReal (1/2:ℝ))^B) (a^(B+1))
  have ha : 0<a := ENNReal.ofReal_pos.mpr (by positivity)
  have hc₁ : c≤1 := (min_le_left ..).trans (pow_le_one' (by norm_num : ENNReal.ofReal (1/2:ℝ)≤1) _)
  have hhalf : ENNReal.ofReal (1/2:ℝ)≠0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  refine ⟨c,lt_min (pos_iff_ne_zero.mpr (pow_ne_zero _ hhalf))
    (pos_iff_ne_zero.mpr (pow_ne_zero _ ha.ne')),?_⟩
  intro I _ _ ω hi τ hτ
  obtain ⟨m,k,hk,hgen⟩ := exists_resonance_generator ω hi hτ
  let V := (ENNReal.ofReal y)^Fintype.card I
  let z := atTop.liminf (fun N => (integerClockPrefixLaw (fun n => finiteClockPhasePoint ω ((n:ℝ)*τ)) N :
    Measure (UnitAddTorus I)) (arcBox 0 (fun _ => y)))
  change V*c≤z
  by_cases hbig : B≤chargeOn m univ
  · have h := large_charge_cube ω 0 τ m hgen hy hy' B (Nat.le_ceil _) hbig 0
    exact (mul_le_mul_right (min_le_left ..) V).trans (by simpa only [zero_add] using h)
  have hB : ∑ i, (m i).natAbs≤B := (lt_of_not_ge hbig).le
  by_cases hm : ∃ p, m p≠0
  · obtain ⟨p,hp⟩ := hm
    have hn := narrow_box ω m k hk hgen p hp B hB hy hy'
    have hb : V*a^B≤((m p).natAbs:ℝ≥0∞)*z := (readout_product m p B hB hy hy').trans hn
    have hL : (m p).natAbs≤B := (single_le_sum (f:=fun i => (m i).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ p)).trans hB
    have hLa : ((m p).natAbs:ℝ≥0∞)*a≤1 := by
      have hr : ((m p).natAbs:ℝ)*((B:ℝ)+1)⁻¹≤1 := by
        rw [←div_eq_mul_inv,div_le_one (by positivity)]
        linarith only [show ((m p).natAbs:ℝ)≤B by exact_mod_cast hL]
      simpa only [a,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
        using ENNReal.ofReal_le_ofReal hr
    calc
      _ ≤ V*a^(B+1) := mul_le_mul_right (min_le_right ..) _
      _ = V*a^B*a := by rw [pow_succ,mul_assoc]
      _ ≤ (((m p).natAbs:ℝ≥0∞)*z)*a := mul_le_mul_left hb _
      _ = (((m p).natAbs:ℝ≥0∞)*a)*z := mul_right_comm ..
      _ ≤ z := (mul_le_mul_left hLa z).trans_eq (one_mul _)
  · have hf : FreeAtStep ω τ := by
      intro w l hw
      obtain ⟨q,rfl⟩ := hgen w l hw
      have hz (i : I) : m i=0 := not_not.mp (not_exists.mp hm i)
      exact funext fun i => by simp only [hz,mul_zero,Pi.zero_apply]
    have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (affine_phaseLaw ω τ 0 hf)
      (isOpen_arcBox (0 : UnitAddTorus I) (fun _ => y))
    rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume,volume_arcBox _ _ (fun _ => hy')] at hh
    exact (mul_le_mul_right hc₁ V).trans (by simpa only [mul_one,zero_add,prod_const,card_univ] using hh)

#print axioms origin_cube_floor
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
