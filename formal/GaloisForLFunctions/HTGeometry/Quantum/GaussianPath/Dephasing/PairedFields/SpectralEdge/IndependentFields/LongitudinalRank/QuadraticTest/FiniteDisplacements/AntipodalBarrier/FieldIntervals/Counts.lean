import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Counting marked field settings from one-sided local detection -/

open Set Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

/-- If almost every field detects a marked point within b⁻ᴷ, fewer than aᴷ
marks cannot cover any fixed interval eventually, for 1 < a < b. The marked
sets need no measurability since the finite proposed covers are measurable. -/
theorem field_interval_counts (S : ℕ→Set ℝ) {a b : ℝ} (ha : 1<a) (hab : a<b)
    (h : ∀ᵐ y : ℝ ∂volume, ∀ᶠ k : ℕ in atTop, ∃ z∈S k, z∈Icc y (y+1/b^(k+3)))
    {l u : ℝ} (hlu : l<u) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℝ, (Q.card:ℝ)≤a^(k+3) →
      ∃ z∈S k, z∈Ioo l u ∧ z∉Q := by
  classical
  let δ (k : ℕ) := 1/b^(k+3)
  let Bad (k : ℕ) (Q : Finset ℝ) := (Q.card:ℝ)≤a^(k+3) ∧ S k∩Ioo l u⊆(Q:Set ℝ)
  let T (k : ℕ) := if e : ∃ Q, Bad k Q then e.choose else ∅
  have hT (k : ℕ) : ((T k).card:ℝ)≤a^(k+3) := by
    dsimp only [T]
    split
    · exact (Exists.choose_spec ‹∃ Q, Bad k Q›).1
    · simp only [Finset.card_empty,Nat.cast_zero]; positivity
  let B (k : ℕ) := ⋃ z∈T k, Icc (z-δ k) z
  have hb := (zero_lt_one.trans ha).trans hab
  have hμ (k : ℕ) : volume (B k)≤ENNReal.ofReal ((a/b)^(k+3)) := by
    calc volume (B k) ≤ ∑ z∈T k, volume (Icc (z-δ k) z) := measure_biUnion_finset_le _ _
         _ = ENNReal.ofReal (((T k).card:ℝ)*δ k) := by
           simp only [Real.volume_Icc,sub_sub_cancel,Finset.sum_const,nsmul_eq_mul,
             ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
         _ ≤ _ := ENNReal.ofReal_le_ofReal (by
           rw [div_pow,div_eq_mul_one_div]
           exact mul_le_mul_of_nonneg_right (hT k) (one_div_nonneg.mpr (pow_nonneg hb.le _)))
  have hgeo := (summable_nat_add_iff 3).mpr
    (summable_geometric_of_lt_one (div_nonneg (zero_lt_one.trans ha).le hb.le) ((div_lt_one hb).mpr hab))
  have hn : ∀ᵐ y : ℝ ∂volume, ∀ᶠ k : ℕ in atTop, y∉B k := ae_eventually_notMem
    (ne_top_of_le_ne_top hgeo.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hμ))
  have hI : volume (Ioo l u)≠0 := by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)).ne'
  obtain ⟨y,hy,hw,hfree⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI (ae_restrict_of_ae (h.and hn))
  have hz : Tendsto δ atTop (nhds 0) := by
    simpa only [δ,one_div,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb.le)
        (inv_lt_one_of_one_lt₀ (ha.trans hab))).comp (tendsto_add_atTop_nat 3)
  filter_upwards [hw,hfree,hz.eventually_lt_const (sub_pos.mpr hy.2)] with k hk hf he
  intro Q hQ
  by_contra! hcover
  have hbad : ∃ T, Bad k T := ⟨Q,hQ,fun z hz => hcover z hz.1 hz.2⟩
  have ht : Bad k (T k) := by simpa only [T,dif_pos hbad] using hbad.choose_spec
  obtain ⟨z,hzS,hyz⟩ := hk
  have hzu : z<u := by linarith only [hyz.2,he]
  have hzT := ht.2 ⟨hzS,hy.1.trans_le hyz.1,hzu⟩
  exact hf (mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hzT,by exact ⟨by linarith only [hyz.2],hyz.1⟩⟩⟩)

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
