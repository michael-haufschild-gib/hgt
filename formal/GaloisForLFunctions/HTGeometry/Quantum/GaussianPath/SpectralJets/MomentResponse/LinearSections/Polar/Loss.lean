import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Products of real factors with linear sublevel bounds

Count dyadic losses, capped just above the total loss allowed.
A bound on each factor suffices even when the factors are dependent. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open MeasureTheory
variable {X J : Type} [MeasurableSpace X] [Fintype J]

def loss (M : ℕ) (y : ℝ) : ℕ :=
  ((range M).filter fun i => |y| < (1/2:ℝ)^i).card

private theorem price {M : ℕ} {y : ℝ} (h : loss M y < M) :
    (1/2:ℝ)^loss M y ≤ |y| := by
  by_contra! hh
  have hs : range (loss M y+1) ⊆ ((range M).filter fun i => |y| < (1/2:ℝ)^i) := by
    intro i hi
    have he : i ≤ loss M y := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (he.trans_lt h),hh.trans_le
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) he)⟩
  have hc : loss M y + 1 ≤ loss M y := by
    simpa only [card_range,loss] using card_le_card hs
  omega

private theorem loss_mean (μ : Measure X) [IsProbabilityMeasure μ] (M : ℕ) (f : X → ℝ)
    (hf : Measurable f) (h : ∀ r ∈ Set.Icc (0:ℝ) 1, μ.real {x | |f x| < r} ≤ r) :
    Integrable (fun x => (loss M (f x):ℝ)) μ ∧ (∫ x, (loss M (f x):ℝ) ∂μ) ≤ 2 := by
  let E (j : ℕ) := {x | |f x| < (1/2:ℝ)^j}
  let F (j : ℕ) := (E j).indicator (1 : X → ℝ)
  have hm (j) : MeasurableSet (E j) := measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const
  have he (x) : (loss M (f x):ℝ) = ∑ j ∈ range M, F j x := by
    simp only [F,Set.indicator_apply,Pi.one_apply,E,Set.mem_setOf_eq,sum_boole,loss]
  have hi (j) : Integrable (F j) μ := (integrable_const 1).indicator (hm j)
  have hb (j) : (∫ x, F j x ∂μ) ≤ (1/2:ℝ)^j :=
    (integral_indicator_one (μ:=μ) (hm j)).trans_le
      (h _ ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  apply (sum_le_sum (fun j _ => hb j)).trans
  have hq := geom_sum_mul (1/2:ℝ) M
  linarith only [hq,show 0 ≤ (1/2:ℝ)^M by positivity]

theorem product_tail (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) (hc : Fintype.card J ≤ d) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j))
    (h : ∀ j, ∀ r ∈ Set.Icc (0:ℝ) 1, μ.real {x | |f j x| < r} ≤ r) :
    μ.real {x | ∏ j, |f j x| < (1/2:ℝ)^(24*d)} ≤ 1/12 := by
  let M := 24*d
  let L (j : J) (x : X) := loss M (f j x)
  let T (x : X) : ℝ := ∑ j, (L j x:ℝ)
  have hi (j) := loss_mean μ M (f j) (hf j) (h j)
  have ht : Integrable T μ := integrable_finsetSum _ (fun j _ => (hi j).1)
  have hn : 0 ≤ᵐ[μ] T := ae_of_all _ fun x => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm : (∫ x, T x ∂μ) ≤ (d:ℝ)*2 := by
    unfold T L
    rw [integral_finsetSum _ (fun j _ => (hi j).1)]
    apply (sum_le_sum (fun j _ => (hi j).2)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
  have hs : {x | ∏ j, |f j x| < (1/2:ℝ)^M} ⊆ {x | (M:ℝ) ≤ T x} := by
    intro x hx
    by_contra! hh
    have he : T x = ((∑ j, L j x:ℕ):ℝ) := by rw [Nat.cast_sum]
    have hlt : ∑ j, L j x < M := by
      apply Nat.cast_lt (α:=ℝ) |>.mp
      rw [←he]
      exact lt_of_not_ge hh
    have hl (j) : L j x < M :=
      lt_of_le_of_lt (single_le_sum (f:=fun i => L i x) (fun _ _ => Nat.zero_le _) (mem_univ j)) hlt
    have hprod := prod_le_prod (s:=univ) (fun j _ =>
      show (0:ℝ) ≤ (1/2)^L j x by positivity) (fun j _ => price (hl j))
    rw [prod_pow_eq_pow_sum] at hprod
    exact (show (∏ j, |f j x|) < (1/2:ℝ)^M from hx).not_ge
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le).trans hprod)
  have hp : 0 < (M:ℝ) := by unfold M; positivity
  apply (measureReal_mono hs).trans
  apply le_of_mul_le_mul_left _ hp
  apply ((mul_meas_ge_le_integral_of_nonneg hn ht M).trans hm).trans_eq
  unfold M
  push_cast
  ring

#print axioms product_tail

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
