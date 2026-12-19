import GaloisForLFunctions.HTGeometry.ConstraintRelativity.StochasticThreshold
import GaloisForLFunctions.HTGeometry.CountableWeightedDirac
import GaloisForLFunctions.HTGeometry.HamburgerBoundaryKernel
import GaloisForLFunctions.HTGeometry.MomentFunctionalPositivity

/-!
# The probability measure selected by a channel

When the transferred fraction c does not exceed one, the normalized
response has an explicit probability measure on the unit interval.
Above one no positive measure anywhere on the real line is possible.
The obstruction is a finite list of readings.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "w" => geometricKallenLehmannWeight
local notation "ξ" => geometricKallenLehmannNode
local notation "M" => geometricKallenLehmannMoment

open MeasureTheory
open scoped ENNReal

variable {c : ℝ}

def measure (a b c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-c) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal c • countableWeightedDirac (w a) (ξ b)

def RepresentsMoments (f : ℕ → ℝ) (μ : Measure ℝ) :=
  (∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ) ∧ ∀ n : ℕ, f n = ∫ x, x^n ∂μ

theorem squares_of_measure {μ : Measure ℝ} {f : ℕ → ℝ} (h : RepresentsMoments f μ) (n : ℕ) :
    PositiveAt f n := by
  intro p
  have u := hankelForm_nonneg f h.2 h.1 (fun i : Fin (n+1) => p i.val)
  unfold energy
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (n+1),
    p i * p j * f (i+j)) (n+1)]
  apply u.trans_eq
  exact Finset.sum_congr rfl fun i _ =>
    Fin.sum_univ_eq_sum_range (fun j => p i.val * p j * f (i.val+j)) _

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem geometric_measure :
    RepresentsMoments (M a b) (countableWeightedDirac (w a) (ξ b)) := by
  have hp := geometricKallenLehmannWeight_nonneg ha.le hu.le
  have hi (n : ℕ) : Integrable (fun x : ℝ => x^n) (countableWeightedDirac (w a) (ξ b)) := by
    refine integrable_countableWeightedDirac hp ?_ ?_
    · exact (show Continuous (fun x : ℝ => x^n) by fun_prop).aestronglyMeasurable
    simpa only [abs_pow] using
      summable_geometricKallenLehmannWeight_mul_node_abs_pow ha.le hu hb.le hv.le n
  refine ⟨hi,fun n => ?_⟩
  rw [integral_countableWeightedDirac hp (hi n)]
  exact geometricKallenLehmannMoment_eq_tsum ha.le hu hb.le hv.le n

theorem represents (hc : 0 ≤ c) (ht : c ≤ 1) : RepresentsMoments (response a b c) (measure a b c) := by
  obtain ⟨h,f⟩ := geometric_measure ha hu hb hv
  have he (j : ℕ) : Integrable (fun x : ℝ => x^j)
      (ENNReal.ofReal (1-c) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (f := fun x : ℝ => x^j) (a := (0 : ℝ)) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hg (j : ℕ) : Integrable (fun x : ℝ => x^j)
      (ENNReal.ofReal c • countableWeightedDirac (w a) (ξ b)) :=
    (h j).smul_measure ENNReal.ofReal_ne_top
  refine ⟨fun j => (he j).add_measure (hg j),fun j => ?_⟩
  rw [measure,integral_add_measure (he j) (hg j),integral_smul_measure,integral_smul_measure,
    integral_dirac,← f,ENNReal.toReal_ofReal (sub_nonneg.mpr ht),ENNReal.toReal_ofReal hc,
    smul_eq_mul,smul_eq_mul,response]
  by_cases hj : j = 0
  · subst j
    simp only [if_true,geometricKallenLehmannMoment,pow_zero,mul_one,
      div_self (sub_pos.mpr hu).ne',sub_add_cancel]
  rw [if_neg hj,zero_pow hj,mul_zero,zero_add]

theorem representable (hc : 0 ≤ c) :
    (∃ μ, RepresentsMoments (response a b c) μ) ↔ c ≤ 1 :=
  ⟨fun ⟨_,u⟩ => (every_degree ha hu hb hv hc).mp (squares_of_measure u),
    fun ht => ⟨_,represents ha hu hb hv hc ht⟩⟩

theorem probability (hc : 0 ≤ c) (ht : c ≤ 1) :
    IsProbabilityMeasure (measure a b c) ∧ measure a b c (Set.Icc 0 1)ᶜ = 0 ∧
      measure a b c {0} = ENNReal.ofReal (1-c) := by
  have h := represents ha hu hb hv hc ht
  have hm : (measure a b c).real Set.univ = 1 := by
    have h₀ := h.2 0
    simpa only [response,if_true,pow_zero,integral_const,smul_eq_mul,mul_one] using h₀.symm
  letI : IsFiniteMeasure (measure a b c) := by
    have h₀ := h.1 0
    simp only [pow_zero,integrable_const_iff,one_ne_zero,false_or] at h₀
    exact h₀
  have hz (A : Set ℝ) (e : MeasurableSet A) (g : ∀ i, ξ b i ∉ A) :
      countableWeightedDirac (w a) (ξ b) A = 0 := by
    rw [countableWeightedDirac_apply _ _ e]
    have hzero (i : ℕ) : A.indicator (1 : ℝ → ℝ≥0∞) (ξ b i) = 0 :=
      Set.indicator_of_notMem (g i) _
    simp only [hzero,mul_zero,tsum_zero]
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [← ENNReal.ofReal_toReal (measure_ne_top (measure a b c) Set.univ),
      ← measureReal_def,hm,ENNReal.ofReal_one]
  · have hc' (i : ℕ) : ξ b i ∈ Set.Icc 0 1 := ⟨pow_nonneg hb.le _,pow_le_one₀ hb.le hv.le⟩
    rw [measure,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      hz _ measurableSet_Icc.compl (fun i u => u (hc' i)),smul_zero,add_zero,
      Measure.dirac_apply' _ measurableSet_Icc.compl,Set.indicator_of_notMem (by simp),smul_zero]
  have h₀ (i : ℕ) : ξ b i ∉ ({0} : Set ℝ) := (pow_pos hb i).ne'
  rw [measure,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    hz _ (measurableSet_singleton _) h₀,smul_zero,add_zero,
    Measure.dirac_apply_of_mem (Set.mem_singleton _),smul_eq_mul,mul_one]

theorem hamburger (hc : 0 ≤ c) :
    (∃ μ, GaloisForLFunctions.HTGeometry.HasHamburgerMoments (response a b c) μ) ↔ c ≤ 1 := by
  constructor
  · rintro ⟨μ,h⟩
    exact (representable ha hu hb hv hc).mp ⟨μ,fun j => (h j).1,fun j => (h j).2.symm⟩
  intro ht
  have h := represents ha hu hb hv hc ht
  exact ⟨_,fun j => ⟨h.1 j,(h.2 j).symm⟩⟩

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
