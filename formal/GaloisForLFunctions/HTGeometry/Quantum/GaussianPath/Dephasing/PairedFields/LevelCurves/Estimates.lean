import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Fields
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw

/-! # Averaging over all physical fields

At each height the intersection count pays once for all pairs,
or once for every eigenline together for a fixed signed probe. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}

def difference (p : Rank n × Rank n) (x : Coeff n) := level x p.2 - level x p.1

def gaps (b : ℝ) (j : PathLabel n) (x : Coeff n) :=
  ∑ p, expense (vary j) (regular n) b (difference p) x

def rays (Z : Finset ℕ) (j : PathLabel n) (x : Coeff n) :=
  ∑ i, expense (vary j) (regular n) 4 (read Z i) x

theorem expense_axis (j : PathLabel n) (x : Coeff n) (t b : ℝ) (f : Coeff n → ℝ) :
    expense (vary j) (regular n) b f (axisAt j x t) =
      expense (· + ·) (axisAt j x ⁻¹' regular n) b (f ∘ axisAt j x) t := by
  classical
  simp only [expense,Set.indicator_apply,active,Set.mem_inter_iff,Set.mem_preimage,
    Set.mem_setOf_eq,sampleSlope,Function.comp_apply,vary_eq]

theorem level_measurable (n : ℕ) (i : Rank n) : Measurable fun x => level x i :=
  ((continuous_apply i).comp (level_continuous n)).measurable

theorem gaps_measurable (b : ℝ) (j : PathLabel n) : Measurable (gaps b j) := by
  apply Finset.measurable_fun_sum
  intro p _
  exact measurable_expense (vary_measurable j) (regular_set n) b
    ((level_measurable n p.2).sub (level_measurable n p.1))

theorem rays_measurable (Z : Finset ℕ) (j : PathLabel n) : Measurable (rays Z j) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_expense (vary_measurable j) (regular_set n) 4 (read_measurable Z i)

theorem gaps_nonneg (b : ℝ) (j : PathLabel n) (x : Coeff n) : 0 ≤ gaps b j x :=
  sum_nonneg fun _ _ => expense_nonneg ..

theorem rays_nonneg (Z : Finset ℕ) (j : PathLabel n) (x : Coeff n) : 0 ≤ rays Z j x :=
  sum_nonneg fun _ _ => expense_nonneg ..

theorem gaps_mean (b : ℝ) (j : PathLabel n) :
    (∫⁻ x, ENNReal.ofReal (gaps b j x) ∂fieldLaw n) ≤
      (limit (Index n):ℝ≥0∞) * ENNReal.ofReal (2*b) := by
  apply line_mean j (gaps_measurable b j)
  intro x
  simp_rw [gaps,expense_axis]
  have ha := (axis_continuous j x).measurable
  exact gap_integral (field_pencil j x) ((regular_set n).preimage ha)
    (branch_root j x) (branch_injective j x) (fun i => (level_measurable n i).comp ha) b

theorem rays_mean (Z : Finset ℕ) (j : PathLabel n) :
    (∫⁻ x, ENNReal.ofReal (rays Z j x) ∂fieldLaw n) ≤
      (limit (Index n):ℝ≥0∞) * ENNReal.ofReal (2*4) := by
  apply line_mean j (rays_measurable Z j)
  intro x
  simp_rw [rays,expense_axis]
  have ha := (axis_continuous j x).measurable
  exact probe_integral (field_pencil j x) ((regular_set n).preimage ha)
    (branch_root j x) (branch_injective j x) Z (fun i => (read_measurable Z i).comp ha) 4

def atlas (n : ℕ) := tests (Coordinate (Index n))
def count (n : ℕ) : ℝ := (atlas n).card
def allowance (n : ℕ) : ℝ :=
  (Fintype.card (PathLabel n):ℝ) * (limit (Index n):ℝ)
def flux (b : ℝ) (x : Coeff n) := ∑ j, gaps b j x
def lengthCost (x : Coeff n) := ∑ Z ∈ atlas n, ∑ j, rays Z j x

theorem count_pos (n : ℕ) : 0 < count n := by
  rw [count,atlas,tests_card]
  positivity

theorem allowance_pos (n : ℕ) : 0 < allowance n := by
  have h : 0 < Fintype.card (PathLabel n) := Fintype.card_pos
  unfold allowance limit
  positivity

theorem flux_measurable (b : ℝ) : Measurable (flux (n:=n) b) :=
  Finset.measurable_fun_sum _ fun j _ => gaps_measurable b j

theorem length_measurable : Measurable (lengthCost (n:=n)) :=
  Finset.measurable_fun_sum _ fun Z _ =>
    Finset.measurable_fun_sum _ fun j _ => rays_measurable Z j

theorem flux_mean (n : ℕ) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (flux b x) ∂fieldLaw n) ≤ ENNReal.ofReal (allowance n*(2*b)) := by
  apply (sum_mean univ (gaps_measurable b) (gaps_nonneg b) (gaps_mean b)).trans_eq
  rw [card_univ,ENNReal.ofReal_mul (allowance_pos n).le,allowance,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,mul_assoc]

theorem length_mean (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (lengthCost x) ∂fieldLaw n) ≤
      ENNReal.ofReal (count n*(allowance n*(2*4))) := by
  apply (sum_mean (atlas n) (fun Z => Finset.measurable_fun_sum univ fun j _ => rays_measurable Z j)
    (fun Z x => sum_nonneg fun j _ => rays_nonneg Z j x)
    (fun Z => sum_mean univ (rays_measurable Z) (rays_nonneg Z) (rays_mean Z))).trans_eq
  rw [card_univ,ENNReal.ofReal_mul (count_pos n).le,ENNReal.ofReal_mul (allowance_pos n).le,
    count,allowance,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast,mul_assoc]
end

/-! ## Uniform variation bounds on a frozen Gaussian chain

A countable table of bandwidths may be chosen before the draw.
All rank and field choices are simultaneous on the resulting event. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}
open SpectralJets.MomentResponse.LinearSections

def factor (n r : ℕ) := ((n+2:ℕ):ℝ)^2*((r+1:ℕ):ℝ)^2

theorem factor_pos (n r : ℕ) : 0 < factor n r := by
  unfold factor
  positivity

theorem base_le (n r : ℕ) : ((n+2:ℕ):ℝ)^2 ≤ factor n r := by
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_pow₀
  exact_mod_cast Nat.succ_pos r

def RegularAt (x : Coeff n) (b : ℕ → ℝ) : Prop :=
  x ∈ regular n ∧ lengthCost x ≤ count n*(allowance n*(2*4))*((n+2:ℕ):ℝ)^2 ∧
    ∀ r, 0 < b r → flux (b r) x ≤ allowance n*(2*b r)*factor n r

def excess (n : ℕ) (b : ℕ → ℝ) :=
  ⋃ r : ℕ, {x : Coeff n | 0 < b r ∧ allowance n*(2*b r)*factor n r ≤ flux (b r) x}

private def series := ∑' r : ℕ, ENNReal.ofReal (1/((r+1:ℕ):ℝ)^2)

private theorem series_finite : series ≠ ⊤ :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))).tsum_ofReal_ne_top

theorem excess_bound (n : ℕ) (b : ℕ → ℝ) :
    (fieldLaw n).real (excess n b) ≤ series.toReal*(1/((n+2:ℕ):ℝ)^2) := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal series_finite,
    series,←ENNReal.tsum_mul_right]
  apply (measure_iUnion_le ..).trans (ENNReal.tsum_le_tsum ?_)
  intro r
  by_cases hb : 0 < b r
  · have ha := allowance_pos n
    apply le_trans (measure_mono (fun x hx => hx.2))
      ((markov (flux_measurable (b r)) (by positivity) (factor_pos n r) (flux_mean n (b r))).trans_eq ?_)
    rw [←ENNReal.ofReal_mul (by positivity),factor,div_mul_div_comm,one_mul,mul_comm]
  simp only [hb,false_and,Set.setOf_false,measure_empty,zero_le]

theorem gaussian_costs (b : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, RegularAt (draw (k+1) ω) (b k) := by
  let F (k : ℕ) := {x : Coeff (k+1) |
    count (k+1)*(allowance (k+1)*(2*4))*((k+3:ℕ):ℝ)^2 ≤ lengthCost x}
  have hl : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, draw (k+1) ω ∉ F k := by
    apply Retimed.prefix_exclusion _ 1
    filter_upwards with k
    have ha := allowance_pos (k+1)
    have hc := count_pos (k+1)
    rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (markov length_measurable (by positivity) (by positivity) (length_mean (k+1)))
  have hg := Retimed.prefix_exclusion (fun k => excess (k+1) (b k)) series.toReal
    (Eventually.of_forall fun k => excess_bound _ _)
  filter_upwards [hl,hg,gaussian_path_all_prefixes_maximally_projective] with ω hL hG hs
  filter_upwards [hL,hG] with k h₁ h₂
  refine ⟨(hs k).injective,le_of_not_ge h₁,fun r hr => le_of_not_ge fun h => ?_⟩
  exact h₂ (Set.mem_iUnion.mpr ⟨r,hr,h⟩)
end

#print axioms flux_mean
#print axioms length_mean
#print axioms excess_bound
#print axioms gaussian_costs
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
