import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Average
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenChain

/-! # Simultaneous bounds on one infinite chain

The transition weights of all physical coefficients are added
before applying the probability estimate. This leaves one exceptional
event per prefix, independent of any choice of levels or fields. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}

def size (n : ℕ) : ℝ :=
  ((2:ℝ)^(n+2))^2*Real.sqrt (Fintype.card (PathLabel n))

def cap (n : ℕ) : ℝ := size n*((n+2:ℕ):ℝ)^2

theorem size_pos (n : ℕ) : 0 < size n := by
  have hp : 0 < Fintype.card (PathLabel n) := Fintype.card_pos
  unfold size
  positivity

theorem cap_pos (n : ℕ) : 0 < cap n := by
  have hp := size_pos n
  unfold cap
  positivity

theorem tail (n : ℕ) {r : ℝ} (hr : 0 < r) :
    fieldLaw n {x | size n*r ≤ weighted x} ≤ ENNReal.ofReal (1/r) := by
  have hs := size_pos n
  have ht : 0 < size n*r := mul_pos hs hr
  have he : 1/r = size n / (size n*r) := by field_simp
  rw [he,ENNReal.ofReal_div_of_pos ht]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  have hm := mul_meas_ge_le_lintegral (μ:=fieldLaw n) measurable_allowance
    (ENNReal.ofReal (size n*r))
  apply le_trans _ (hm.trans (mean_allowance n))
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply measure_mono
  intro x hx
  exact (ENNReal.ofReal_le_ofReal hx).trans (weighted_le x)

def draw (n : ℕ) (ω : PathPauliDisorder) : Coeff n := fun i => pathPauliDisorderShell ω n i

/-- The penalty is twice the absolute rank difference divided by
the absolute gap for a simple spectrum. -/
theorem gaussian_weighted :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, weighted (draw n ω) < cap n := by
  let S n := {x : Coeff n | cap n ≤ weighted x}
  let A n := draw n ⁻¹' S n
  have hb (n : ℕ) : pathPauliDisorderLaw (A n) ≤ ENNReal.ofReal (1/((n+2:ℕ):ℝ)^2) := by
    apply (Measure.le_map_apply (μ:=pathPauliDisorderLaw)
      (BlockDilations.prefix_measure n).measurable.aemeasurable (S n)).trans
    rw [(BlockDilations.prefix_measure n).map_eq]
    exact tail n (by positivity)
  have hs := (summable_nat_add_iff 2).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have hav : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n in atTop, ω ∉ A n := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hb)
  filter_upwards [hav] with ω hw
  filter_upwards [hw] with n hn
  exact lt_of_not_ge hn

#print axioms tail
#print axioms gaussian_weighted

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
