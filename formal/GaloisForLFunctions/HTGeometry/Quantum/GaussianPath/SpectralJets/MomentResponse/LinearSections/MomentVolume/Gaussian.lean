import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Lists
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Blind.Nulls
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates

/-! # Conditional predictions on one infinite Gaussian draw

For each prefix and each order choose any hidden subset in advance.
A measurable prediction can read all complementary fields, including
all the interaction strengths. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d n : ℕ}

abbrev Orders (n : ℕ) := Fin (n+3)
abbrev Mask (n : ℕ) := (d : Orders n) → (Fin d.val ↪ Fin (n+2))
abbrev Menu (n : ℕ) := (d : Orders n) → Plan (n+2) d.val

def numbered (n : ℕ) (ω : PathPauliDisorder) : Data (n+2) :=
  fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)

def loss (j : Mask n) (p : Menu n) :=
  ⋃ d : Orders n, if 16 ≤ d.val then rejected (j d) (p d) else ∅

private theorem loss_bound (j : Mask n) (p : Menu n) (hp : ∀ d, Admissible (j d) (p d))
    (hk : 64 ≤ n+2) :
    law (Coordinates (n+2)) (loss j p) ≤
      ENNReal.ofReal ((2+sumCost.toReal)*(1/((n+2:ℕ):ℝ)^2)) := by
  let K : ℝ := (n+2:ℕ)
  let c := 2+sumCost.toReal
  have hc : 0 ≤ c := by unfold c; positivity
  have he : ENNReal.ofReal c = 2+sumCost := by
    rw [show c=2+sumCost.toReal from rfl,ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal sumCost_finite]
    norm_num
  have h (d : Orders n) : law (Coordinates (n+2))
      (if 16 ≤ d.val then rejected (j d) (p d) else ∅) ≤ ENNReal.ofReal (c*(1/K^4)) := by
    split
    · rw [ENNReal.ofReal_mul hc,he]
      exact rejected_bound _ (hp d) hk (by assumption)
    rw [measure_empty]
    exact bot_le
  apply (measure_iUnion_fintype_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ((n+3:ℕ):ℝ)*(c*(1/K^4)) ≤ c*(1/K^2)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  have hK : 64 ≤ K := by unfold K; exact_mod_cast hk
  have hK' : 0 < K := by linarith only [hK]
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show ((n+3:ℕ):ℝ) = K+1 by unfold K; push_cast; ring,
    show K^4=K^2*K^2 by rw [←pow_add]]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [hK]

theorem gaussian_lists (j : ∀ k, Mask (k+1)) (p : ∀ k, Menu (k+1))
    (hp : ∀ k d, Admissible (j k d) (p k d)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∀ d : Orders (k+1),
      16 ≤ d.val → numbered (k+1) ω ∉ rejected (j k d) (p k d) := by
  let E (k : ℕ) := numbered (k+1) ⁻¹' loss (j k) (p k)
  have ha : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ω ∉ E k := by
    apply Winding.Blind.avoid _ (2+sumCost.toReal)
    filter_upwards [eventually_ge_atTop 64] with k hk
    have h : MeasurePreserving (numbered (k+1)) pathPauliDisorderLaw
        (law (Coordinates (k+3))) := gaussian_pauli_prefix_coordinates_law _
    apply (Measure.le_map_apply h.measurable.aemeasurable (loss (j k) (p k))).trans
    rw [h.map_eq]
    exact loss_bound _ _ (hp k) (by omega)
  filter_upwards [ha] with ω hω
  filter_upwards [hω] with k hk d hd h
  exact hk (mem_iUnion.mpr ⟨d,by rw [if_pos hd]; exact h⟩)

#print axioms gaussian_lists

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
