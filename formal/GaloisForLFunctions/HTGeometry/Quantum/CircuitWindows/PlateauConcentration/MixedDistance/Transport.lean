import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FiniteRecords.Transfer
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.FiniteWindows

/-! # Two-sided occupation of a gate band in every interval

An approximate period pushes a visit forward. Its negative pushes
a missed visit forward with the opposite precision shift. Both tails
therefore have the same relative period correction, even when rare. -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
open SharpOccupation
open private measurable_visits translate_visits from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FiniteRecords.Transfer
noncomputable section
variable {K : ℕ} (H : selfAdjoint (Register K))

private theorem missed {j : ℕ} {δ G e f : ℝ} (hfit : e+δ ≤ f)
    (hc : ∀ u : ℝ, ∃ τ ∈ Icc u (u+G), τ ∈ visitSet H 0 δ) :
    ∀ u : ℝ, ∃ τ ∈ Icc u (u+G), ∀ t ∈ (visitSet H j f)ᶜ, t+τ ∈ (visitSet H j e)ᶜ := by
  intro u
  obtain ⟨τ,hτ,hh⟩ := translate_visits H j hfit hc (-(u+G))
  refine ⟨-τ,⟨by linarith only [hτ.2],by linarith only [hτ.1]⟩,?_⟩
  intro t ht he
  apply ht
  simpa only [show t+ -τ+τ=t by ring] using hh _ he

private theorem lower_visits (j : ℕ) {e p m : ℝ}
    (hlim : Tendsto (visitFraction H j e 0) atTop (𝓝 m)) (h : m < p) :
    ∀ᶠ R : ℝ in atTop, volume.real (visitSet H j e ∩ Icc 0 R) ≤ p*R := by
  filter_upwards [hlim.eventually_lt_const h,eventually_gt_atTop (0:ℝ)] with R hl hr
  rw [visitFraction,sub_zero] at hl
  exact ((div_lt_iff₀ hr).mp hl).le

private theorem upper_misses (j : ℕ) {e p m : ℝ}
    (hlim : Tendsto (visitFraction H j e 0) atTop (𝓝 m)) (h : 1-m < p) :
    ∀ᶠ R : ℝ in atTop, volume.real ((visitSet H j e)ᶜ ∩ Icc 0 R) ≤ p*R := by
  filter_upwards [hlim.eventually_const_lt (show 1-p < m by linarith only [h]),
    eventually_gt_atTop (0:ℝ)] with R hl hr
  rw [visitFraction,sub_zero] at hl
  have hlow := (lt_div_iff₀ hr).mp hl
  let A := visitSet H j e
  have hm := measurable_visits H j e
  have he : Aᶜ ∩ Icc 0 R = Icc 0 R \ (A ∩ Icc 0 R) := by
    ext v
    simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
    tauto
  change volume.real (Aᶜ ∩ Icc 0 R) ≤ _
  rw [he,measureReal_sdiff inter_subset_right (hm.inter measurableSet_Icc)
    measure_Icc_lt_top.ne,Real.volume_real_Icc_of_le hr.le,sub_zero]
  linarith only [hlow]

def radius (H : selfAdjoint (Register K)) (b : ℝ) := b/(1+‖H.val‖)

private theorem shift (j : ℕ) (t : ℝ) {h b : ℝ} (hh : |h| ≤ radius H b) :
    |orbitCircuitDistance H j (t+h)-orbitCircuitDistance H j t| ≤ b := by
  have h₁ := (orbitCircuitDistance_lipschitz H j).dist_le_mul (t+h) t
  simp only [Real.dist_eq,add_sub_cancel_left] at h₁
  apply h₁.trans
  apply le_trans (mul_le_mul_of_nonneg_right
    (show ‖H.val‖ ≤ 1+‖H.val‖ from le_add_of_nonneg_left zero_le_one) (abs_nonneg h))
  exact (le_div_iff₀' (by positivity : 0 < 1+‖H.val‖)).mp hh

/-- On each good window the whole record stays between the same
two gate budgets. A larger window trades linearly against failure. -/
theorem windows (s j r n : ℕ) (hn : 1 ≤ n) {δ G ε b x y : ℝ}
    (hG : 0 < G) (hb : δ ≤ b)
    (hc : ∀ u : ℝ, ∃ τ ∈ Icc u (u+G), τ ∈ visitSet H 0 δ)
    (hx : Tendsto (visitFraction H s (ε+2*b) 0) atTop (𝓝 x))
    (hy : Tendsto (visitFraction H j (ε-2*b) 0) atTop (𝓝 y))
    (hl : (2:ℝ)^r*x ≤ 2) (hu : (2:ℝ)^r*(1-y) ≤ 2) :
    ∃ F : Set ℝ, MeasurableSet F ∧
      (∀ a T : ℝ, 0 ≤ T →
        volume.real (Icc a (a+T) \ F) ≤ (n:ℝ)*(8/2^r)*(T+G)) ∧
      ∀ z ∈ F, ∀ h : ℝ, |h| ≤ (n:ℝ)*radius H b →
        z+h ∉ visitSet H s ε ∧ z+h ∈ visitSet H j ε := by
  let A := visitSet H s (ε+b)
  let B := visitSet H j (ε-b)
  have hm := measurable_visits H s (ε+b)
  have hm' := measurable_visits H j (ε-b)
  refine FixedError.finite_window_pasting
    (fun t => t ∉ visitSet H s ε ∧ t ∈ visitSet H j ε)
    (Aᶜ ∩ B) (hm.compl.inter hm') (radius H b) (8/2^r) G ?_ ?_ n hn
  · intro a T hT
    let I := Icc a (a+T)
    have he : I \ (Aᶜ ∩ B) = A ∩ I ∪ Bᶜ ∩ I := by
      ext t
      simp only [Set.mem_sdiff,mem_compl_iff,mem_union,mem_inter_iff]
      tauto
    have hs : x < 4/(2:ℝ)^r :=
      (lt_div_iff₀ (by positivity)).mpr ((mul_comm ..).trans_lt (hl.trans_lt (by norm_num)))
    have ht : 1-y < 4/(2:ℝ)^r :=
      (lt_div_iff₀ (by positivity)).mpr ((mul_comm ..).trans_lt (hu.trans_lt (by norm_num)))
    have h1 := occupation_from_periods A _ hm hG
      (translate_visits H s (show ε+b+δ ≤ ε+2*b by linarith only [hb]) hc)
      (lower_visits H s hx hs) a T hT
    have h2 := occupation_from_periods Bᶜ _ hm'.compl hG
      (missed H (j:=j) (show ε-2*b+δ ≤ ε-b by linarith only [hb]) hc)
      (upper_misses H j hy ht) a T hT
    change volume.real (I \ (Aᶜ ∩ B)) ≤ _
    rw [he]
    exact (measureReal_union_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))
  · intro z hz h hh
    constructor
    · intro ha
      have hd := (abs_le.mp (shift H s z hh)).1
      have hv : orbitCircuitDistance H s (z+h) ≤ ε :=
        (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mp ha
      apply hz.1
      apply (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mpr
      change orbitCircuitDistance H s z ≤ ε+b
      linarith only [hd,hv]
    · have hd := (abs_le.mp (shift H j z hh)).2
      have hv : orbitCircuitDistance H j z ≤ ε-b :=
        (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mp hz.2
      apply (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mpr
      change orbitCircuitDistance H j (z+h) ≤ ε
      linarith only [hd,hv]

#print axioms windows

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
