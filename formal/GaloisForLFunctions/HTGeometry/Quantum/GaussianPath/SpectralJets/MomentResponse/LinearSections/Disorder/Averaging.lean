import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Ball
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Grid

/-! # Averaging the extrapolated events

A pointwise cap on the number of successful mesh points away
from the large-energy tail bounds the probability at the origin. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open Growth

open scoped Classical in
theorem count_price {X J : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Finset J) (F : J → Set X) (hF : ∀ j, MeasurableSet (F j))
    {d : ℕ} (h : ∀ x, (s.filter fun j => x ∈ F j).card ≤ d) :
    ∑ j ∈ s, μ.real (F j) ≤ (d:ℝ) := by
  let f (j : J) := (F j).indicator (1 : X → ℝ)
  have hi (j) : Integrable (f j) μ := (integrable_const 1).indicator (hF j)
  have he (j) : μ.real (F j) = ∫ x, f j x ∂μ := (integral_indicator_one (hF j)).symm
  have hs (x : X) : ∑ j ∈ s, f j x ≤ (d:ℝ) := by
    simp only [f,Set.indicator_apply,Pi.one_apply,Finset.sum_boole]
    exact_mod_cast h x
  simp_rw [he]
  rw [←integral_finsetSum _ (fun j _ => hi j)]
  apply (integral_mono (integrable_finsetSum _ (fun j _ => hi j))
    (integrable_const (d:ℝ)) hs).trans_eq
  rw [integral_const,probReal_univ,one_smul]

variable {I : Type} [Fintype I] {K : ℕ}

private theorem step_price (hK : 2 ≤ K) (hn : Fintype.card I ≤ 12*K)
    (w : I → ℝ) (hw : energy w ≤ (K:ℝ)^21) (E : Set (I → ℝ)) (hE : MeasurableSet E)
    (j : ℕ) (hj : j < K^5) :
    (law I).real E ≤ Real.exp 2 * (law I).real (step (mesh K j) w ⁻¹' E) := by
  have hp : 0 < (K:ℝ) := by positivity
  have hu := mesh_bounds (by omega) hj
  have h₁ : (Fintype.card I:ℝ) ≤ (K:ℝ)^21 := by
    have h₂ : (12:ℝ) ≤ (K:ℝ)^20 :=
      (by norm_num : (12:ℝ) ≤ 2^20).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hK) _)
    rw [show 21=20+1 by norm_num,pow_succ]
    exact (by exact_mod_cast hn : (Fintype.card I:ℝ) ≤ 12*(K:ℝ)).trans
      (mul_le_mul_of_nonneg_right h₂ hp.le)
  apply step_domination hu.1 w _ _ E hE
  · rw [mul_comm]
    exact (mul_le_mul hu.2 h₁ (by positivity) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  · exact (mul_le_mul hu.2 hw (energy_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))

open scoped Classical in
theorem average (hK : 2 ≤ K) (hn : Fintype.card I ≤ 12*K)
    (w : I → ℝ) (hw : energy w ≤ (K:ℝ)^21) (E : Set (I → ℝ)) (hE : MeasurableSet E)
    (h : ∀ g, energy g ≤ 64*(K:ℝ) →
      ((Finset.range (K^5)).filter fun j => step (mesh K j) w g ∈ E).card ≤ K^2) :
    (law I).real E ≤ Real.exp 2 * (2/(K:ℝ)^2) := by
  let μ := law I
  let s := Finset.range (K^5)
  let B := {x : I → ℝ | 64*(K:ℝ) ≤ energy x}
  have hm : MeasurableSet B := measurableSet_le measurable_const energy_continuous.measurable
  let F (j) := step (mesh K j) w ⁻¹' E \ B
  have hF (j) : MeasurableSet (F j) := (hE.preimage (step_measurable ..)).diff hm
  have hp : 0 < (K:ℝ) := by positivity
  have hc (x) : (s.filter fun j => x ∈ F j).card ≤ K^2 := by
    by_cases hx : x ∈ B
    · have he : (s.filter fun j => x ∈ F j) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun _ hj => (Finset.mem_filter.mp hj).2.2 hx
      rw [he,Finset.card_empty]
      exact Nat.zero_le _
    apply le_trans _ (h x (le_of_not_ge hx))
    exact Finset.card_le_card fun _ hj => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2.1⟩
  have hj (j) (hj : j ∈ s) :
      μ.real E ≤ Real.exp 2 * (μ.real (F j) + 1/(K:ℝ)^2) := by
    apply (step_price hK hn w hw E hE j (Finset.mem_range.mp hj)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hsub : step (mesh K j) w ⁻¹' E ⊆ F j ∪ B := by
      intro g hg
      by_cases hb : g ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hg,hb⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
      (add_le_add le_rfl (outside (by omega) hn)))
  have hh := Finset.sum_le_sum hj
  have hsum := count_price μ s F hF (d:=K^2) (fun x => by
    convert hc x using 3)
  rw [Nat.cast_pow] at hsum
  rw [Finset.sum_const,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    show s.card = K^5 from Finset.card_range _,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (K:ℝ)^5)).mp
  apply hh.trans
  rw [mul_left_comm ((K:ℝ)^5)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h₁ : (K:ℝ)^2 ≤ (K:ℝ)^3 :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) (by norm_num)
  have he (c : ℝ) : (K:ℝ)^5 * (c/(K:ℝ)^2) = c*(K:ℝ)^3 := by field_simp
  rw [he,he]
  linarith only [hsum,h₁]

#print axioms count_price
#print axioms average

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
