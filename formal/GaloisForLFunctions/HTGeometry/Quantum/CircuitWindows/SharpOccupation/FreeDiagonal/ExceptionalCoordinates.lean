import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Independent arc tests with exceptional coordinates -/

open MeasureTheory Finset Set
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- The coordinates outside one set of at most h exceptions pass their tests. -/
def fewMisses (A : I → Set X) (h : ℕ) : Set (I → X) :=
  {z | ∃ s : Finset I, s.card≤h ∧ ∀ i∉s, z i∈A i}

/-- A soft penalty τ per failure bounds the product probability by
τ^(-h)(x+τ)^D when each test has probability at most x. -/
theorem few_misses_mass (μ : Measure X) [IsProbabilityMeasure μ] (A : I → Set X)
    (hA : ∀ i, MeasurableSet (A i)) {x τ : ℝ} (hx : ∀ i, μ.real (A i)≤x)
    (hτ : 0<τ) (hτ₁ : τ≤1) (h : ℕ) :
    τ^h*(Measure.pi (fun _ : I => μ)).real (fewMisses A h) ≤ (x+τ)^Fintype.card I := by
  classical
  let f (i : I) (y : X) := (A i).indicator (fun _ => (1:ℝ)) y+τ
  have hpos (i : I) (y : X) : 0≤f i y := by
    by_cases hy : y∈A i <;> simp only [f,Set.indicator_of_mem,Set.indicator_of_notMem,hy,not_false_eq_true,zero_add]
    all_goals linarith only [hτ]
  have hfi (i : I) : Integrable (f i) μ :=
    ((integrable_const (1:ℝ)).indicator (hA i)).add (integrable_const τ)
  have hl (i : I) : (∫ y, f i y ∂μ)=μ.real (A i)+τ := by
    change (∫ y, (A i).indicator (fun _ => (1:ℝ)) y + τ ∂μ)=_
    rw [integral_add ((integrable_const (μ:=μ) (1:ℝ)).indicator (hA i)) (integrable_const τ),integral_indicator (hA i)]
    simp
  have hsub : fewMisses A h ⊆ {z | τ^h ≤ ∏ i, f i (z i)} := by
    rintro z ⟨s,hs,hh⟩
    apply (pow_le_pow_of_le_one hτ.le hτ₁ hs).trans
    calc
      τ^s.card = ∏ i : I, (if i∈s then τ else 1) := by simp [prod_ite]
      _ ≤ _ := prod_le_prod (fun _ _ => by split <;> positivity) (fun i _ => by
        by_cases hi : i∈s
        · rw [if_pos hi]
          dsimp only [f]
          apply le_add_of_nonneg_left
          by_cases hy : z i∈A i <;> simp [hy]
        · simp only [if_neg hi,f,Set.indicator_of_mem (hh i hi)]
          linarith only [hτ])
  have hprob := measureReal_mono (μ:=Measure.pi (fun _ : I => μ)) hsub (measure_ne_top _ _)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun z => prod_nonneg (fun i _ => hpos i (z i))))
    (Integrable.fintype_prod hfi) (τ^h)
  apply (mul_le_mul_of_nonneg_left hprob (pow_nonneg hτ.le h)).trans
  apply hmark.trans
  rw [integral_fintype_prod_eq_prod]
  calc
    _ = ∏ i, (μ.real (A i)+τ) := prod_congr rfl (fun i _ => hl i)
    _ ≤ ∏ _i : I, (x+τ) := prod_le_prod (fun _ _ => add_nonneg measureReal_nonneg hτ.le)
      (fun i _ => add_le_add (hx i) le_rfl)
    _ = _ := by simp

#print axioms few_misses_mass
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
