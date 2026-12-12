import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! # Averaging simultaneous translations with a retained observation -/

open MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section

variable {Ω Z G : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  {μ : Measure Ω} [IsFiniteMeasure μ] (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsAddLeftInvariant] {z : Ω → Z} {p : Ω → G}

private theorem test_average (hz : Measurable z) (hp : Measurable p)
    {S : Set (Z × G)} (hs : MeasurableSet S) :
    Integrable (fun a => μ.real {x | (z x,p x + a) ∈ S}) ν ∧
    (∫ a, μ.real {x | (z x,p x + a) ∈ S} ∂ν) = ((μ.map z).prod ν).real S := by
  let F (x : Ω) (a : G) := S.indicator (1 : Z × G → ℝ) (z x,p x + a)
  have hf : Integrable (Function.uncurry F) (μ.prod ν) := by
    have h : Measurable (fun q : Ω × G => (z q.1,p q.1 + q.2)) :=
      (hz.comp measurable_fst).prodMk ((hp.comp measurable_fst).add measurable_snd)
    exact (integrable_const (1:ℝ)).indicator (h hs)
  have he (a : G) : μ.real {x | (z x,p x + a) ∈ S} = ∫ x, F x a ∂μ :=
    (integral_indicator_one (μ := μ) ((hz.prodMk (hp.add measurable_const)) hs)).symm
  simp_rw [he]
  refine ⟨hf.integral_prod_right,?_⟩
  have hi : Integrable (S.indicator (1 : Z × G → ℝ)) ((μ.map z).prod ν) :=
    (integrable_const _).indicator hs
  rw [←integral_integral_swap (f := F) hf,←integral_indicator_one hs,integral_prod _ hi,
    integral_map hz.aemeasurable hi.integral_prod_left.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x =>
    integral_add_left_eq_self (μ := ν) (fun a => S.indicator 1 (z x,a)) (p x))

/-- Uniform approximate invariance controls every measurable test of
both the retained variable and the group-valued observation. -/
theorem test_of_shifts (hz : Measurable z) (hp : Measurable p)
    {S : Set (Z × G)} (hs : MeasurableSet S) {ε : ℝ}
    (h : ∀ a, |μ.real {x | (z x,p x + a) ∈ S} - μ.real {x | (z x,p x) ∈ S}| ≤ ε) :
    |μ.real {x | (z x,p x) ∈ S} - ((μ.map z).prod ν).real S| ≤ ε := by
  obtain ⟨hi,he⟩ := test_average (μ := μ) ν hz hp hs
  let c := μ.real {x | (z x,p x) ∈ S}
  have hb : ‖∫ a, μ.real {x | (z x,p x + a) ∈ S} - c ∂ν‖ ≤ ε * ν.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun a => by rw [Real.norm_eq_abs]; exact h a)
  rw [integral_sub hi (integrable_const _),he,integral_const,probReal_univ,one_smul,
    mul_one,Real.norm_eq_abs,abs_sub_comm] at hb
  exact hb

#print axioms test_of_shifts
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
