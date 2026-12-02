import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes.Cover
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Countably many smooth observations on the same perfect set have a null rational span -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes

open Set MeasureTheory

/-- Rational combinations permit different readings and different times in every summand. -/
def observedSpan {ι : Type*} (f : ι → ℝ → ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (⋃ i, f i '' times)

theorem mem_observedSpan {ι : Type*} (f : ι → ℝ → ℝ) (i : ι) {t : ℝ} (ht : t ∈ times) :
    f i t ∈ observedSpan f := Submodule.subset_span (mem_iUnion.mpr ⟨i, mem_image_of_mem _ ht⟩)

/-- The freedom to select continuum many times does not produce a single interval
of energies, even after arbitrarily many rational linear combinations. -/
theorem observedSpan_null {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ)
    (smooth : ∀ i, ContDiffOn ℝ 1 (f i) (Icc 3 4)) : volume (observedSpan f : Set ℝ) = 0 := by
  classical
  let E (k : ℕ) (j : Fin k → ι) (q : Fin k → ℚ) :=
    range (fun x : Fin k → Bits => ∑ i, (q i : ℝ) * f (j i) (sample (x i)))
  have null (k : ℕ) (j : Fin k → ι) (q : Fin k → ℚ) : volume (E k j q) = 0 :=
    sum_image_null (fun i t => (q i : ℝ) * f (j i) t) (fun i => contDiffOn_const.mul (smooth _))
  apply measure_mono_null (t := ⋃ k, ⋃ j, ⋃ q, E k j q) _ (measure_iUnion_null fun k =>
    measure_iUnion_null fun j => measure_iUnion_null (null k j))
  intro v hv
  obtain ⟨k, q, a, sum⟩ := Submodule.mem_span_set'.mp hv
  have realise (i : Fin k) : ∃ (j : ι) (b : Bits), f j (sample b) = (a i).val := by
    obtain ⟨j, t, ⟨b, rfl⟩, eqn⟩ := mem_iUnion.mp (a i).property
    exact ⟨j,b,eqn⟩
  choose j b eqn using realise
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨q, ⟨b, ?_⟩⟩⟩⟩
  simpa only [Rat.smul_def, eqn] using sum

theorem observedSpan_proper {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ)
    (smooth : ∀ i, ContDiffOn ℝ 1 (f i) (Icc 3 4)) : observedSpan f ≠ ⊤ := by
  intro full
  have null := observedSpan_null f smooth
  rw [full, Submodule.top_coe, Real.volume_univ] at null
  exact ENNReal.top_ne_zero null

/-- The physical time set itself has zero Lebesgue measure. -/
theorem times_null : volume times = 0 := by
  let f (_ : Unit) := (id : ℝ → ℝ)
  apply measure_mono_null (t := (observedSpan f : Set ℝ)) _ (observedSpan_null f (fun _ => contDiffOn_id))
  exact fun x hx => mem_observedSpan f () hx

#print axioms observedSpan_null
#print axioms times_null

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes
