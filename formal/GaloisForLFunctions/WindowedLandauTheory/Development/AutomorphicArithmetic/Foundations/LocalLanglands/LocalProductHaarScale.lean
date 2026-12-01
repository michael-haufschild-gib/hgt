import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalValuativeSecondCountable
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! Coordinatewise multiplication by field units multiplies Haar
measure by the product of the one-dimensional Haar scales. -/

noncomputable section

open MeasureTheory Measure Set ValuativeRel
open scoped ValuativeRel Pointwise ENNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι]

local instance : ContinuousConstSMul (ι → Kˣ) (ι → K) :=
  ⟨fun u => continuous_pi fun i => continuous_const.smul (continuous_apply i)⟩

theorem distribHaarChar_pi_units (u : ι → Kˣ) :
    distribHaarChar (ι → K) u = ∏ i, distribHaarChar K (u i) := by
  classical
  borelize K
  letI := localField_sigmaCompactSpace K
  letI := localField_metrizableSpace K
  let ν : Measure K := Measure.addHaar
  let μ : Measure (ι → K) := Measure.pi (fun _ => ν)
  let D : Set (ι → K) := Set.univ.pi fun _ => (𝒪[K] : Set K)
  have hDo : IsOpen D :=
    isOpen_set_pi Set.finite_univ fun _ _ => (valuation K).isOpen_valuationSubring
  have hDc : IsCompact D :=
    isCompact_univ_pi fun _ => isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace 𝒪[K]))
  have hD0 : (0 : ι → K) ∈ D := fun _ _ => zero_mem _
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := D)
    (hDo.measure_ne_zero μ ⟨0, hD0⟩) hDc.measure_lt_top.ne
  have h : u • D = Set.univ.pi fun i => u i • (𝒪[K] : Set K) :=
    Set.piMap_image_univ_pi (fun i (x : K) => u i • x) (fun _ => (𝒪[K] : Set K))
  rw [h]
  change Measure.pi (fun _ => ν) (Set.univ.pi fun i => u i • (𝒪[K] : Set K)) =
    _ * Measure.pi (fun _ => ν) (Set.univ.pi fun _ => (𝒪[K] : Set K))
  rw [Measure.pi_pi, Measure.pi_pi, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (distribHaarChar_mul ν (u i) (𝒪[K] : Set K)).symm

theorem measure_pi_units_smul [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]
    (μ : Measure (ι → K)) [μ.IsAddHaarMeasure] [μ.Regular] (u : ι → Kˣ) (D : Set (ι → K)) :
    μ (u • D) = (↑(∏ i, distribHaarChar K (u i)) : ℝ≥0∞) * μ D := by
  rw [← distribHaarChar_mul μ u, distribHaarChar_pi_units]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.distribHaarChar_pi_units
