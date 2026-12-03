import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.Geometric
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Temperature laws with a prescribed power near full transmission -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries

open MeasureTheory Set

abbrev Shape := Set.Ioi (0:ℝ)

/-- The fractional distance below full transmission is a power of a uniform draw. -/
def draw (a : Shape) (t : Level) : Level :=
  ⟨1-t.val^a.val,sub_nonneg.mpr (Real.rpow_le_one t.property.1 t.property.2 a.property.le),
    sub_le_self _ (Real.rpow_nonneg t.property.1 _)⟩

theorem draw_continuous (a : Shape) : Continuous (draw a) :=
  (continuous_const.sub (continuous_power a.property.le)).subtype_mk _

def family (a : Shape) : Law :=
  ProbabilityMeasure.map (⟨volume,inferInstance⟩ : Law) (draw_continuous a).aemeasurable

private theorem reversed_order (a : Shape) (t u : Level) : draw a t ≤ draw a u ↔ u ≤ t := by
  change 1-t.val^a.val ≤ 1-u.val^a.val ↔ u.val ≤ t.val
  rw [sub_le_sub_iff_left]
  exact Real.rpow_le_rpow_iff u.property.1 t.property.1 a.property

private theorem draw_injective (a : Shape) : Function.Injective (draw a) := by
  intro t u h
  exact le_antisymm ((reversed_order a u t).mp h.ge) ((reversed_order a t u).mp h.le)

/-- The probability of an attenuation at least as large as the draw at t is exactly t. -/
theorem tail_probability (a : Shape) (t : Level) :
    (family a : Measure Level) {r | (draw a t).val ≤ r.val} = ENNReal.ofReal t.val := by
  change (volume.map (draw a)) _ = _
  rw [Measure.map_apply (draw_continuous a).measurable
    (measurableSet_le measurable_const measurable_subtype_coe)]
  have pre : (draw a) ⁻¹' {r | (draw a t).val ≤ r.val} = Iic t :=
    Set.ext fun u => reversed_order a t u
  rw [pre]
  exact unitInterval.volume_Iic t

theorem no_atoms (a : Shape) (r : Level) : (family a : Measure Level) {r} = 0 := by
  change (volume.map (draw a)) {r} = _
  rw [Measure.map_apply (draw_continuous a).measurable (measurableSet_singleton _)]
  rcases Set.eq_empty_or_nonempty ((draw a) ⁻¹' {r}) with empty | ⟨u,hu⟩
  · rw [empty,measure_empty]
  · apply measure_mono_null _ (measure_singleton u)
    intro t ht
    exact (draw_injective a) ((show draw a t=r from ht).trans (show draw a u=r from hu).symm)

theorem family_edge (a : Shape) : edge (family a)=1 := by
  apply le_antisymm (edge_mem _).2
  by_contra! less
  let g := (1-edge (family a))/2
  have hg : 0 < g := half_pos (sub_pos.mpr less)
  have cap : g ≤ 1 := by dsimp only [g]; linarith only [(edge_mem (family a)).1]
  let t : Level := ⟨g^a.val⁻¹,(Real.rpow_pos_of_pos hg _).le,
    Real.rpow_le_one hg.le cap (inv_pos.mpr a.property).le⟩
  have ht : 0 < t.val := Real.rpow_pos_of_pos hg _
  have power : t.val^a.val = g := by
    change (g^a.val⁻¹)^a.val=g
    rw [← Real.rpow_mul hg.le,inv_mul_cancel₀ a.property.ne',Real.rpow_one]
  have above : edge (family a) < (draw a t).val := by
    change _ < 1-t.val^a.val
    rw [power]
    dsimp only [g]; linarith only [less]
  have null := ae_iff.mp (ae_le_edge (family a))
  have impossible := measure_mono_null (t := {r : Level | ¬r.val ≤ edge (family a)})
    (s := {r : Level | (draw a t).val ≤ r.val}) (fun r h => (above.trans_le h).not_ge) null
  rw [tail_probability] at impossible
  exact (ENNReal.ofReal_pos.mpr ht).ne' impossible

theorem family_atom (a : Shape) : atom (family a)=0 := by
  rw [atom,measureReal_eq_zero_iff (measure_ne_top _ _)]
  apply measure_mono_null _ (no_atoms a (⟨1,zero_le_one,le_rfl⟩ : Level))
  intro r h
  apply Subtype.ext
  exact (show r.val=edge (family a) from h).trans (family_edge a)

private theorem power_integrable (a : Shape) :
    Integrable (fun t : Level => t.val^(-a.val)) (volume : Measure Level) ↔ a.val < 1 := by
  have eqv := integrableOn_iff_comap_subtypeVal
    (f := fun t : ℝ => t^(-a.val)) (μ := (volume : Measure ℝ))
    (s := Set.Icc (0:ℝ) 1) measurableSet_Icc
  change Integrable ((fun t : ℝ => t^(-a.val)) ∘ (Subtype.val : Level → ℝ))
    ((volume : Measure ℝ).comap Subtype.val) ↔ _
  rw [← eqv,integrableOn_Icc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith only [h]

/-- Continuous examples with identical upper attenuation and zero residue have a finite boundary
partition exactly for shape strictly less than one. -/
theorem family_domain (a : Shape) (s : ℂ) (hs : s.re=traceBoundary (family a)) :
    traceDomain (family a) s ↔ a.val < 1 := by
  have hr : 0 < edge (family a) := by rw [family_edge]; exact zero_lt_one
  rw [gap_criterion _ hr s hs,and_iff_right (family_atom a)]
  change Integrable (gapCost (family a)) (volume.map (draw a)) ↔ _
  rw [integrable_map_measure (measurable_gap _).aestronglyMeasurable (draw_continuous a).aemeasurable]
  have point (t : Level) : (gapCost (family a) ∘ draw a) t = t.val^(-a.val) := by
    change (1-(1-t.val^a.val)/edge (family a))⁻¹ = _
    rw [family_edge,div_one,sub_sub_cancel,Real.rpow_neg t.property.1]
  exact (integrable_congr (.of_forall point)).trans (power_integrable a)

#print axioms tail_probability
#print axioms no_atoms
#print axioms family_domain
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
