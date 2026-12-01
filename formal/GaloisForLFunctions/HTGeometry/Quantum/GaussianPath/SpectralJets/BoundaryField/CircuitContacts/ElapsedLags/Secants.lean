import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Candidate elapsed lags determined by two rational field settings -/

open Set Filter MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
noncomputable section

/-- A constant action at a lag from a scalar closing date determines the lag
from two values of the field. Rational settings give a countable set. -/
def fieldSecants (κ : ℝ) (a u : ℝ→ℝ) : Set ℝ :=
  range (fun p : ℚ×ℚ => κ*(u p.1/a p.1-u p.2/a p.2)/(u p.1-u p.2))

theorem countable_fieldSecants (κ : ℝ) (a u : ℝ→ℝ) : (fieldSecants κ a u).Countable :=
  countable_range _

/-- Every open field interval contains two rational readings with different
action values. Subtracting the constant-action equations eliminates their
common value, including at multiple-order contacts. -/
theorem lag_mem_fieldSecants (κ d b y : ℝ) (a u : ℝ→ℝ)
    (hf : ∀ c : ℝ, {z | u z=c}.Finite)
    (hc : ∀ᶠ z in 𝓝 y, (κ/a z-d)*u z=b) : d∈fieldSecants κ a u := by
  obtain ⟨O,hO,ho,hy⟩ := mem_nhds_iff.mp hc
  have hQ : Dense (range ((↑) : ℚ→ℝ)) := Rat.denseRange_cast
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := hQ.exists_mem_open ho ⟨y,hy⟩
  let L := {z : ℝ | u z=u q}
  have hL : L.Finite := hf (u q)
  have hsub : ¬O⊆L := fun h =>
    (ho.measure_pos volume ⟨y,hy⟩).ne' (measure_mono_null h (hL.measure_zero volume))
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hsub
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := hQ.exists_mem_open (ho.sdiff hL.isClosed) ⟨z,hz,hz'⟩
  have hne : u (r:ℝ)≠u (q:ℝ) := hr.2
  refine ⟨(q,r),?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr hne.symm)).mpr
  have h₁ : (κ/a q-d)*u q=b := hO hq
  have h₂ : (κ/a r-d)*u r=b := hO hr.1
  linear_combination (norm := ring) h₁-h₂

/-- Algebraic values of the gap and the action at rational fields put each
exceptional lag in a scalar multiple of the algebraic closure of the
revealed coefficient field. -/
theorem fieldSecants_algebraic (F : Subfield ℝ) (κ : ℝ) (a u : ℝ→ℝ)
    (ha : ∀ r : ℚ, IsAlgebraic F (a r)) (hu : ∀ r : ℚ, IsAlgebraic F (u r)) :
    ∀ d∈fieldSecants κ a u, ∃ c : ℝ, IsAlgebraic F c ∧ d=κ*c := by
  rintro _ ⟨⟨p,q⟩,rfl⟩
  let K := algebraicClosure F ℝ
  have A (r : ℚ) : a r∈K := mem_algebraicClosure_iff.mpr (ha r)
  have U (r : ℚ) : u r∈K := mem_algebraicClosure_iff.mpr (hu r)
  refine ⟨_,mem_algebraicClosure_iff.mp (K.div_mem
    (K.sub_mem (K.div_mem (U p) (A p)) (K.div_mem (U q) (A q))) (K.sub_mem (U p) (U q))),?_⟩
  exact mul_div_assoc ..

#print axioms lag_mem_fieldSecants
#print axioms fieldSecants_algebraic
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
