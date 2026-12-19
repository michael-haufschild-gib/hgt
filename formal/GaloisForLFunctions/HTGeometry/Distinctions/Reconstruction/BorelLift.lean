import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.MarkedMeasure
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Lifting common output mass to matched source pairs

Given two finite measures on a standard Borel space, sample a common
answer from the meet of the observed measures. Draw the two inputs
conditionally independently given that answer. This gives a subcoupling
concentrated on matching pairs and attains the exact common mass.
-/

open scoped Classical ENNReal ProbabilityTheory
open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {f : X → Y} {g : X → Z} {μ ν : Measure X} {γ : Measure (X × X)}

/-- A partial coupling, allowed to leave part of either input unmatched. -/
def Subplan (μ ν : Measure X) (γ : Measure (X × X)) : Prop := γ.fst ≤ μ ∧ γ.snd ≤ ν

def agreementSet (f : X → Y) : Set (X × X) := {p | f p.1 = f p.2}

def capacity (f : X → Y) (μ ν : Measure X) : ℝ≥0∞ := (μ.map f ⊓ ν.map f) univ

theorem measurable_agreementSet [MeasurableEq Y] (h : Measurable f) : MeasurableSet (agreementSet f) :=
  measurableSet_eq_fun (h.comp measurable_fst) (h.comp measurable_snd)

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] in
theorem agreementSet_mono (h : Refines f g) : agreementSet f ⊆ agreementSet g := fun _ e => h _ _ e

theorem Subplan.finite [IsFiniteMeasure μ] (p : Subplan μ ν γ) : IsFiniteMeasure γ := by
  constructor
  rw [← Measure.fst_univ]
  exact (Measure.le_iff'.mp p.1 univ).trans_lt (measure_lt_top μ univ)

theorem Subplan.of_le (p : Subplan μ ν γ) {δ : Measure (X × X)} (h : δ ≤ γ) :
    Subplan μ ν δ := ⟨(Measure.fst_mono h).trans p.1, (Measure.snd_mono h).trans p.2⟩

theorem projected_equal (h : Measurable f) (s : ∀ᵐ p ∂γ, p ∈ agreementSet f) :
    γ.fst.map f = γ.snd.map f := by
  change (γ.map Prod.fst).map f = (γ.map Prod.snd).map f
  rw [Measure.map_map h measurable_fst, Measure.map_map h measurable_snd]
  exact Measure.map_congr s

theorem Subplan.common (p : Subplan μ ν γ) (h : Measurable f)
    (s : ∀ᵐ z ∂γ, z ∈ agreementSet f) :
    γ.fst.map f ≤ μ.map f ⊓ ν.map f := by
  refine le_inf (Measure.map_mono p.1 h) ?_
  rw [projected_equal h s]
  exact Measure.map_mono p.2 h

theorem Subplan.bound (p : Subplan μ ν γ) (h : Measurable f)
    (s : ∀ᵐ z ∂γ, z ∈ agreementSet f) : γ univ ≤ capacity f μ ν := by
  have a := Measure.le_iff'.mp (p.common h s) univ
  rw [Measure.map_apply h MeasurableSet.univ, preimage_univ, Measure.fst_univ] at a
  exact a

/-- Even an unrestricted coupling can agree on no more than the meet mass. -/
theorem Subplan.agreement [MeasurableEq Y] (p : Subplan μ ν γ) (h : Measurable f) :
    γ (agreementSet f) ≤ capacity f μ ν := by
  rw [← Measure.restrict_apply_univ]
  exact (p.of_le Measure.restrict_le_self).bound h (ae_restrict_mem (measurable_agreementSet h))

theorem full_measure {A : Type*} [MeasurableSpace A] {ρ : Measure A} {s : Set A}
    (p : ∀ᵐ x ∂ρ, x ∈ s) : ρ s = ρ univ := by
  have e := Measure.restrict_eq_self_of_ae_mem (s := s) p
  rw [← Measure.restrict_apply_univ, e]

variable [MeasurableEq Y] [StandardBorelSpace X] [Nonempty X]

/-- Conditional sampling returns a point in the selected fibre almost surely. -/
private theorem fibre (h : Measurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ y ∂μ.map f, ∀ᵐ x ∂condDistrib id f μ y, f x = y := by
  have p : ∀ᵐ a ∂((μ.map f) ⊗ₘ condDistrib id f μ), f a.2 = a.1 := by
    rw [compProd_map_condDistrib measurable_id.aemeasurable]
    apply (ae_map_iff (h.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (h.comp measurable_snd) measurable_fst)).mpr
    exact Eventually.of_forall fun _ => rfl
  exact Measure.ae_ae_of_ae_compProd p

/-- Product of the two conditional laws, mixed over the common outputs. -/
def lift (f : X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measure (X × X) :=
  (condDistrib id f μ ×ₖ condDistrib id f ν) ∘ₘ (μ.map f ⊓ ν.map f)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableEq Y] in
theorem lift_mass (f : X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    lift f μ ν univ = capacity f μ ν := Measure.comp_apply_univ

omit [MeasurableEq Y] in
theorem lift_plan (h : Measurable f) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Subplan μ ν (lift f μ ν) := by
  have identity (ρ : Measure X) [IsFiniteMeasure ρ] :
      condDistrib id f ρ ∘ₘ ρ.map f = ρ :=
    (condDistrib_comp_map h.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  constructor
  · apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.fst_apply hs, lift, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
    calc
      _ ≤ (condDistrib id f μ ∘ₘ μ.map f) s := by
        rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
        refine lintegral_mono' inf_le_left fun y => ?_
        rw [← prod_univ, Kernel.prod_apply_prod, measure_univ, mul_one]
      _ = μ s := by rw [identity]
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.snd_apply hs, lift, Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _)]
  calc
    _ ≤ (condDistrib id f ν ∘ₘ ν.map f) s := by
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      refine lintegral_mono' inf_le_right fun y => ?_
      rw [← univ_prod, Kernel.prod_apply_prod, measure_univ, one_mul]
    _ = ν s := by rw [identity]

theorem lift_support (h : Measurable f) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ p ∂lift f μ ν, p ∈ agreementSet f := by
  unfold lift
  apply (Measure.ae_comp_iff (measurable_agreementSet h)).mpr
  have m : μ.map f ⊓ ν.map f ≤ μ.map f := inf_le_left
  have n : μ.map f ⊓ ν.map f ≤ ν.map f := inf_le_right
  filter_upwards [(fibre h μ).filter_mono (ae_mono m),
    (fibre h ν).filter_mono (ae_mono n)] with y hy ky
  rw [Kernel.prod_apply]
  apply (Measure.ae_prod_iff_ae_ae (measurable_agreementSet h)).mpr
  exact hy.mono fun x hx => ky.mono fun z hz => hx.trans hz.symm

/-- Every output measure common to both inputs is realized in full on
the diagonal of observed answers. -/
theorem lift_full (h : Measurable f) :
    (lift f μ ν).fst.map f = μ.map f ⊓ ν.map f := by
  letI := (lift_plan h μ ν).finite
  apply Measure.eq_of_le_of_measure_univ_eq
    ((lift_plan h μ ν).common h (lift_support h μ ν))
  rw [Measure.map_apply h MeasurableSet.univ, preimage_univ, Measure.fst_univ, lift_mass]
  rfl

theorem capacity_mono (h : Measurable f) {k : X → Z}
    (q : Measurable k) (p : Refines f k) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    capacity f μ ν ≤ capacity k μ ν := by
  rw [← lift_mass]
  exact (lift_plan h μ ν).bound q ((lift_support h μ ν).mono fun _ e => agreementSet_mono p e)

#print axioms lift_plan
#print axioms lift_support
#print axioms lift_full
#print axioms capacity_mono
#print axioms Subplan.agreement

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
