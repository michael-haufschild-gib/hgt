import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.MarkedMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# A continuous test for diffuse mass

For each finite set in the unit interval take a polynomial vanishing there
and at zero. Observe its value and that value times the input. This collapses
exactly the selected points and zero. Every pair eventually agrees, but the
overlap acquired by a marked point over the directed system sees only atoms.
-/

open scoped Classical ENNReal unitInterval
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Diffuse

open Atomic MarkedMeasure

def polynomial (s : Finset I) (x : I) : ℝ := ∏ a ∈ insert 0 s, ((x : ℝ) - a)

def observe (s : Finset I) (x : I) : ℝ × ℝ := (polynomial s x, (x : ℝ) * polynomial s x)

def endpoint (_ : I) : ℝ × ℝ := (0, 0)

theorem continuous_observe (s : Finset I) : Continuous (observe s) := by
  have p : Continuous (polynomial s) := continuous_finsetProd (insert 0 s)
    (fun a _ => continuous_subtype_val.sub continuous_const)
  exact p.prodMk (continuous_subtype_val.mul p)

theorem polynomial_zero (s : Finset I) (x : I) : polynomial s x = 0 ↔ x ∈ insert 0 s := by
  simp only [polynomial, Finset.prod_eq_zero_iff, sub_eq_zero, Subtype.coe_inj]
  exact ⟨fun ⟨a, e, k⟩ => k.symm ▸ e, fun e => ⟨x, e, rfl⟩⟩

theorem selected {s : Finset I} {x : I} (p : x ∈ insert 0 s) : observe s x = (0, 0) := by
  rw [observe, (polynomial_zero s x).mpr p, mul_zero]

theorem tower : Coarsening observe := by
  intro s t h x y e
  have p : polynomial s x = polynomial s y := congrArg Prod.fst e
  by_cases k : polynomial s y = 0
  · have a := Finset.insert_subset_insert 0 h
    rw [selected (a ((polynomial_zero s x).mp (p.trans k))),
      selected (a ((polynomial_zero s y).mp k))]
  have z : (x : ℝ) * polynomial s x = (y : ℝ) * polynomial s y := congrArg Prod.snd e
  rw [p] at z
  exact congrArg (observe t) (Subtype.ext (mul_right_cancel₀ k z))

theorem eventually_zero (x : I) : ∀ᶠ s in atTop, observe s x = endpoint x := by
  filter_upwards [eventually_ge_atTop ({x} : Finset I)] with s h
  exact selected (Finset.mem_insert_of_mem (Finset.singleton_subset_iff.mp h))

theorem all_pairs (x y : I) : Collides observe x y := by
  obtain ⟨s, a, b⟩ := ((eventually_zero x).and (eventually_zero y)).exists
  exact ⟨s, a.trans b.symm⟩

theorem closed : IsClosed {p : I × I | Collides observe p.1 p.2} := by
  have h : {p : I × I | Collides observe p.1 p.2} = univ :=
    Set.ext fun p => iff_of_true (all_pairs p.1 p.2) (mem_univ _)
  rw [h]
  exact isClosed_univ

theorem acquired_stage (s : Finset I) :
    acquired (observe s) 0 = (↑(insert 0 s) : Set I) \ {0} := by
  ext x
  have e : observe s x = observe s 0 ↔ x ∈ insert 0 s := by
    rw [selected (Finset.mem_insert_self 0 s)]
    exact ⟨fun p => (polynomial_zero s x).mp (congrArg Prod.fst p), selected⟩
  simp only [acquired, Set.mem_sdiff, mem_preimage, mem_singleton_iff, e, Finset.mem_coe]

theorem acquired_end : acquired endpoint 0 = ({0} : Set I)ᶜ := by
  ext x
  simp [acquired, endpoint]

theorem stage_measure (μ : Measure I) [IsProbabilityMeasure μ] (s : Finset I) :
    omega (observe s) μ (Measure.dirac 0) =
      (μ (↑(insert 0 s) : Set I) - μ {0}) • Measure.dirac (0, 0) := by
  have sub : ({0} : Set I) ⊆ ↑(insert 0 s) := singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  rw [marked (continuous_observe s).measurable, acquired_stage,
    selected (Finset.mem_insert_self 0 s),
    measure_sdiff sub (measurableSet_singleton _).nullMeasurableSet (measure_ne_top μ _)]

theorem terminal_measure (μ : Measure I) [IsProbabilityMeasure μ] :
    omega endpoint μ (Measure.dirac 0) = (1 - μ {0}) • Measure.dirac (0, 0) := by
  rw [marked (show Measurable endpoint from measurable_const), acquired_end,
    prob_compl_eq_one_sub (measurableSet_singleton _)]
  rfl

private theorem finite_sum (μ : Measure I) (s : Finset I) :
    μ (↑s : Set I) = ∑ x ∈ s, μ {x} := by
  have p : (↑s : Set I).PairwiseDisjoint (fun x => ({x} : Set I)) :=
    fun _ _ _ _ e => disjoint_singleton.mpr e
  have a := measure_biUnion_finset (μ := μ) p (fun x _ => measurableSet_singleton _)
  have e : (⋃ b ∈ s, ({b} : Set I)) = (↑s : Set I) := Set.biUnion_of_singleton _
  rw [e] at a
  exact a

/-- The coefficient converges to the total point mass away from the mark.
The terminal coefficient is one minus the mass of the mark. -/
theorem limit (μ : Measure I) [IsProbabilityMeasure μ] :
    Tendsto (fun s => mass (observe s) μ 0) atTop (𝓝 ((∑' x, μ {x}) - μ {0})) := by
  have h : Tendsto (fun s : Finset I => ∑ x ∈ s, μ {x}) atTop (𝓝 (∑' x, μ {x})) :=
    ENNReal.summable.hasSum
  have k : Tendsto (fun s : Finset I => insert 0 s) atTop atTop :=
    tendsto_atTop_mono (fun s => Finset.subset_insert 0 s) tendsto_id
  have p := (ENNReal.tendsto_sub (a := ∑' x, μ {x}) (Or.inr (measure_ne_top μ {0}))).comp
    ((h.comp k).prodMk_nhds tendsto_const_nhds)
  apply p.congr
  intro s
  simp only [Function.comp_apply, mass, stage_measure, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, finite_sum]

/-- One fixed continuous tower distinguishes countably supported laws from
all laws with a diffuse part. -/
theorem test_iff (μ : Measure I) [IsProbabilityMeasure μ] :
    Tendsto (fun s => mass (observe s) μ 0) atTop (𝓝 (mass endpoint μ 0)) ↔ Concentrated μ := by
  have p : ∀ s, Refines (observe s) endpoint := fun _ _ _ _ => rfl
  have m := fun s => (continuous_observe s).measurable
  have q : Measurable endpoint := measurable_const
  refine ⟨fun h => ?_, fun a => concentrated_limit tower p (fun x y _ => all_pairs x y) m q a 0⟩
  obtain ⟨t, _, z⟩ := (continuity_iff tower p m q μ 0).mp h
  let w := ⋃ n, acquired (observe (t n)) 0
  have c : w.Countable := countable_iUnion fun n => by
    rw [acquired_stage]
    exact (insert 0 (t n)).finite_toSet.sdiff.countable
  refine ⟨insert 0 w, c.insert _, measure_mono_null ?_ z⟩
  rw [acquired_end]
  intro x e
  exact ⟨fun k => e (mem_insert_iff.mpr (Or.inl k)), fun k => e (mem_insert_of_mem _ k)⟩

/-- The same condition decides the universal assertion for continuous
planar observers with no new identifications, on directed index sets. -/
theorem universal_iff (μ : Measure I) [IsProbabilityMeasure μ] :
    (∀ (J : Type) [Preorder J] [IsDirectedOrder J] [Nonempty J]
      (F : J → I → ℝ × ℝ) (g : I → ℝ × ℝ), Coarsening F → (∀ j, Continuous (F j)) →
        Continuous g → (∀ j, Refines (F j) g) → Realized F g →
        ∀ x, Tendsto (fun j => mass (F j) μ x) atTop (𝓝 (mass g μ x))) ↔ Concentrated μ := by
  constructor
  · intro h
    exact (test_iff μ).mp (h (Finset I) observe endpoint tower continuous_observe continuous_const
      (fun _ _ _ _ => rfl) (fun x y _ => all_pairs x y) 0)
  intro a J _ _ _ F g h c d p r x
  exact concentrated_limit h p r (fun j => (c j).measurable) d.measurable a x

/-- Lebesgue measure gives zero lattice defect at every finite selection,
while the terminal lattice defect is a point mass of weight one. -/
theorem lebesgue_jump :
    (∀ s, omega (observe s) volume (Measure.dirac 0) = 0) ∧
    omega endpoint volume (Measure.dirac 0) = Measure.dirac (0, 0) := by
  constructor
  · intro s
    rw [stage_measure, (insert 0 s).finite_toSet.measure_zero, measure_singleton, tsub_self,
      zero_smul]
  rw [terminal_measure, measure_singleton, tsub_zero, one_smul]

#print axioms continuous_observe
#print axioms tower
#print axioms eventually_zero
#print axioms closed
#print axioms limit
#print axioms test_iff
#print axioms universal_iff
#print axioms lebesgue_jump

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Diffuse
