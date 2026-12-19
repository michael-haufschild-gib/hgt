import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelChirality
import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Diffuse
import GaloisForLFunctions.HTGeometry.ConstitutiveGlobalFormationInformationProperness

/-!
# Every stage recovers the two laws, but the terminal answer reverses them

Mix Lebesgue probability and a point mass on the unit interval. The
mixture weight is exactly the parameter of a recoverable Bernoulli law.
Every polynomial stage hides only finitely many additional points at the
mark, so it still recovers both components. The constant terminal answer
forgets a strictly positive finite-information current.
-/

open scoped Classical ENNReal NNReal ProbabilityTheory unitInterval
open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

/-- An exact chronology test using one answer space, the source itself.
The reverse implication permits arbitrary measurable endomorphisms. -/
theorem selection_iff {X J : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [LinearOrder J] (C : StrictKLChronology J X) (s t : J) :
    s = t ↔ ∃ f θ : X → X, Measurable f ∧ Measurable θ ∧
      (∀ x, θ (θ x) = x) ∧ ((C.law s).map f).map θ = (C.law t).map f ∧
      AllPriors f (C.law s) (C.law t) := by
  constructor
  · rintro rfl
    letI := C.finite s
    have d : Decodable id (C.law s) (C.law s) := ⟨Kernel.id, inferInstance, by simp⟩
    exact ⟨id, id, measurable_id, measurable_id, fun _ => rfl, Measure.map_id,
      d.priors measurable_id⟩
  rintro ⟨f, θ, h, m, i, e, a⟩
  exact selection C s t h a m i e

#print axioms selection_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.HiddenCurrent

open Borel
open Diffuse (observe endpoint continuous_observe)
open MarkedMeasure (omega)

/-- Read the diffuse component by asking whether the input is nonzero. -/
def component (x : I) : Bool := if x = 0 then false else true

theorem component_measurable : Measurable component :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

theorem diffuse_component : (volume : Measure I).map component = Measure.dirac true := by
  have e : component =ᵐ[(volume : Measure I)] fun _ => true := by
    apply ae_iff.mpr
    apply measure_mono_null _ (measure_singleton (0 : I))
    intro x h
    by_contra k
    exact h (if_neg k)
  rw [Measure.map_congr e, Measure.map_const, measure_univ, one_smul]

theorem atom_component : (Measure.dirac (0 : I)).map component = Measure.dirac false := by
  rw [Measure.map_dirac, component, if_pos rfl]

theorem decode_components : Decodable component volume (Measure.dirac 0) := by
  apply decode_separated component_measurable
  rw [capacity, diffuse_component, atom_component, MarkedMeasure.inf_dirac]
  simp

/-- The same observer decodes both components at every stage. -/
theorem decode_stage (s : Finset I) : Decodable (observe s) volume (Measure.dirac 0) := by
  have h := (continuous_observe s).measurable
  have e : omega (observe s) volume (Measure.dirac 0) univ = 0 := by
    simp [Diffuse.lebesgue_jump.1 s]
  apply decode_separated h
  rw [(zero_defect_iff h).mp e, MarkedMeasure.inf_dirac, measure_singleton]
  simp

def law (p : I) : Measure I :=
  unitInterval.toNNReal p • volume + unitInterval.toNNReal (σ p) • Measure.dirac 0

theorem component_law (p : I) : (law p).map component = Ber(true, false, p) := by
  rw [law, Measure.map_add _ _ component_measurable, Measure.map_smul, Measure.map_smul,
    diffuse_component, atom_component, bernoulliMeasure_def]

instance probability (p : I) : IsProbabilityMeasure (law p) := by
  constructor
  have e := congrArg (fun μ : Measure Bool => μ univ) (component_law p)
  change (law p).map component univ = Ber(true, false, p) univ at e
  rw [Measure.map_apply component_measurable MeasurableSet.univ, preimage_univ] at e
  exact e.trans measure_univ

theorem stage_recovers (s : Finset I) (p q : I) : Decodable (observe s) (law p) (law q) :=
  (decode_stage s).mix (continuous_observe s).measurable _ _ _ _

theorem silent (s : Finset I) (p q : I) : AllPriors (observe s) (law p) (law q) :=
  (stage_recovers s p q).priors (continuous_observe s).measurable

theorem sufficient (s : Finset I) (p q : I) : IsKLPairSufficient (law p) (law q) (observe s) :=
  (stage_recovers s p q).sufficient (continuous_observe s).measurable

theorem total_cost (p q : I) : klDiv (law p) (law q) =
    klDiv Ber(true, false, p) Ber(true, false, q) := by
  have k : Decodable component (law p) (law q) :=
    decode_components.mix component_measurable _ _ _ _
  rw [← component_law, ← component_law, k.kl component_measurable]

theorem endpoint_law (p : I) : (law p).map endpoint = Measure.dirac (0, 0) := by
  unfold endpoint
  rw [Measure.map_const, measure_univ, one_smul]

def half : I := ⟨1/2, by constructor <;> norm_num⟩
def quarter : I := ⟨1/4, by constructor <;> norm_num⟩

theorem finite_costs : klDiv (law half) (law quarter) ≠ ∞ ∧
    klDiv (law quarter) (law half) ≠ ∞ := by
  rw [total_cost, total_cost]
  constructor <;> apply klDiv_bernoulli_ne_top <;> norm_num [half, quarter]

theorem value : klChirality (law half) (law quarter) = Real.log (256 / 243) / 4 := by
  have a := toReal_klDiv_bernoulli half quarter (by norm_num [half]) (by norm_num [half])
    (by norm_num [quarter]) (by norm_num [quarter])
  have b := toReal_klDiv_bernoulli quarter half (by norm_num [quarter]) (by norm_num [quarter])
    (by norm_num [half]) (by norm_num [half])
  rw [klChirality, total_cost, total_cost, a, b]
  change (1/2 : ℝ) * Real.log (1/2 / (1/4)) + (1 - 1/2) * Real.log ((1 - 1/2) / (1 - 1/4)) -
    (1/4 * Real.log (1/4 / (1/2)) + (1 - 1/4) * Real.log ((1 - 1/4) / (1 - 1/2))) = _
  rw [show (256 : ℝ) / 243 = 2 ^ 8 / 3 ^ 5 by norm_num,
    Real.log_div (by norm_num : (2 : ℝ)^8 ≠ 0) (by norm_num : (3 : ℝ)^5 ≠ 0),
    Real.log_pow, Real.log_pow,
    show (1/2 : ℝ) / (1/4) = 2 by norm_num,
    show (1 - 1/2 : ℝ) / (1 - 1/4) = 2/3 by norm_num,
    show (1/4 : ℝ) / (1/2) = 1/2 by norm_num,
    show (1 - 1/4 : ℝ) / (1 - 1/2) = 3/2 by norm_num,
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  norm_num
  ring

theorem positive : 0 < klChirality (law half) (law quarter) := by
  rw [value]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- A two-parameter strict chronology with finite costs in both directions. -/
def chronology : StrictKLChronology Bool I where
  law b := if b then law quarter else law half
  finite b := by
    cases b
    · exact inferInstanceAs (IsFiniteMeasure (law half))
    exact inferInstanceAs (IsFiniteMeasure (law quarter))
  strict s t := by
    cases s <;> cases t
    · change false < false ↔ 0 < klChirality (law half) (law half)
      simp [klChirality]
    · exact iff_of_true (by decide) positive
    · change true < false ↔ 0 < klChirality (law quarter) (law half)
      rw [klChirality_swap]
      exact iff_of_false (by decide) (not_lt_of_ge (neg_nonpos.mpr positive.le))
    change true < true ↔ 0 < klChirality (law quarter) (law quarter)
    simp [klChirality]

/-- Every pair of inputs eventually agrees, each stage preserves all prior
tests and both directed information costs, and the identity involution
exchanges the terminal laws. Source chirality is nevertheless positive. -/
theorem counterexample :
    Atomic.Coarsening observe ∧ Atomic.Realized observe endpoint ∧
    (∀ s, AllPriors (observe s) (law half) (law quarter) ∧
      IsKLPairSufficient (law half) (law quarter) (observe s)) ∧
    ((law half).map endpoint).map id = (law quarter).map endpoint ∧
    0 < klChirality (law half) (law quarter) ∧
    ¬ Decodable endpoint (law half) (law quarter) := by
  have e : ((law half).map endpoint).map id = (law quarter).map endpoint := by
    rw [Measure.map_id, endpoint_law, endpoint_law]
  refine ⟨Diffuse.tower, fun x y _ => Diffuse.all_pairs x y,
    fun s => ⟨silent s _ _, sufficient s _ _⟩, e, positive, ?_⟩
  intro d
  have h : Measurable endpoint := measurable_const
  exact (ne_of_gt positive) (klChirality_eq_zero_of_sufficient_reversal _ _ h
    (d.sufficient h) measurable_id (fun _ => rfl) e
    (map_reversal_reverse_of_involution _ _ measurable_id (fun _ => rfl) e))

#print axioms stage_recovers
#print axioms silent
#print axioms sufficient
#print axioms finite_costs
#print axioms value
#print axioms chronology
#print axioms counterexample

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.HiddenCurrent
