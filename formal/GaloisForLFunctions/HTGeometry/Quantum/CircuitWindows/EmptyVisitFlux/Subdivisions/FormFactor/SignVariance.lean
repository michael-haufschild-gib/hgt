import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.BoxLaw
import GaloisForLFunctions.HTGeometry.DiagonalProjectorClockPackingLaw

/-! # Odd characters on doubled scalar-entry boxes -/
open Filter MeasureTheory Set Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {L : Type*} [Fintype L]

/-- The scalar enclosure tested at twice the observation time. -/
def doubleBox (L : Type*) (r : ℝ) : Set (UnitAddTorus L) :=
  (fun x j => (2:ℤ) • x j) ⁻¹' closedBox L r

theorem doubleBox_spec (L : Type*) [Fintype L] (r : Icc (0:ℝ) (1/2)) :
    IsClosed (doubleBox L r) ∧ volume (frontier (doubleBox L r))=0 ∧
      volume.real (doubleBox L r)=(r:ℝ)^Fintype.card L := by
  let f (x : UnitAddTorus L) (j : L) := (2:ℤ) • x j
  have hC : IsClosed (closedBox L r) := isClosed_set_pi fun _ _ => isClosed_forwardUnitArc _
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hm : MeasurePreserving f volume volume := Measure.measurePreserving_zsmul volume (by norm_num : (2:ℤ)≠0)
  obtain ⟨_,_,hv,hb⟩ := box_volumes (I:=L) r
  refine ⟨hC.preimage hf,measure_mono_null (hf.frontier_preimage_subset _) ?_,?_⟩
  · rw [hm.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,hb]
  · change (volume (f ⁻¹' closedBox L r)).toReal=_
    rw [hm.measure_preimage hC.measurableSet.nullMeasurableSet,hv,ENNReal.toReal_pow,ENNReal.toReal_ofReal r.2.1]

private def flipShift [DecidableEq L] (j l : L) : UnitAddCircle :=
  if l=j then ((1/2:ℝ):UnitAddCircle) else 0

private theorem flip_preserves [DecidableEq L] (r : Icc (0:ℝ) (1/2)) (j : L) :
    MeasurePreserving (Homeomorph.addRight (flipShift j)) (volume.restrict (doubleBox L r)) (volume.restrict (doubleBox L r)) := by
  let f := Homeomorph.addRight (flipShift j)
  have hm : MeasurePreserving f volume volume := measurePreserving_add_right volume _
  have hhalf : (2:ℤ) • (((1/2:ℝ):UnitAddCircle))=0 := by
    rw [←AddCircle.coe_zsmul,zsmul_eq_mul,show (2:ℤ)*(1/2:ℝ)=1 by norm_num,AddCircle.coe_period]
  have hs (l : L) : (2:ℤ) • flipShift j l=0 := by
    by_cases h : l=j
    · rw [flipShift,if_pos h,hhalf]
    · rw [flipShift,if_neg h,zsmul_zero]
  have hb : f ⁻¹' doubleBox L r=doubleBox L r := by
    ext x
    change (fun l => (2:ℤ) • (x l+flipShift j l))∈closedBox L r ↔ _
    simp only [zsmul_add,hs,add_zero]
    rfl
  have hB := (doubleBox_spec L r).1.measurableSet
  refine ⟨hm.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply hm.measurable hS,Measure.restrict_apply (hm.measurable hS),Measure.restrict_apply hS,
    ←hb,←preimage_inter,hm.measure_preimage (hS.inter hB).nullMeasurableSet,hb]

/-- The odd harmonic of a free relative phase. -/
def oddPhase (m : ℕ) (j : L) (x : UnitAddTorus L) : ℂ := (x j).toCircle^(2*m+1)

omit [Fintype L] in
private theorem oddPhase_flip [DecidableEq L] (m : ℕ) (j l : L) (x : UnitAddTorus L) :
    oddPhase m l (x+flipShift j)=if l=j then -oddPhase m l x else oddPhase m l x := by
  have hhalf := coe_toCircle_half
  by_cases h : l=j
  · simp only [oddPhase,Pi.add_apply,flipShift,if_pos h,AddCircle.toCircle_add,Circle.coe_mul,
      hhalf,pow_add,pow_mul,pow_one,neg_sq,mul_neg,mul_one]
  · simp [oddPhase,flipShift,h]

/-- Each half-turn changes the sign of one odd character and preserves
the doubled enclosure. Inserting a character therefore adds exactly its
unit variance, by the parallelogram law. -/
theorem doubleBox_odd_variance (r : Icc (0:ℝ) (1/2)) (m : ℕ) (c : ℂ) (S : Finset L) :
    (∫ x in doubleBox L r, ‖c+∑ j∈S, oddPhase m j x‖^2) =
      (‖c‖^2+S.card)*volume.real (doubleBox L r) := by
  classical
  let μ := volume.restrict (doubleBox L r)
  have hB := (doubleBox_spec L r).1.measurableSet
  have hmu : μ.real univ=volume.real (doubleBox L r) := by simp [μ,Measure.real]
  have hc (j : L) : Continuous (oddPhase m j) := by
    exact ((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply j))).pow _)
  induction S using Finset.induction_on with
  | empty => simp [Measure.real,mul_comm]
  | @insert j S hj ih =>
    let A (x : UnitAddTorus L) := c+∑ l∈S, oddPhase m l x
    let b := oddPhase m j
    have hA : Continuous A := continuous_const.add (continuous_finsetSum _ fun l _ => hc l)
    have hplus : Integrable (fun x => ‖A x+b x‖^2) μ :=
      ((hA.add (hc j)).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hminus : Integrable (fun x => ‖A x-b x‖^2) μ :=
      ((hA.sub (hc j)).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbase : Integrable (fun x => ‖A x‖^2) μ :=
      (hA.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum (x : UnitAddTorus L) : A (x+flipShift j)=A x := by
      apply congrArg (c+·)
      exact Finset.sum_congr rfl fun l hl => (oddPhase_flip m j l x).trans
        (if_neg (fun h : l=j => hj (h ▸ hl)))
    have hp := (flip_preserves r j).integral_comp (Homeomorph.addRight (flipShift j)).measurableEmbedding
      (fun x => ‖A x+b x‖^2)
    change (∫ x, ‖A (x+flipShift j)+b (x+flipShift j)‖^2 ∂μ)=_ at hp
    simp only [hsum,b,oddPhase_flip,if_true,←sub_eq_add_neg] at hp
    have hr (x : UnitAddTorus L) : ‖A x+b x‖^2+‖A x-b x‖^2=2*(‖A x‖^2+1) := by
      have h := parallelogram_law_with_norm ℂ (A x) (b x)
      have hb : ‖b x‖=1 := by simp [b,oddPhase,norm_pow]
      simpa only [hb,one_pow] using h
    have hi := integral_congr_ae (μ:=μ) (Filter.Eventually.of_forall hr)
    rw [integral_add hplus hminus,integral_const_mul,integral_add hbase (integrable_const 1),
      integral_const,smul_eq_mul,mul_one,hmu] at hi
    change (∫ x, ‖A x‖^2 ∂μ)=_ at ih
    rw [ih] at hi
    have hrep (x : UnitAddTorus L) : c+∑ l∈insert j S, oddPhase m l x=A x+b x := by
      rw [Finset.sum_insert hj]; dsimp only [A,b]; abel
    simp only [hrep,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    change (∫ x, ‖A x+b x‖^2 ∂μ)=_
    change (∫ x, ‖A x-b x‖^2 ∂μ)=(∫ x, ‖A x+b x‖^2 ∂μ) at hp
    rw [hp] at hi
    linarith only [hi]

#print axioms doubleBox_spec
#print axioms doubleBox_odd_variance
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
