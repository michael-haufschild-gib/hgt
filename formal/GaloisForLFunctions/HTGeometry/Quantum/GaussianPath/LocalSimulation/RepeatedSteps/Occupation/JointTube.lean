import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.ColumnArcs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.FreeTranslations
import GaloisForLFunctions.HTGeometry.FiniteSpectralRecurrenceFrequencyLaw
import Mathlib.Topology.Maps.Proper.Basic

/-! # Closed column tests in the joint physical and simulator phase space -/

open Set MeasureTheory
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open SharpOccupation
open private continuous_relativeUnitPhasePacket from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortArcHaar
noncomputable section
variable {I J V : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
private abbrev Rel (r : I) := {i : I // i≠r}
private abbrev Tor (I : Type) := UnitAddTorus I

omit [Fintype I] [Nonempty I] [DecidableEq I] in
/-- A simultaneous column test stays closed under limits of output
vectors and input phases, even when a diagonal matrix entry vanishes. -/
theorem isClosed_column_fits {X : Type*} [TopologicalSpace X] (u : I → V)
    (w : X → I → V) (hw : Continuous w) (θ : X → Tor I) (hθ : Continuous θ) (e : ℝ) :
    IsClosed {x | columnFits u (w x) (θ x) e} := by
  let F (i : I) (p : X × UnitAddCircle) := ‖((p.2+θ p.1 i).toCircle : ℂ) • u i-w p.1 i‖
  have hf (i : I) : Continuous (F i) := by
    have h₁ : Continuous (fun p : X × UnitAddCircle => θ p.1 i) :=
      (continuous_apply i).comp (hθ.comp continuous_fst)
    have h₂ : Continuous (fun p : X × UnitAddCircle => w p.1 i) :=
      (continuous_apply i).comp (hw.comp continuous_fst)
    dsimp only [F]
    fun_prop
  have heq : {x | columnFits u (w x) (θ x) e}=Prod.fst '' (⋂ i, {p | F i p≤e}) := by
    ext x
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨(x,c),mem_iInter.mpr hc,rfl⟩
    · rintro ⟨⟨y,c⟩,h,rfl⟩
      have hs : ∀ i, (y,c) ∈ {p : X × UnitAddCircle | F i p ≤ e} := mem_iInter.mp h
      exact ⟨c,hs⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun i => isClosed_le (hf i) continuous_const)

def jointTube (r : I) (u : I → V) (w : Tor J → I → V) (e : ℝ) :
    Set (Tor (Rel r ⊕ J)) :=
  {y | columnFits u (w (y ∘ Sum.inr)) (relativeUnitPhasePacket r (y ∘ Sum.inl)) e}

omit [Fintype J] in
theorem isClosed_jointTube (r : I) (u : I → V) (w : Tor J → I → V) (hw : Continuous w) (e : ℝ) :
    IsClosed (jointTube r u w e) :=
  isClosed_column_fits u _ (hw.comp (continuous_pi fun j => continuous_apply (Sum.inr j))) _
    ((continuous_relativeUnitPhasePacket r).comp (continuous_pi fun i => continuous_apply (Sum.inl i))) e

/-- The step output may use every simulator phase. Vanishing mixed
physical characters still forces the sharp arc bound for the joint fit. -/
theorem joint_tube_mass (r : I) (u : I → V) (hu : ∀ i, ‖u i‖=1)
    (w : Tor J → I → V) (hc : Continuous w) (hw : ∀ y i, ‖w y i‖=1)
    (μ : ProbabilityMeasure (Tor (Rel r ⊕ J))) {e : ℝ} (he : e∈Ioo (0:ℝ) (Real.sqrt 2))
    (hμ : ∀ m : (Rel r ⊕ J) → ℤ, m ∘ Sum.inl ≠ 0 →
      ∫ x, UnitAddTorus.mFourier m x ∂(μ : Measure _) = 0) :
    (μ : Measure _).real (jointTube r u w e)≤(Fintype.card I:ℝ)*(physicalArc e)^(Fintype.card I-1) := by
  apply free_fiber_bound μ hμ _ (isClosed_jointTube r u w hc e).measurableSet
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (physicalArc_spec he.1 he.2).1.1.le _))
  intro y
  let z := y ∘ Sum.inl
  let b := y ∘ Sum.inr
  let B := {h : Tor (Rel r) | columnFits u (w b) (relativeUnitPhasePacket r h) e}
  have hB : IsClosed B := isClosed_column_fits u _ continuous_const _ (continuous_relativeUnitPhasePacket r) e
  have hpre : (fun t => freeShift (y,t)) ⁻¹' jointTube r u w e=(fun t => z+t) ⁻¹' B := by
    ext t
    change columnFits u (w (fun j => y (Sum.inr j)+0)) _ e ↔ _
    simp only [add_zero]
    rfl
  rw [hpre,finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume,
    (measurePreserving_add_left volume z).measureReal_preimage hB.measurableSet.nullMeasurableSet]
  exact column_mass r u (w b) hu (hw b) he

#print axioms joint_tube_mass
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
