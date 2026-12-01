import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ArcLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.VisitIndices.Counting

/-! # Forward phase boxes along a free affine clock -/

open MeasureTheory Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AdaptiveSampling EntrySensitivity.PrescribedCharacters.VisitIndices
noncomputable section

private local instance arcProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩
private local instance arcAtomless : NullSingletonClass (volume : Measure UnitAddCircle) :=
  ⟨fun x => by rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp⟩

private theorem arc_boundary (r : ℝ) : volume (frontier (forwardUnitArc r))=0 := by
  let V := ((↑) : ℝ → UnitAddCircle) '' Ioo 0 r
  have ho : IsOpen V := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hs : V⊆interior (forwardUnitArc r) := interior_maximal (image_mono Ioo_subset_Icc_self) ho
  have hn : volume ({0,(r:UnitAddCircle)} : Set UnitAddCircle)=0 := ((finite_singleton _).insert _).measure_zero _
  apply measure_mono_null _ hn
  rw [frontier,(isClosed_forwardUnitArc r).closure_eq]
  rintro z ⟨⟨u,hu,rfl⟩,hz⟩
  rcases hu.1.eq_or_lt with h|h
  · rw [←h,AddCircle.coe_zero]; exact Or.inl rfl
  rcases hu.2.eq_or_lt with h'|h'
  · rw [h']; exact Or.inr rfl
  exact (hz (hs ⟨u,⟨h,h'⟩,rfl⟩)).elim

/-- The coordinates range independently over a closed arc. Its boundary
has Haar mass zero, including in dimension zero. -/
private theorem box_spec {I : Type*} [Fintype I] (r : Icc (0:ℝ) (1/2)) :
    let B := (univ : Set I).pi (fun _ => forwardUnitArc r)
    MeasurableSet B ∧ volume (frontier B)=0 ∧ volume.real B=(r:ℝ)^Fintype.card I := by
  intro B
  refine ⟨MeasurableSet.univ_pi (fun _ => (isClosed_forwardUnitArc _).measurableSet),?_,?_⟩
  · rw [frontier,measure_sdiff interior_subset_closure isOpen_interior.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
    dsimp only [B]
    rw [closure_pi_set,interior_pi_set (finite_univ : (univ : Set I).Finite),volume_pi,Measure.pi_pi,Measure.pi_pi]
    simp only [measure_closure_of_null_frontier (arc_boundary _),measure_interior_of_null_frontier (arc_boundary _),tsub_self]
  · change (volume ((univ : Set I).pi (fun _ => forwardUnitArc r))).toReal=_
    rw [volume_pi,Measure.pi_pi]
    simp only [volume_forwardUnitArc,Finset.prod_const,Finset.card_univ,ENNReal.toReal_pow,ENNReal.toReal_ofReal r.2.1]

open scoped Classical in
/-- The frequency of putting every coordinate in the prescribed forward arc
on a free lattice equals the arc length to the number of coordinates. -/
theorem box_count {I : Type*} [Fintype I] (w : I → ℝ) (a τ : ℝ)
    (hf : FreeAtStep w τ) (r : Icc (0:ℝ) (1/2)) :
    Tendsto (fun n : ℕ => (Nat.count (fun j : ℕ => ∀ i, finiteClockPhasePoint w (a+(j:ℝ)*τ) i∈forwardUnitArc r) n:ℝ)/n)
      atTop (𝓝 ((r:ℝ)^Fintype.card I)) := by
  classical
  let B := (univ : Set I).pi (fun _ => forwardUnitArc r)
  let f (j : ℕ) := finiteClockPhasePoint w (a+(j:ℝ)*τ)
  obtain ⟨hm,hb,hv⟩ := box_spec (I:=I) r
  have hn : (finiteTorusHaarProbabilityMeasure I : Measure _) (frontier B)=0 := by
    rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]; exact hb
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (affine_phaseLaw w τ a hf) hn
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hh
  apply (tendsto_add_atTop_iff_nat 1).mp
  have he := (ENNReal.tendsto_toReal (measure_ne_top volume B)).comp hh
  change Tendsto (fun j => (integerClockPrefixLaw f j : Measure _).real B) atTop (𝓝 (volume.real B)) at he
  rw [hv] at he
  apply he.congr
  intro j
  rw [prefix_count _ _ hm]
  simp only [f,mem_univ_pi,Nat.cast_add,Nat.cast_one]

#print axioms box_count
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
