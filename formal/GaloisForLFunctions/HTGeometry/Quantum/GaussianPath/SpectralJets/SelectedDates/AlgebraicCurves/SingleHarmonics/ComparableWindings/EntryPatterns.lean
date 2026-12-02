import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.ComparableWindings.RoundedRows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CandidateFace
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.HaarRectangles

/-! # Joint entries and misses at prescribed integer windings of one physical pair -/

open MeasureTheory Set Filter Topology Real
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
open EmptyVisitFlux PrescribedTimes.JointSpeeds
noncomputable section
variable {J : Type} [Fintype J]

/-- The flow enters the scalar neighborhood through this ordered energy pair. -/
def pairEntry (k : ℕ) (i j : Level k) (r : ℝ) (q : ℕ) (x : Coupling k) : Prop :=
  let E := sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x
  let t := pairDate (fun l => -E l) j i r q
  let w := fun l => -E l/(2*π)
  visitEntry w r t ∧ pairFace (forwardUnitArc r) w r t j i

omit [Fintype J] in
private theorem rounded_entry (k : ℕ) {i j : Level k} (hij : j < i)
    (r : J→Ioo (0:ℝ) (1/2)) (v : J→ℝ) (n : ℕ) (l : J) (x : Coupling k)
    (hs : Function.Injective (sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x)) :
    pairEntry k i j (r l) ⌊(n:ℝ)*v l⌋₊ x ↔
      (fun a => roundedRows k i j v (fun s => r s) n x (l,a))∈closedBox (Outside i j) (r l) := by
  let q := ⌊(n:ℝ)*v l⌋₊
  have hrow : (fun a => roundedRows k i j v (fun s => r s) n x (l,a)) =
      finiteClockPhasePoint (gapFrequency k i j x) (2*π*(1-(r l:ℝ)+(q:ℝ))) := by
    funext a
    change ((_:ℝ):UnitAddCircle)=((_:ℝ):UnitAddCircle)
    congr 1
    dsimp only [roundedRows,finiteClockPhasePoint,q]
    field_simp [two_pi_pos.ne']
  rw [hrow]
  have hf := box_iff_face k hij (r l) q x hs
  exact ⟨fun he => hf.mp he.2,fun h => ⟨(entry_iff_closed_face _ (r l).2.1.le (r l).2.2).mpr
    ⟨j,i,hf.mpr h⟩,hf.mpr h⟩⟩

/-- Every finite pattern of entries and misses has the independent Bernoulli
limit. The measure may already be conditioned on any positive-mass event. -/
theorem winding_entry_patterns (k : ℕ) {i j : Level k} (hij : j < i)
    (r : J→Ioo (0:ℝ) (1/2)) (v : J→ℝ) (hv : RationallyIndependentFrequency v)
    (hp : ∀ l, 0≤v l) (hit : J→Bool) (G : ProbabilityMeasure (Coupling k))
    (hG : (G : Measure (Coupling k))≪volume) :
    Tendsto (fun n : ℕ => (G : Measure _).real {x | ∀ l, pairEntry k i j (r l) ⌊(n:ℝ)*v l⌋₊ x ↔ hit l=true})
      atTop (𝓝 (∏ l, if hit l then (r l:ℝ)^(2^(k+3)-2) else 1-(r l:ℝ)^(2^(k+3)-2))) := by
  classical
  let X (l : J) := closedBox (Outside i j) (r l)
  let A (l : J) := if hit l then X l else (X l)ᶜ
  letI : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Outside i j))) := by
    rw [←finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]; infer_instance
  have hX (l : J) : MeasurableSet (X l) := (isClosed_set_pi fun _ _ => isClosed_forwardUnitArc _).measurableSet
  have hA (l : J) : MeasurableSet (A l) := by
    cases he : hit l <;> simp only [A,he,Bool.false_eq_true,if_false,if_true]
    · exact (hX l).compl
    · exact hX l
  have hbox (l : J) := (box_volumes (I:=Outside i j) ⟨(r l:ℝ),(r l).2.1.le,(r l).2.2.le⟩).2.2
  have hbd (l : J) : volume (frontier (A l))=0 := by
    cases he : hit l <;> simpa only [A,X,he,Bool.false_eq_true,if_false,if_true,frontier_compl] using (hbox l).2
  have hmass (l : J) : volume.real (X l)=(r l:ℝ)^(2^(k+3)-2) := by
    rw [measureReal_def,show volume (X l)=_ from (hbox l).1,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (r l).2.1.le,outside_card i j hij.ne.symm,Fintype.card_fin]
  let Z : J→UnitAddTorus (Outside i j) := fun _ => 0
  obtain ⟨hm,hf,hvB⟩ := phaseRectangle_spec A Z hA hbd
  let H := finiteTorusHaarProbabilityMeasure (J×Outside i j)
  have hfront : (H : Measure _) (frontier (phaseRectangle A Z))=0 := by
    rwa [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (rounded_rows_haar k hij.ne.symm v (fun l => r l) hv hp G hG) hfront
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at ht
  have hl := (ENNReal.tendsto_toReal (measure_ne_top volume (phaseRectangle A Z))).comp ht
  change Tendsto _ _ (𝓝 (volume.real (phaseRectangle A Z))) at hl
  rw [hvB] at hl
  have hprod (l : J) : volume.real (A l) =
      if hit l then (r l:ℝ)^(2^(k+3)-2) else 1-(r l:ℝ)^(2^(k+3)-2) := by
    cases he : hit l <;> simp only [A,he,Bool.false_eq_true,if_false,if_true]
    · rw [measureReal_compl (hX l),probReal_univ,hmass]
    · exact hmass l
  simp_rw [hprod] at hl
  have hs : ∀ᵐ x ∂(G : Measure _), Function.Injective (sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x) :=
    hG.ae_le ((ae_iff.mpr (volume_notMaximallyProjective_chain_eq_zero k)).mono fun _ hx =>
      injective_sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) hx.injective)
  apply hl.congr
  intro n
  change ((G.map (measurable_roundedRows k i j v (fun l => (r l:ℝ)) n).aemeasurable :
    Measure (UnitAddTorus (J×Outside i j))) (phaseRectangle A Z)).toReal=_
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_roundedRows ..) hm]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hs] with x hx
  apply propext
  change (∀ l, Z l+(fun a => roundedRows k i j v (fun t => r t) n x (l,a))∈A l) ↔ _
  apply forall_congr'
  intro l
  have he := rounded_entry k hij r v n l x hx
  cases hh : hit l <;> simp only [Z,zero_add,A,X,hh,Bool.false_eq_true,if_false,if_true,
    mem_compl_iff,iff_false,iff_true] <;> first | exact he.symm | exact he.not.symm

/-- The frozen Gaussian chain has independent limiting entry indicators at
comparable integer windings of each fixed ordered energy pair. -/
theorem gaussian_winding_entry_patterns (k : ℕ) {i j : Level k} (hij : j < i)
    (r : J→Ioo (0:ℝ) (1/2)) (v : J→ℝ) (hv : RationallyIndependentFrequency v)
    (hp : ∀ l, 0≤v l) (hit : J→Bool) :
    let μ := centredProductGaussian (Fin (Fintype.card (ChainLabel (k+3)))) 1
    Tendsto (fun n : ℕ => μ.real {x | ∀ l, pairEntry k i j (r l) ⌊(n:ℝ)*v l⌋₊ x ↔ hit l=true})
      atTop (𝓝 (∏ l, if hit l then (r l:ℝ)^(2^(k+3)-2) else 1-(r l:ℝ)^(2^(k+3)-2))) :=
  winding_entry_patterns k hij r v hv hp hit ⟨centredProductGaussian _ 1,inferInstance⟩
    (productGaussian_absolutelyContinuous _ one_ne_zero _)

#print axioms gaussian_winding_entry_patterns
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
