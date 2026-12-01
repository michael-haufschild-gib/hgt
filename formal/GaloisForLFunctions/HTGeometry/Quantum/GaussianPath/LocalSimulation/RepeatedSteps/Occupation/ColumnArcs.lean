import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings.ChordArc
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings.PhaseExtraction

/-! # Sharp Haar bound for fitting a prescribed family of output columns -/

open Set Complex MeasureTheory Real
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open SharpOccupation SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings
open private relativeUnitPhasePacket_of_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortArcHaar
noncomputable section
variable {I V : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
private abbrev Rel (r : I) := {i : I // i ≠ r}

/-- Each selected column is tested on its own unit input vector, with
one freely chosen scalar phase for the entire collection. -/
def columnFits (u w : I → V) (θ : I → UnitAddCircle) (e : ℝ) : Prop :=
  ∃ c : UnitAddCircle, ∀ i, ‖((c+θ i).toCircle : ℂ) • u i - w i‖ ≤ e

private theorem one_center (x : I → UnitAddCircle) {e : ℝ} (he : e ∈ Ioo (0:ℝ) (sqrt 2))
    (h : ∀ i, ‖((x i).toCircle : ℂ)-1‖ ≤ e) : x ∈ enclosingUnitArc (physicalArc e) := by
  choose a ha using fun i => QuotientAddGroup.mk_surjective (x i)
  have hn (i) : ‖Complex.exp (((2*π*a i:ℝ):ℂ)*Complex.I)-Complex.exp ((0:ℂ)*Complex.I)‖ ≤ e := by
    have hh := h i
    rw [←ha i] at hh
    simpa only [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,zero_mul,Complex.exp_zero] using hh
  have hx := enclosing_of_common_chord (fun i => 2*π*a i) 0 he hn
  have hval (i) : ((2*π*a i/(2*π):ℝ):UnitAddCircle)=x i := by
    rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
    exact ha i
  simpa only [hval] using hx

private theorem shifted_arc (u w : I → V) (hu : ∀ i, ‖u i‖=1) (hw : ∀ i, ‖w i‖=1)
    {e : ℝ} (he : e ∈ Ioo (0:ℝ) (sqrt 2)) :
    ∃ b : I → UnitAddCircle, ∀ θ, columnFits u w θ e →
      (fun i => θ i-b i) ∈ enclosingUnitArc (physicalArc e) := by
  let q (i) : Circle := ⟨unitPhase (inner ℂ (u i) (w i)),mem_sphere_zero_iff_norm.mpr (norm_unitPhase _)⟩
  choose b hb using fun i => (AddCircle.homeomorphCircle (T:=1) one_ne_zero).surjective (q i)
  simp only [AddCircle.homeomorphCircle_apply] at hb
  refine ⟨b,fun θ ⟨c,hc⟩ => ?_⟩
  let x (i) := c+θ i-b i
  have h (i) : ‖((x i).toCircle : ℂ)-1‖≤e := by
    let t := ((c+θ i).toCircle:ℂ)
    have hs := (sharp_line_chord (u i) (w i) (hu i) (hw i) t (Circle.norm_coe _) ((hc i).trans_lt he.2)).trans (hc i)
    have hq : ((q i):ℂ)≠0 := norm_ne_zero_iff.mp ((Circle.norm_coe _).trans_ne one_ne_zero)
    change ‖t-(q i:ℂ)‖≤e at hs
    change ‖((c+θ i-b i).toCircle:ℂ)-1‖≤e
    rw [sub_eq_add_neg (c+θ i) (b i),AddCircle.toCircle_add,AddCircle.toCircle_neg,hb,Circle.coe_mul,Circle.coe_inv,
      ←div_eq_mul_inv,div_sub_one hq,norm_div,Circle.norm_coe,div_one]
    exact hs
  have hh := one_center x he h
  have hdiff (i j) : x i-x j=(θ i-b i)-(θ j-b j) := by dsimp only [x]; abel
  simpa only [enclosingUnitArc,mem_iUnion,anchoredUnitArc,mem_setOf_eq,hdiff] using hh

/-- After conditioning on any fixed output columns, the Haar mass of
successful relative input phases is bounded by the empty-circuit arc
probability on precisely the selected rows. -/
theorem column_mass [DecidableEq I] (r : I) (u w : I → V)
    (hu : ∀ i, ‖u i‖=1) (hw : ∀ i, ‖w i‖=1) {e : ℝ} (he : e ∈ Ioo (0:ℝ) (sqrt 2)) :
    volume.real {x : Rel r → UnitAddCircle | columnFits u w (relativeUnitPhasePacket r x) e}
      ≤ (Fintype.card I:ℝ)*(physicalArc e)^(Fintype.card I-1) := by
  obtain ⟨b,hb⟩ := shifted_arc u w hu hw he
  let v : Rel r → UnitAddCircle := fun i => b r-b i
  let ρ : Icc (0:ℝ) (1/2) := ⟨physicalArc e,(physicalArc_spec he.1 he.2).1.1.le,(physicalArc_spec he.1 he.2).1.2.le⟩
  let A := relativeEnclosingUnitArc r ρ
  have hs : {x : Rel r → UnitAddCircle | columnFits u w (relativeUnitPhasePacket r x) e}
      ⊆ (fun x => x+v) ⁻¹' A := by
    intro x hx
    let θ (i) := relativeUnitPhasePacket r x i-b i
    have hh : θ∈enclosingUnitArc (physicalArc e) := hb _ hx
    have ha : x+v = fun i : Rel r => θ i-θ r := by
      funext i
      simp only [θ,relativeUnitPhasePacket,dif_pos i.property,dif_neg (not_not.mpr rfl),
        Pi.add_apply,v,zero_sub,sub_neg_eq_add]
      abel
    change relativeUnitPhasePacket r (x+v)∈enclosingUnitArc (physicalArc e)
    rw [ha]
    simpa only [enclosingUnitArc,mem_iUnion,anchoredUnitArc,mem_setOf_eq,relativeUnitPhasePacket_of_sub,
      sub_sub_sub_cancel_right] using hh
  have h := measureReal_mono (μ := volume) hs (measure_ne_top _ _)
  rw [(measurePreserving_add_right volume v).measureReal_preimage (isClosed_relativeEnclosingUnitArc r ρ).measurableSet.nullMeasurableSet] at h
  simpa only [A,Measure.real,volume_relativeEnclosingUnitArc r ρ,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal ρ.property.1] using h

#print axioms column_mass
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
