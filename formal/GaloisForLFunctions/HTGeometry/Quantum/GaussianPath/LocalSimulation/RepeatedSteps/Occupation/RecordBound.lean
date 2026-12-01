import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.JointTube
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.Characters
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Occupation of column tests along convergent sequences of simulator steps -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
noncomputable section

private abbrev Tor (I : Type) := UnitAddTorus I
private abbrev Rel {I : Type} (r : I) := {i : I // i ≠ r}

variable {I J V : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Only the limiting step frequencies matter. All origins and record lengths
may vary, and the simulator may have repeated or resonant eigenvalues. -/
theorem record_tube_bound (r : I) (u : I → V) (hu : ∀ i, ‖u i‖ = 1)
    (w : Tor J → I → V) (hc : Continuous w) (hw : ∀ y i, ‖w y i‖ = 1)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (a z : ℕ → Tor (Rel r ⊕ J))
    {v : Tor (Rel r ⊕ J)} (hz : Tendsto z atTop (𝓝 v)) (F : IntermediateField ℚ ℂ)
    (hi : AlgebraicIndependent F (fun i => ((v (Sum.inl i)).toCircle : ℂ)))
    (hy : ∀ j, ((v (Sum.inr j)).toCircle : ℂ) ∈ F)
    {e b : ℝ} (he : e ∈ Ioo (0:ℝ) (Real.sqrt 2))
    (hb : (Fintype.card I:ℝ) * SharpOccupation.physicalArc e^(Fintype.card I-1) < b) :
    ∀ᶠ k in atTop, (integerClockPrefixLaw (fun j : ℕ => a k + j • z k) (N k) : Measure _).real
      (jointTube r u w e) < b := by
  classical
  let A := jointTube r u w e
  let law (k : ℕ) := integerClockPrefixLaw (fun j : ℕ => a k + j • z k) (N k)
  have hsep (m : (Rel r ⊕ J) → ℤ) (hm : m ∘ Sum.inl ≠ 0) :
      UnitAddTorus.mFourier m v ≠ 1 := by
    have h := mixed_frequency_ne_one F _ hi _ hy (m ∘ Sum.inl) hm (m ∘ Sum.inr)
    change (∏ i, fourier (m i) (v i)) ≠ 1
    rw [Fintype.prod_sum_type]
    simpa only [fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow,Function.comp_apply] using h
  by_contra hbad
  obtain ⟨f,hf,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨μ,g,hg,hμ⟩ := CompactSpace.tendsto_subseq (law ∘ f)
  let l := f ∘ g
  have hl : Tendsto l atTop atTop := hf.tendsto_atTop.comp hg.tendsto_atTop
  have hmass := joint_tube_mass r u hu w hc hw μ he (fun m hm =>
    limit_character_zero (N ∘ l) (hN.comp hl) (a ∘ l) (z ∘ l) (hz.comp hl) hμ m (hsep m hm))
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (isClosed_jointTube r u w hc e)
  have hμb : (μ : Measure _) A < ENNReal.ofReal b :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (hmass.trans_lt hb)
  obtain ⟨k,hk⟩ := (eventually_lt_of_limsup_lt (hlim.trans_lt hμb)).exists
  exact hfail (g k) ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hk)

#print axioms record_tube_bound
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
