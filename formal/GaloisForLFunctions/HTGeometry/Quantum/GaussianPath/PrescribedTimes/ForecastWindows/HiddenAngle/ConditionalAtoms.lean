import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.LinearReadings

/-! # Atomless positive clock readings after both Hamiltonians are revealed -/

open MeasureTheory Set Real Filter
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
noncomputable section

private theorem ae_nonsingular_angles :
    ∀ᵐ w ∂(volume : Measure (ℝ×ℝ)), sin (w.2-w.1)≠0 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (continuous_sin.comp (continuous_snd.sub continuous_fst)).measurable measurable_const).compl).mpr
  filter_upwards with u
  have h := (countable_range (fun k : ℤ => u+(k:ℝ)*π)).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with v hv he
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp he
  change (k:ℝ)*π=v-u at hk
  exact hv ⟨k,by change u+(k:ℝ)*π=v; linarith only [hk]⟩

private def collisions {m : ℕ} (f : Coeff m → ℝ) :=
  {p : Coeff m × Coeff m | f p.1≠0 ∧ f p.2=f p.1}

private theorem independent_collision_null {m : ℕ} (f : Coeff m → ℝ) (hf : Measurable f)
    (hs : ∀ a>0, ∀ x, a*f (a • x)=f x) :
    MeasurableSet (collisions f) ∧ volume (collisions f)=0 := by
  let Bad := collisions f
  have hBad : MeasurableSet Bad := (measurableSet_eq_fun (hf.comp measurable_fst) measurable_const).compl.inter
    (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst))
  have hnull : volume Bad=0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply (Measure.ae_prod_iff_ae_ae hBad.compl).mpr
    filter_upwards with x
    by_cases hx : f x=0
    · exact Eventually.of_forall fun _ h => h.1 hx
    · exact (scale_clock_no_atom f hf hs hx).mono fun _ hy h => hy h.2
  exact ⟨hBad,hnull⟩

private theorem circle_pair_avoids {m : ℕ} (Bad : Set (Coeff m × Coeff m))
    (hBad : MeasurableSet Bad) (hnull : volume Bad=0) :
    ∀ᵐ p ∂(volume : Measure (Coeff m × Coeff m)), ∀ᵐ w ∂(volume : Measure (ℝ×ℝ)),
      (reading w.1 p,reading w.2 p)∉Bad := by
  let Q (w : ℝ×ℝ) (p : Coeff m × Coeff m) := (reading w.1 p, reading w.2 p) ∉ Bad
  let X := (ℝ×ℝ) × (Coeff m × Coeff m)
  have hpair (a : ℝ×ℝ → ℝ) (ha : Measurable a) :
      Measurable (fun z : X => reading (a z.1) z.2) := by
    let k (z : X) := (a z.1,z.2)
    have hk : Measurable k := (ha.comp measurable_fst).prodMk measurable_snd
    exact (measurable_reading m).comp (f:=k) hk
  have hboth : Measurable (fun z : X => (reading z.1.1 z.2,reading z.1.2 z.2)) :=
    (hpair Prod.fst measurable_fst).prodMk (hpair Prod.snd measurable_snd)
  have hm : MeasurableSet {z : X | Q z.1 z.2} := hBad.compl.preimage hboth
  have hr : ∀ᵐ w ∂(volume : Measure (ℝ×ℝ)), ∀ᵐ p ∂(volume : Measure (Coeff m × Coeff m)), Q w p := by
    filter_upwards [ae_nonsingular_angles] with w hw
    exact measure_eq_zero_iff_ae_notMem.mp (pair_reading_null hw hnull)
  exact (Measure.ae_ae_comm (μ:=volume) (ν:=volume) (p:=Q) hm).mp hr

/-- Almost every coefficient circle gives zero angle measure to every
nonzero level of an inverse-homogeneous clock, including levels chosen
after the two defining arrays have been observed. -/
theorem conditional_clock_no_atoms {m : ℕ} (f : Coeff m → ℝ) (hf : Measurable f)
    (hs : ∀ a>0, ∀ x, a*f (a • x)=f x) :
    ∀ᵐ p ∂(volume : Measure (Coeff m × Coeff m)), ∀ c : ℝ, c≠0 →
      ∀ᵐ u ∂(volume : Measure ℝ), f (reading u p)≠c := by
  obtain ⟨hm,hn⟩ := independent_collision_null f hf hs
  filter_upwards [circle_pair_avoids (collisions f) hm hn] with p hp c hc
  have hh := Measure.ae_ae_of_ae_prod (μ:=(volume : Measure ℝ)) (ν:=volume)
    (p:=fun w : ℝ×ℝ => (reading w.1 p,reading w.2 p)∉collisions f) hp
  by_contra h
  have hfreq : ∃ᶠ u in ae (volume : Measure ℝ), f (reading u p)=c := by
    simpa only [not_eventually,not_not] using h
  obtain ⟨u,hu,hu'⟩ := (hfreq.and_eventually hh).exists
  apply h
  filter_upwards [hu'] with v hv he
  exact hv ⟨hu ▸ hc,he.trans hu.symm⟩

#print axioms conditional_clock_no_atoms
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
