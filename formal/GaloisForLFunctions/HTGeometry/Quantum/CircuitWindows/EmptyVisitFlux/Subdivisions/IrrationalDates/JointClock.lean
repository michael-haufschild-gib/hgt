import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.BoxLaw

/-! # Dilating one observation of a nonresonant contact clock

Every new character resonance fixes the dilation to one ratio of integer
energy sums. Outside their countable range the two phase readings are independent.
-/
open Filter Topology MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open AdaptiveSampling
open private prefix_real from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.BoxLaw
noncomputable section
variable {L J : Type*} [Fintype L] [Fintype J]

/-- Possible resonances for sampling f at time t and g at time αt
on an arithmetic clock with period τ. -/
def exceptionalDilations (f : L → ℝ) (g : J → ℝ) (τ : ℝ) : Set ℝ :=
  Set.range (fun p : (L→ℤ) × (J→ℤ) × ℤ =>
    ((p.2.2:ℝ)*(2*Real.pi)-τ*finiteTorusCharacterDetuning p.1 f) /
      (τ*finiteTorusCharacterDetuning p.2.1 g))

theorem countable_exceptionalDilations (f : L → ℝ) (g : J → ℝ) (τ : ℝ) :
    (exceptionalDilations f g τ).Countable := countable_range _

/-- Every mixed character with nonzero second component rules out at most
one dilation. The others are excluded by freeness of the first clock. -/
theorem joint_free {f : L → ℝ} {g : J → ℝ} {τ α : ℝ}
    (hτ : τ≠0) (hf : FreeAtStep f τ) (hg : RationallyIndependentFrequency g)
    (hα : α ∉ exceptionalDilations f g τ) :
    FreeAtStep (Sum.elim f (fun j => α*g j)) τ := by
  intro m k hr
  let a := fun l : L => m (Sum.inl l)
  let b := fun j : J => m (Sum.inr j)
  have hd : finiteTorusCharacterDetuning m (Sum.elim f (fun j => α*g j)) =
      finiteTorusCharacterDetuning a f+α*finiteTorusCharacterDetuning b g := by
    simp only [finiteTorusCharacterDetuning,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.mul_sum,a,b]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hd] at hr
  by_cases h : finiteTorusCharacterDetuning b g=0
  · have hb := hg b h
    rw [h,mul_zero,add_zero] at hr
    have ha := hf a k hr
    funext u
    cases u with
    | inl l => exact congrFun ha l
    | inr j => exact congrFun hb j
  · exfalso
    apply hα
    refine ⟨⟨a,b,k⟩,?_⟩
    apply (div_eq_iff (mul_ne_zero hτ h)).mpr
    linear_combination -hr

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- On a free joint clock, each pair of Haar continuity sets has the
product frequency. The second observation uses the original frequencies at αt. -/
theorem joint_test_frequency (f : L → ℝ) (g : J → ℝ) (τ α a : ℝ)
    (h : FreeAtStep (Sum.elim f (fun j => α*g j)) τ)
    (X : Set (L → UnitAddCircle)) (Y : Set (J → UnitAddCircle))
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hx : volume (frontier X)=0) (hy : volume (frontier Y)=0) :
    let t := fun k : ℕ => a+(k:ℝ)*τ
    Tendsto (fun N : ℕ => (countTicks (fun k => finiteClockPhasePoint f (t k) ∈ X ∧
      finiteClockPhasePoint g (α*t k) ∈ Y) (N+1):ℝ)/(N+1)) atTop (𝓝 (volume.real X*volume.real Y)) := by
  classical
  intro t
  let w := Sum.elim f (fun j => α*g j)
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : L⊕J => UnitAddCircle)
  let V := split ⁻¹' (X ×ˢ Y)
  have hc : Continuous split := (Homeomorph.sumPiEquivProdPi L J (fun _ => UnitAddCircle)).continuous
  have hp : MeasurePreserving split volume volume := volume_measurePreserving_sumPiEquivProdPi _
  have hm : MeasurableSet V := (hX.prod hY).preimage split.measurable
  have hv : volume (frontier V)=0 := by
    apply measure_mono_null (hc.frontier_preimage_subset _)
    rw [hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,frontier_prod_eq]
    apply measure_union_null
    · rw [Measure.volume_eq_prod,Measure.prod_prod,hy,mul_zero]
    · rw [Measure.volume_eq_prod,Measure.prod_prod,hx,zero_mul]
  have hmass : volume.real V = volume.real X*volume.real Y := by
    change (volume (split ⁻¹' (X ×ˢ Y))).toReal=_
    rw [hp.measure_preimage (hX.prod hY).nullMeasurableSet,Measure.volume_eq_prod,
      Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  have hnull : (finiteTorusHaarProbabilityMeasure (L⊕J) : Measure _) (frontier V)=0 := by
    rwa [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (affine_phaseLaw w τ a h) hnull
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hh
  have hh' := (ENNReal.tendsto_toReal (measure_ne_top volume V)).comp hh
  rw [←hmass]
  apply hh'.congr
  intro N
  have heq (k : ℕ) : finiteClockPhasePoint w (t k) ∈ V ↔
      finiteClockPhasePoint f (t k) ∈ X ∧ finiteClockPhasePoint g (α*t k) ∈ Y := by
    change (_ ∈ X ∧ _ ∈ Y) ↔ _
    have he : (fun j : J => finiteClockPhasePoint w (t k) (Sum.inr j)) =
        finiteClockPhasePoint g (α*t k) := by
      funext j
      apply congrArg ((↑) : ℝ → UnitAddCircle)
      change t k*(α*g j)/(2*Real.pi)=α*t k*g j/(2*Real.pi)
      ring
    change (finiteClockPhasePoint f (t k) ∈ X ∧ (fun j => finiteClockPhasePoint w (t k) (Sum.inr j)) ∈ Y) ↔ _
    rw [he]
  change (integerClockPrefixLaw (fun k : ℕ => finiteClockPhasePoint w (t k)) N : Measure _).real V = _
  simp only [prefix_real _ hm N,heq]

#print axioms joint_free
#print axioms joint_test_frequency
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
