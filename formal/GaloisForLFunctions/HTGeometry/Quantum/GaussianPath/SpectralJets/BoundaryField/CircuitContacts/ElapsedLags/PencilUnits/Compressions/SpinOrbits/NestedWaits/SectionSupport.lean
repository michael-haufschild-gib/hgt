import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCouplings.Resampling

/-! # Events on null one-coordinate sections of product disorder -/

open Set Filter MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.PrefixCouplings
noncomputable section

/-- On a single product draw, events whose one-coordinate conditional masses
eventually vanish eventually fail. The coordinate may change with the index. -/
theorem eventually_avoid_null_sections {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : ℕ→I) (A : ℕ→Set (I→X))
    (hA : ∀ k, MeasurableSet (A k))
    (h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : I => μ), ∀ᶠ k : ℕ in atTop,
      ∀ᵐ y ∂μ, Function.update ω (i k) y∉A k) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : I => μ), ∀ᶠ k : ℕ in atTop, ω∉A k := by
  let p (k : ℕ) (ω : I→X) := μ {y | Function.update ω (i k) y∈A k}
  have hp (k : ℕ) : Measurable (p k) :=
    measurable_measure_prodMk_left ((hA k).preimage (resample_preserving μ (i k)).measurable)
  have hinv (k : ℕ) (ω : I→X) (y : X) : p k (Function.update ω (i k) y)=p k ω := by
    simp only [p,Function.update_idem]
  have hs (k : ℕ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : I => μ), p k ω=0 → ω∉A k := by
    let S := {ω | p k ω=0}ᶜ ∪ (A k)ᶜ
    have hS : MeasurableSet S := ((measurableSet_singleton 0).preimage (hp k)).compl.union (hA k).compl
    have hgood : ∀ᵐ ω ∂(Measure.infinitePi fun _ : I => μ), ω∈S := by
      apply ae_of_resampled_coordinate μ (i k) S hS
      exact .of_forall fun ω => by
        by_cases he : p k ω=0
        · exact (measure_eq_zero_iff_ae_notMem.mp he).mono fun y hy => Or.inr hy
        · exact .of_forall fun y => Or.inl fun hz => he ((hinv k ω y).symm.trans hz)
    exact hgood.mono fun ω hw hz => hw.resolve_left (fun hn => hn hz)
  filter_upwards [h,ae_all_iff.mpr hs] with ω hw hs'
  exact hw.mono fun k hk => hs' k (measure_eq_zero_iff_ae_notMem.mpr hk)

end
end GaloisForLFunctions.HTGeometry.PrefixCouplings
