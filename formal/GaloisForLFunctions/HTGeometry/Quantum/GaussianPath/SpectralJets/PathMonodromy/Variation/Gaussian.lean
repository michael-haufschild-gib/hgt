import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Variation.Turns
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Gap

/-! # Uniform moving phase tests with the physical pivot gap retained -/

open Set Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets.IsospectralFrames SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
variable {r : ℕ}

theorem measurable_pivot (k : ℕ) (i j : Level k) :
    Measurable (pivot k i j) := by
  have h := (continuous_sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3))).measurable.comp
    (prefix_density k).measurable
  exact ((measurable_pi_apply i).comp h).sub ((measurable_pi_apply j).comp h)

theorem measurable_projections (k : ℕ) (i j : Level k) (m : Fin r → Outside i j → ℝ) :
    Measurable (projections k i j m) := by
  have h := (gapFrequency_measurable k i j).comp (prefix_density k).measurable
  exact measurable_pi_lambda _ fun t => Finset.measurable_fun_sum _ fun l _ =>
    ((measurable_pi_apply l).comp h).const_mul (m t l)

theorem observations_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {v : Ω → Fin r → ℝ} (hg : Measurable g) (hv : Measurable v)
    (hac : μ.map (fun ω => (g ω,v ω)) ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ S : Set (ℝ × UnitAddTorus (Fin r)), MeasurableSet S →
      |μ.real {ω | (g ω,turns t (v ω)) ∈ S} - ((μ.map g).prod (torusLaw r)).real S| ≤ ε := by
  filter_upwards [all_tests_at_turns hac hε] with t ht S hs
  have h := ht S hs
  have hm : MeasurableSet {x : ℝ × (Fin r → ℝ) | (x.1,turns t x.2) ∈ S} :=
    (measurable_fst.prodMk ((turns_measurable t).comp measurable_snd)) hs
  rw [map_measureReal_apply (hg.prodMk hv) hm,Measure.fst,
    Measure.map_map measurable_fst (hg.prodMk hv)] at h
  exact h

/-- Keep the actual gap and read a family of independent real projections
at one common winding. Even after fixed reweighting, all Borel tests
converge uniformly to the product law. -/
theorem gaussian_pivot_tests (k : ℕ) (i j : Level k) (hij : i ≠ j) (hr : r ≤ 2*(k+3)-2)
    (m : Fin r → Outside i j → ℝ) (hm : ∀ u, (∀ l, combine m u l = 0) → u = 0)
    {μ : Measure PathPauliDisorder} [IsFiniteMeasure μ] (hμ : μ ≪ pathPauliDisorderLaw)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ S : Set (ℝ × UnitAddTorus (Fin r)), MeasurableSet S →
      |μ.real {ω | (pivot k i j ω,turns t (projections k i j m ω)) ∈ S} -
        ((μ.map (pivot k i j)).prod (torusLaw r)).real S| ≤ ε := by
  have hg := measurable_pivot k i j
  have hv := measurable_projections k i j m
  exact observations_limit hg hv ((hμ.map (hg.prodMk hv)).trans
    (pivot_projection_density k i j hij hr m hm)) hε

/-- Uniform tests of any list of distinct off-pair phases at angular
gap 2πt, including any prescribed closing angle and integer winding. -/
theorem gaussian_pair_turns (k : ℕ) (i j : Level k) (hij : i ≠ j)
    (hr : r ≤ 2*(k+3)-2) (e : Fin r ↪ Outside i j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ S : Set (ℝ × UnitAddTorus (Fin r)), MeasurableSet S →
      |pathPauliDisorderLaw.real {ω | (pivot k i j ω,
        turns t (fun l => gapFrequency k i j (sample k ω) (e l))) ∈ S} -
        ((pathPauliDisorderLaw.map (pivot k i j)).prod (torusLaw r)).real S| ≤ ε := by
  let m := fun t l => if e t = l then (1:ℝ) else 0
  have hm (u : Fin r → ℝ) (h : ∀ l, combine m u l = 0) : u = 0 := by
    funext t
    simpa [combine,m,e.injective.eq_iff,mul_ite] using h (e t)
  have he : projections k i j m = fun ω t => gapFrequency k i j (sample k ω) (e t) := by
    funext ω t
    simp [projections,m,ite_mul]
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have h := gaussian_pivot_tests k i j hij hr m hm
    (μ := pathPauliDisorderLaw) (fun _ h => h) hε
  rwa [he] at h

#print axioms gaussian_pair_turns
#print axioms gaussian_pivot_tests
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
