import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Original

/-! # Forecasts from a partial record at the first scalar contact -/

open Set Filter MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets SpectralJets.IsospectralFrames SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
open ReturnExcursions.OriginalWait.PrecisionResponse PrecisionReturns SharpOccupation EmptyVisitFlux

private theorem forecast_graph {r : ℕ} {F : (Fin r → ℝ) → ℝ} (hF : Measurable F) :
    volume {p : ℝ × (Fin r → ℝ) | p.1 = F p.2} = 0 := by
  have hs : MeasurableSet {p : ℝ × (Fin r → ℝ) | p.1 = F p.2} :=
    measurableSet_eq_fun measurable_fst (hF.comp measurable_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  change (∫⁻ z : Fin r → ℝ, volume ({F z} : Set ℝ)) = 0
  simp

private theorem forecast_phase {r : ℕ} {G : ℝ × (Fin r → ℝ) → ℝ} (hG : Measurable G)
    (i : Fin (r+1)) :
    volume {p : ℝ × (Fin (r+1) → ℝ) | p.2 i = G (p.1,fun a => p.2 (i.succAbove a))} = 0 := by
  have hs : MeasurableSet {p : ℝ × (Fin (r+1) → ℝ) |
      p.2 i = G (p.1,fun a => p.2 (i.succAbove a))} := by
    apply measurableSet_eq_fun
    · fun_prop
    · apply hG.comp
      fun_prop
  rw [Measure.volume_eq_prod,Measure.measure_prod_null hs]
  refine .of_forall fun v => ?_
  have hm : Measurable fun z : Fin r → ℝ => G (v,z) := by fun_prop
  exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).quasiMeasurePreserving.preimage_null
    (forecast_graph hm)

private def phaseTests (G : (r : ℕ) → ℕ → ℝ × (Fin r → ℝ) → ℝ) :
    (r : ℕ) → Set (ℝ × (Fin r → ℝ))
  | 0 => ∅
  | r+1 => ⋃ n, ⋃ i : Fin (r+1),
    {p | p.2 i = G r n (p.1,fun a => p.2 (i.succAbove a))}

private theorem phaseTests_null {G : (r : ℕ) → ℕ → ℝ × (Fin r → ℝ) → ℝ}
    (hG : ∀ r n, Measurable (G r n)) (r : ℕ) : volume (phaseTests G r) = 0 := by
  cases r with
  | zero => exact measure_empty
  | succ r =>
    exact measure_iUnion_null fun n => measure_iUnion_null fun i => forecast_phase (hG r n) i

/-- At the first scalar visit after the original crossing, no countable
list of measurable functions of the selected free phases predicts the
absolute date. Nor can a list using the date and all but one free phase
predict the missing lift. This holds simultaneously over the free labels. -/
theorem original_return_forecasts
    (F : (k r : ℕ) → ℕ → (Fin r → ℝ) → ℝ)
    (G : (k r : ℕ) → ℕ → ℝ × (Fin r → ℝ) → ℝ)
    (hF : ∀ k r n, Measurable (F k r n)) (hG : ∀ k r n, Measurable (G k r n)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ = 9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ i j : Level k, ∃ n : ℤ, i ≠ j ∧ 0 < n ∧
          v * pivot k i j ω = 2*π*((n:ℝ)-physicalArc (1/10)) ∧
          (∀ r ≤ 2*K-2, ∀ (e : Fin r ↪ Outside i j) (z : Fin r → ℝ),
            (∀ a, angle k ω v (e a).val j = ↑(z a)) → ∀ b, v ≠ F k r b z) ∧
          ∀ r, r+1 ≤ 2*K-2 → ∀ (e : Fin (r+1) ↪ Outside i j) (z : Fin (r+1) → ℝ),
            (∀ a, angle k ω v (e a).val j = ↑(z a)) → ∀ b i,
              z i ≠ G k r b (v,fun a => z (i.succAbove a)) := by
  let N (k r : ℕ) := (⋃ n, {p : ℝ × (Fin r → ℝ) | p.1 = F k r n p.2}) ∪ phaseTests (G k) r
  have hN (k r) : volume (N k r) = 0 :=
    measure_union_null (measure_iUnion_null fun n => forecast_graph (hF k r n))
      (phaseTests_null (hG k) r)
  filter_upwards [original_return_lifts N hN] with ω hω
  filter_upwards [hω] with k hk
  intro K H P
  obtain ⟨σ,hσ,hl,hpre,i,j,n,hij,hn,he,ht⟩ := hk
  refine ⟨σ,hσ,hl,hpre,i,j,n,hij,hn,he,?_,?_⟩
  · intro r hr e z hz b hb
    exact ht r hr e z hz (.inl (mem_iUnion_of_mem b hb))
  · intro r hr e z hz b a ha
    apply ht (r+1) hr e z hz
    right
    rw [phaseTests]
    exact mem_iUnion_of_mem b (mem_iUnion_of_mem a ha)

#print axioms original_return_forecasts
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
