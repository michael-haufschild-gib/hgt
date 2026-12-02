import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.PartialObservations.LateTables
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.FirstReturns

/-! # Incomplete forecasts of the physical first-return winding from all but one field -/

open MeasureTheory Filter Set Finset Real
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ReturnExcursions ReturnExcursions.SpectralShape PrescribedTimes ShortWindows SharpOccupation
open private fitted_angles from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.WindingDistance
open private visit_word from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.FirstReturns
noncomputable section

/-- At every site's actual first visit for every budget, each implementing
winding word differs from every exterior forecast on more than D/(2K¹⁷)
labels, even up to a freely chosen common winding offset. -/
theorem gaussian_first_return_partial_forecasts {a : ℝ} (ha : 1<a) (ha₂ : a<2)
    (f : (k : ℕ) → (v : Fin (k+3)) → Fin ⌊a^(k+3)⌋₊ →
      (Visible (n:=k+1) v→ℝ) → (Fin (k+3)→Bool) → ℤ)
    (hf : ∀ k v l, Measurable (f k v l)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      ∀ s : ℕ, (∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ ∃ w, windingFit u C.eval w (visitDate u s) (1/10)) ∧
        ∀ (C : TwoQubitCircuit K) w, windingFit u C.eval w (visitDate u s) (1/10) →
          ∀ (v : Fin K) (l : Fin ⌊a^K⌋₊) (r : ℤ), (2:ℝ)^K/(2*(K:ℝ)^17) <
            ((univ.filter fun i => w i-f k v l (visibleFields v u.ofLp) i≠r).card:ℝ) := by
  classical
  obtain ⟨τ,haτ,hτ⟩ := exists_between ha₂
  have hτ₀ := (zero_lt_one.trans ha).trans haτ
  let A := π*(1+physicalArc (1/10))
  have he := physicalArc_spec (by norm_num : (0:ℝ)<1/10)
    (show (1/10:ℝ)<sqrt 2 from (by norm_num : (1/10:ℝ)<1).trans_le (one_le_sqrt.mpr (by norm_num)))
  have hA : 0≤A := mul_nonneg pi_pos.le (by linarith only [he.1.1])
  let m (k : ℕ) (v : Fin (k+3)) (l : Fin ⌊a^(k+3)⌋₊) (x : Visible (n:=k+1) v→ℝ)
      (i : Fin (k+3)→Bool) := -(2*π)*(f k v l x i:ℝ)
  have hcast : Measurable (fun z : ℤ => (z:ℝ)) := measurable_of_countable _
  have hm k v l : Measurable (m k v l) := measurable_pi_lambda _ fun i =>
    measurable_const.mul (hcast.comp ((measurable_pi_apply i).comp (hf k v l)))
  filter_upwards [gaussian_late_tables ha haτ A hA m hm,date_before_crossing hτ₀ hτ] with ω htab hdate
  filter_upwards [htab,hdate] with k hk hcross
  intro K u s
  refine ⟨visit_word u s,?_⟩
  intro C w hw v l r
  obtain ⟨c,hc⟩ := fitted_angles u C.eval w hw
  have hd : τ^K≤visitDate u s := hcross.trans (le_add_of_nonneg_right
    (ElapsedWindow.first_wait_fit (k+1) (nearHilbertContinuousCircuitBudget K) s (prefixPoint k ω)).1)
  by_contra! hcount
  let S := univ.filter fun i => w i-f k v l (visibleFields v u.ofLp) i≠r
  obtain ⟨i,hi,hbad⟩ := hk v l _ (c-2*π*(r:ℝ)) hd S hcount
  have eq : w i-f k v l (visibleFields v u.ofLp) i=r := by
    by_contra hh
    exact hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have heq : (w i:ℝ)-(f k v l (visibleFields v u.ofLp) i:ℝ)=(r:ℝ) := by exact_mod_cast eq
  apply hbad.not_ge
  rw [show visitDate u s*energy u.ofLp i-m k v l (visibleFields v u.ofLp) i-(c-2*π*(r:ℝ))=
      visitDate u s*energy u.ofLp i+2*π*(w i:ℝ)-c by dsimp only [m]; rw [←heq]; ring]
  exact hc i

#print axioms gaussian_first_return_partial_forecasts
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
