import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.WindingDistance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.Forecasts.ExponentialScale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ElapsedWindow.Reflection

/-! # Winding changes at the two independently recomputed physical first visits -/

open MeasureTheory Filter Finset Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open PrescribedTimes ShortWindows ReturnExcursions ReturnExcursions.SpectralShape SharpOccupation
noncomputable section

/-- First affordable date measured from this generator's own robust crossing. -/
def visitDate {n : ℕ} (u : PathShell n) (s : ℕ) : ℝ :=
  let x := fun i => u (pathCoeffEquiv n i)
  let P := nearHilbertContinuousCircuitBudget (n+2)
  crossingOrigin n P (9/80) x+crossingWait n P s x

private theorem visit_word {n : ℕ} (u : PathShell n) (s : ℕ) :
    ∃ C : TwoQubitCircuit (n+2), C.gateCount ≤ s ∧ ∃ m, windingFit u C.eval m (visitDate u s) (1/10) := by
  let x := fun i => u (pathCoeffEquiv n i)
  have h := (ElapsedWindow.first_wait_fit n (nearHilbertContinuousCircuitBudget (n+2)) s x).2
  obtain ⟨p,hp,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
  have he : (1/10:ℝ)∈Ioo 0 (sqrt 2) := ⟨by norm_num,(by norm_num : (1/10:ℝ)<1).trans_le (one_le_sqrt.mpr (by norm_num))⟩
  refine ⟨C,hC,(laboratory_iff_winding u C.eval _ he).mp ⟨p,hp,?_⟩⟩
  rwa [show numberedGenerator n x=pathHamiltonian u from numberedGenerator_shell _] at hfit

/-- Every first affordable date resolves a field displacement of size a⁻ᴷ
against any fixed multiple of K¹⁷. -/
theorem original_date_resolves {a : ℝ} (ha : 1<a) (ha₂ : a<2) (B : ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      ∀ (s : ℕ) (d : ℝ), 1/a^K≤|d| →
        B*(K:ℝ)^17 < |d*visitDate (pathPauliDisorderShell ω (k+1)) s| := by
  obtain ⟨b,hb,hb₂⟩ := exists_between ha₂
  have ha₀ := zero_lt_one.trans ha
  have hq : 1<b/a := (one_lt_div ha₀).mpr hb
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 17 hq).const_mul B
  have hs := hlim.eventually_lt_const (by simp : B*0<1)
  filter_upwards [date_before_crossing (ha₀.trans hb) hb₂] with ω hc
  filter_upwards [hc,(tendsto_add_atTop_nat 3).eventually hs] with k hcross hscale
  intro K s d hd
  let u := pathPauliDisorderShell ω (k+1)
  have ht : b^K≤visitDate u s := hcross.trans (le_add_of_nonneg_right
    (ElapsedWindow.first_wait_fit (k+1) (nearHilbertContinuousCircuitBudget K) s (prefixPoint k ω)).1)
  have hp := pow_pos (ha₀.trans hb) K
  change B*((K:ℝ)^17/(b/a)^K)<1 at hscale
  rw [←mul_div_assoc,div_lt_one (pow_pos (div_pos (ha₀.trans hb) ha₀) K),div_pow] at hscale
  have hfrac : b^K/a^K=(1/a^K)*b^K := by ring
  rw [hfrac] at hscale
  rw [abs_mul,abs_of_pos (hp.trans_le ht)]
  exact hscale.trans_le (mul_le_mul hd ht hp.le (abs_nonneg _))

/-- For every base below two, every single-site field displacement between
a⁻ᴷ and K⁻¹⁶ forces more than D/K¹⁷ relative winding changes at the actual
first visits. The original and displaced budgets can be chosen independently. -/
theorem gaussian_first_return_winding_changes {a : ℝ} (ha : 1<a) (ha₂ : a<2) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := (2:ℝ)^K
      let u := pathPauliDisorderShell ω (k+1)
      ∀ (v : Fin K) (d : ℝ), 1/a^K≤|d| → |d|≤1/(K:ℝ)^16 →
        let u' := WithLp.toLp 2 (shift u.ofLp (.inl (v,2)) d)
        ∀ s s' : ℕ,
          (∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ ∃ m, windingFit u C.eval m (visitDate u s) (1/10)) ∧
          (∃ C' : TwoQubitCircuit K, C'.gateCount ≤ s' ∧ ∃ m', windingFit u' C'.eval m' (visitDate u' s') (1/10)) ∧
          ∀ (C C' : TwoQubitCircuit K) (m m' : (Fin K→Bool)→ℤ),
            windingFit u C.eval m (visitDate u s) (1/10) →
            windingFit u' C'.eval m' (visitDate u' s') (1/10) →
            ∀ r : ℤ, D/(K:ℝ)^17 < ((univ.filter fun j => m' j-m j≠r).card:ℝ) := by
  let B := 8*(4*(π*(1+physicalArc (1/10)))+1)
  filter_upwards [gaussian_winding_at_any_displaced_date,original_date_resolves ha ha₂ B] with ω hω hc
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hω,hc] with k hn hscale
  intro K D u v d hd hds u' s s'
  refine ⟨visit_word u s,visit_word u' s',?_⟩
  intro C C' m m' hm hm'
  exact hn v d (abs_pos.mp ((one_div_pos.mpr (pow_pos (zero_lt_one.trans ha) K)).trans_le hd)) hds
    (visitDate u s) (visitDate u' s') C C' m m' hm hm' (hscale s d hd)

#print axioms gaussian_first_return_winding_changes
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
