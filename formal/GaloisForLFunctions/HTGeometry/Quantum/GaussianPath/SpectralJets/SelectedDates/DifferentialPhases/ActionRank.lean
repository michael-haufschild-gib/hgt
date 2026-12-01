import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.ValueFieldRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.GermConstants
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.GermPhases

/-! # Transcendence degree of analytic actions and their exponentials on a line -/

open Finset MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases
open GaloisForLFunctions.RHTower AlgebraicCurves
open private tangent exp_germ_derivative from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.GermPhases
noncomputable section

/-- A constant character of exponential solutions has constant additive
action, by the logarithmic derivative of its finite Laurent monomial. -/
private theorem character_constant {k L : Type} [Field k] [Field L] [Algebra k L]
    (δ : Derivation k L L) {n : ℕ} (x : Fin n → L) (y : Fin n → Lˣ)
    (dy : ∀ i, δ (y i : L) = (y i : L)*δ (x i)) (m : Fin n →₀ ℤ)
    (z : k) (hz : (AlgebraicTorusCharacter.character y m : L) = algebraMap k L z) :
    δ (∑ i, m i • x i) = 0 := by
  have h := derivation_log_finprod_zpow δ univ (fun i => (y i : L)) m
    (fun i _ => (y i).ne_zero)
  have he : (∏ i, (y i : L) ^ m i) = algebraMap k L z := by
    rw [AlgebraicTorusCharacter.character_apply_of_subset (Finset.subset_univ _) y] at hz
    simpa using hz
  rw [he,δ.map_algebraMap,smul_zero] at h
  simp only [dy,smul_eq_mul,inv_mul_cancel_left₀ (Units.ne_zero _)] at h
  simp only [map_sum,map_zsmul]
  simpa only [zsmul_eq_mul] using h.symm

/-- For n analytic actions independent modulo constants over the integers,
every field containing all the actions and their exponentials has at
least n+1 independent generators. The field need not contain derivatives. -/
theorem analytic_action_rank {n : ℕ} (j : Fin n) (f : Fin n → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (K : IntermediateField ℂ MeroGerm) :
    let x := fun i => ofMero (f i) (hf i).meromorphicAt
    let y := fun i => ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt
    (∀ m : Fin n → ℤ, (∃ c : ℂ, algebraMap ℂ MeroGerm c = ∑ i, m i • x i) → m = 0) →
    (∀ i, x i ∈ K) → (∀ i, y i ∈ K) → ((n+1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ K := by
  classical
  intro x y hind hx hy
  have hn (i) : y i ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := (ofMero_eq_zero_iff _ |>.mp h).exists
    exact Complex.exp_ne_zero _ hz
  let u (i) := Units.mk0 (y i) (hn i)
  have he (i) : tangent (y i) = y i * tangent (x i) :=
    (exp_germ_derivative (hf i)).trans (mul_comm ..)
  have hc (a : MeroGerm) (h : tangent a = 0) := complex_constant_of_meroDeriv_zero a h
  have hi := independent_value_defects tangent hc x u he (fun m hm => by
    obtain ⟨c,hc'⟩ := hm
    have hz := character_constant tangent x u he m c hc'
    have hall := hind m (hc _ hz)
    exact Finsupp.ext (fun i => congrFun hall i))
  have hj : tangent (x j) ≠ 0 := by
    intro hz
    obtain ⟨c,hc'⟩ := hc _ hz
    have hm := hind (Pi.single j 1) ⟨c,by simpa [Pi.single_apply] using hc'⟩
    have hbad := congrFun hm j
    simp at hbad
  exact value_field_rank K (fun i => ⟨x i,hx i⟩) (fun i => ⟨y i,hy i⟩) tangent he hn hi j hj

#print axioms analytic_action_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases
