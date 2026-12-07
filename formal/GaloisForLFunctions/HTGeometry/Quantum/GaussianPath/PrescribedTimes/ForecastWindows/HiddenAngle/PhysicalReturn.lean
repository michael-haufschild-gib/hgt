import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.FirstExcursion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.PhysicalSpeed.FirstTravel

/-! # First returns from the near-Hilbert crossing with only the mixing angle hidden -/

open Set Filter MeasureTheory Real
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
open LocalPatches LocalPatches.PhysicalSpeed
open private crossing_contact from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.ContactGraphs
noncomputable section

/-- This observable coupling bound is uniform in the hidden angle. -/
def couplingBound (n : ℕ) (p : PathPauliDisorder × PathPauliDisorder) : ℝ :=
  1+‖coefficients n p.1‖+‖coefficients n p.2‖

private theorem mixed_bound (n : ℕ) (p : PathPauliDisorder × PathPauliDisorder)
    (u : ℝ) (i : PrefixIndex n) : |coefficients n (mixedDisorder u p) i|≤couplingBound n p := by
  rw [coefficients_mixed]
  let A := coefficients n p.1
  let B := coefficients n p.2
  have hA : |cos u| *‖A‖≤‖A‖ := mul_le_of_le_one_left (norm_nonneg A) (abs_cos_le_one u)
  have hB : |sin u| *‖B‖≤‖B‖ := mul_le_of_le_one_left (norm_nonneg B) (abs_sin_le_one u)
  calc
    _ ≤ ‖reading u (A,B)‖ := norm_le_pi_norm _ i
    _ ≤ ‖cos u • A‖+‖sin u • B‖ := norm_add_le _ _
    _ ≤ 1+‖A‖+‖B‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]; linarith only [hA,hB]

private theorem full_wait_pos {n j s : ℕ} {x : PrefixIndex n→ℝ} (h : 0<crossingWait n j s x) :
    0<crossingWait n j j x := by
  obtain ⟨_,he,_⟩ := crossing_contact h
  by_contra! hbad
  obtain ⟨t,ht,hd⟩ := (crossingWait_le_iff n j j x 0).mp hbad
  rw [add_zero] at ht
  have ht' := le_antisymm ht.2 ht.1
  rw [ht',he] at hd
  norm_num at hd

/-- Given both frozen arrays, every sufficiently large prefix has a true
first crossing for almost every angle. All first returns through the full
crossing budget avoid any conditional null schedule. Through half that
budget they also clear one common angle-independent travel time. -/
theorem gaussian_hidden_angle_first_returns :
    ∀ᵐ p ∂disorderPairs, ∀ᶠ k : ℕ in atTop, ∀ S : Set ℝ, volume S=0 →
      ∀ᵐ u ∂(volume : Measure ℝ),
        let N := k+3
        let P := nearHilbertContinuousCircuitBudget N
        let x := coefficients (k+1) (mixedDisorder u p)
        let T := travelProduct N/couplingBound (k+1) p
        T<crossingOrigin (k+1) P (9/80) x ∧
          ∀ s≤P, 0<crossingWait (k+1) P s x ∧ crossingWait (k+1) P s x∉S ∧
            (s≤P/2 → T<crossingWait (k+1) P s x) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp gaussian_capped_first_passage
  have hgood := ae_all_iff.mpr fun k : ℕ => ae_all_iff.mpr fun hk : K≤k =>
    ae_angles_of_ae_disorder (hK k hk)
  filter_upwards [hgood,gaussian_frozen_positive_wait_law] with p hp hnull
  filter_upwards [eventually_ge_atTop K] with k hk
  intro S hS
  let N := k+3
  let P := nearHilbertContinuousCircuitBudget N
  let R := couplingBound (k+1) p
  have hR : 0<R := by dsimp [R,couplingBound]; positivity
  have hT : 0<travelProduct N/R := by dsimp [travelProduct,N,localCrossingWidth]; positivity
  have hall := ae_all_iff.mpr fun s : ℕ => hnull (k+1) P s S hS
  filter_upwards [hp k hk,hall] with u hu hu'
  let x := coefficients (k+1) (mixedDisorder u p)
  have h := hu R hR (mixed_bound (k+1) p u)
  change travelProduct N/R < min (crossingOrigin (k+1) P (9/80) x) (crossingWait (k+1) P (P/2) x) at h
  obtain ⟨hσ,hwait⟩ := lt_min_iff.mp h
  refine ⟨hσ,fun s hs => ?_⟩
  have hspos := (full_wait_pos (hT.trans hwait)).trans_le (crossingWait_antitone hs x)
  exact ⟨hspos,hu' s hspos,fun hb => hwait.trans_le (crossingWait_antitone hb x)⟩

#print axioms gaussian_hidden_angle_first_returns
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
