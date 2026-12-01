import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.GateCharge
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.ForestPacking.PhysicalDensity

/-! # Quadratic repeat density for the frozen Gaussian Pauli chain -/

open MeasureTheory Filter Set Real Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open Temporal Feedback
noncomputable section

/-- At error one quarter, the number of repeated calls plus one is at
least c(K−1)t² throughout the first time unit. The same frozen sample
and prefix threshold work for all times and all all-pairs circuits. -/
theorem gaussian_quadratic_repeats :
    ∃ c>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t∈Ioc (0:ℝ) 1,
      ∀ (C : TwoQubitCircuit (n+2)) (z : ℂ), ‖z‖=1 →
        ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • C.eval.val‖≤1/4 →
        c*((n+1:ℕ):ℝ)*t^2≤(redundant (circuitWord C):ℝ)+1 := by
  obtain ⟨a,ha,hfamily⟩ := gaussian_guarded_family
  obtain ⟨b,hb,hfourth⟩ := gaussian_fourth_power_repeats
  let c := min (a/2000) (b/1024^2)
  refine ⟨c,lt_min (by positivity) (by positivity),?_⟩
  filter_upwards [hfamily,hfourth] with ω hω hg
  filter_upwards [hω,hg] with n hn h₄
  intro t ht C z hz hfit
  let N : ℝ := (n+1:ℕ)
  have hN : 0≤N := Nat.cast_nonneg _
  by_cases hs : t≤1/1024
  · obtain ⟨F,e,f,hcard,hadj,hdis,hcal⟩ := hn
    have h := ordered_gate_charge e f hadj _ t ⟨ht.1,hs⟩ C z hz hfit hdis hcal
    rw [Fintype.card_coe] at h
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (a/2000) (b/1024^2)) (mul_nonneg hN (sq_nonneg t))
    change a*N≤(F.card:ℝ) at hcard
    change c*(N*t^2)≤_ at h₁
    linarith only [h,h₁,mul_le_mul_of_nonneg_right hcard (sq_nonneg t)]
  · have h := h₄ t ht C z hz hfit
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/1024) (le_of_not_ge hs) 2
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right (a/2000) (b/1024^2)) (mul_nonneg hN (sq_nonneg t))
    change c*(N*t^2)≤_ at h₁
    have h₂ := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hb.le hN) (sq_nonneg t))
    change b*N*t^4≤_ at h
    linarith only [h,h₁,h₂]

#print axioms gaussian_quadratic_repeats
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
