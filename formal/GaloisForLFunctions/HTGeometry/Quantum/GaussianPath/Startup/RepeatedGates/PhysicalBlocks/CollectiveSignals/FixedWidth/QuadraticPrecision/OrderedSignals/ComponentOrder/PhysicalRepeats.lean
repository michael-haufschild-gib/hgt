import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.ComponentOrder.GateExchange
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.Sampling.GuardedFamily

/-! # Extensive repeated calls at inverse-square-root time -/

open MeasureTheory Filter Set Real Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open Temporal Feedback
noncomputable section

/-- Uniformly at quarter error, once (K−1)t² exceeds a constant,
a circuit through two sweeps must spend a positive fraction of a sweep
on nonmerging calls. -/
theorem gaussian_extensive_short_repeats :
    ∃ b>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      ∀ t∈Ioc (0:ℝ) (1/1024), A≤N*t^2 → ∀ (C : TwoQubitCircuit (n+2)) (z : ℂ), ‖z‖=1 →
        (C.gateCount:ℝ)≤2*N →
        ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • C.eval.val‖≤1/4 →
        b*N<(redundant (circuitWord C):ℝ) := by
  classical
  obtain ⟨c,hc,hw⟩ := gaussian_guarded_family
  obtain ⟨B,hB⟩ := exists_nat_ge (16/c)
  have hBc := (div_le_iff₀ hc).mp hB
  have hBpos : 0<(B:ℝ) := (div_pos (by norm_num) hc).trans_le hB
  let W := (2:ℝ)^(B+1)
  have hW : 0<W := pow_pos (by norm_num) _
  let A := 640*W/c
  refine ⟨c/8,by positivity,A,div_pos (mul_pos (by norm_num) hW) hc,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with n hn
  intro N t ht htN C z hz hlen hfit
  obtain ⟨F,e,f,hcard,hadj,hdis,hcal⟩ := hn
  have h := component_gate_exchange e f hadj _ t ht C z hz hfit hdis hcal B
  rw [Fintype.card_coe] at h
  let r : ℝ := redundant (circuitWord C)
  change ((B:ℝ)*((F.card:ℝ)-2*r)-2*(C.gateCount:ℝ))*t^2≤B*W*(40*π) at h
  change c*N≤(F.card:ℝ) at hcard
  by_contra! hlow
  change r≤c/8*N at hlow
  have hN : 0≤N := Nat.cast_nonneg _
  have hprice : B*c/2*N≤(B:ℝ)*((F.card:ℝ)-2*r)-2*(C.gateCount:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hcard hBpos.le,
      mul_le_mul_of_nonneg_left hlow hBpos.le,mul_le_mul_of_nonneg_right hBc hN,hlen]
  have hlarge := (div_le_iff₀ hc).mp htN
  have hπ := mul_le_mul_of_nonneg_left pi_lt_four.le (show 0≤(B:ℝ)*W*40 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hprice (sq_nonneg t),mul_le_mul_of_nonneg_left hlarge hBpos.le,
    h,hπ,mul_pos hBpos hW]

#print axioms gaussian_extensive_short_repeats
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
