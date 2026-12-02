import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.CountRate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PhysicalTransfer

/-! # Date tails in terms of the energy on the selected weakest bonds -/

open Real MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- For a buffer of length M and q=K/M buffers, the affordable mass
is exponentially small in q while the time times the seam price
per buffer is at most a constant times M/q. -/
theorem weak_seam_packet_rate {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    ∃ τ>0, ∃ c>0, ∃ t₀>0, ∃ η>0, ∃ U V : ℝ, ∀ (n N : ℕ) (hN : 0<N),
      let K : ℝ := (n+2:ℕ)
      let M := 3*N
      let L := 2*M
      let q := K/M
      let μ := Measure.pi fun _ : PathLabel n => gaussianReal 0 1
      U≤(L:ℝ) → V≤q → ∀ {w R t : ℝ}, 0≤w → 0≤R → t₀≤t → t*q*w*R≤η*L →
        μ.real (affordableDraw n ⌊τ*K⌋₊ (5/16) t ∩ adaptiveDraw hN (u*K) (v*K) w R)≤exp (-c*q) := by
  obtain ⟨τ,hτ,c,hc,t₀,ht₀,η,hη,U,V,hrate⟩ := packet_rate_of_boundary_price hu hv
  refine ⟨τ,hτ,c,hc,t₀,ht₀,η/(84*9),div_pos hη (by norm_num),U,V,?_⟩
  intro n N hN K M L q μ hL hq w R t hw hR ht htime
  let r₀ := (n+1)/M
  let price := (84:ℝ)*((9*r₀:ℕ):ℝ)*w*R
  have hM : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hN)
  have hr : (r₀:ℝ)≤q := Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : n+1≤n+2)) hM.le)
  have ht' := ht₀.trans_le ht
  have hcap : t*price≤η*(L:ℝ) := by
    calc
      _ = (t*r₀*w*R)*(84*9) := by dsimp only [price]; push_cast; ring
      _ ≤ (t*q*w*R)*(84*9) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr ht'.le) hw) hR) (by norm_num)
      _ ≤ (η/(84*9)*L)*(84*9) := mul_le_mul_of_nonneg_right htime (by norm_num)
      _ = _ := by ring
  apply hrate n N hN hL hq ht hcap
  intro r g a m C ha hm hC hcross htest hfield
  exact physical_weak_seam_mass (n:=n) hN r _ g ht'.le ha hw hR (5/16) (u*K) (v*K)
    hm hC hcross htest hfield

#print axioms weak_seam_packet_rate
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
