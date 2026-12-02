import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Scales

/-! # The physical time scale at the summed squared energy of the weak seams -/

open Real Filter Topology
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- Time at which the total commutator price reaches one packet length. -/
def aggregateSeamHorizon (K : ℝ) := K^(10/9:ℝ)/(log K)^(19/9:ℝ)

/-- Logarithmically many buffers and price proportional to q N^(-1/9)
allow physical times of order K^(10/9)/(log K)^(19/9). -/
theorem aggregate_time_price {A K N q C η : ℝ}
    (hA : 0<A) (hK : 0<K) (hN : 0<N) (hl : 0<log K) (hq : 0≤q)
    (hC : 0<C) (hη : 0<η) (hKN : K≤(3*A*log K)*N) (hqK : q≤A*log K) :
    let δ := 6*η/(C*A*(3*A)^(10/9:ℝ))
    0<δ ∧ ∀ t≤δ*aggregateSeamHorizon K, t*(C*q/N^(1/9:ℝ))≤η*(6*N) := by
  intro δ
  have hd : 0<δ := by dsimp only [δ]; positivity
  let l := log K
  have hl' : 0<l := hl
  have hN' := rpow_pos_of_pos hN (1/9:ℝ)
  have hL := rpow_pos_of_pos hl' (19/9:ℝ)
  have h₁ : K^(10/9:ℝ)≤(3*A)^(10/9:ℝ)*l^(10/9:ℝ)*N^(10/9:ℝ) := by
    have hh := rpow_le_rpow hK.le hKN (by norm_num : 0≤(10/9:ℝ))
    rwa [mul_rpow (mul_nonneg (by positivity) hl.le) hN.le,
      mul_rpow (by positivity : 0≤3*A) hl.le] at hh
  have h₂ : l^(10/9:ℝ)*l=l^(19/9:ℝ) := by
    rw [←rpow_add_one hl'.ne']; norm_num
  have h₃ : N^(10/9:ℝ)=N^(1/9:ℝ)*N := by
    rw [←rpow_add_one hN.ne']; norm_num
  have hq' : 0≤aggregateSeamHorizon K := div_nonneg (rpow_pos_of_pos hK _).le hL.le
  refine ⟨hd,fun t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_right ht (div_nonneg (mul_nonneg hC.le hq) hN'.le)).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hqK hC.le) hN'.le) (mul_nonneg hd.le hq')).trans
  change δ*(K^(10/9:ℝ)/l^(19/9:ℝ))*(C*(A*l)/N^(1/9:ℝ))≤_
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₁ hL.le) hd.le) (by positivity : 0≤C*(A*l)/N^(1/9:ℝ))).trans_eq
  have hcost : δ*(C*A*(3*A)^(10/9:ℝ))=6*η := div_mul_cancel₀ _ (by positivity)
  calc
    _ = (δ*(C*A*(3*A)^(10/9:ℝ)))*(N^(10/9:ℝ)/N^(1/9:ℝ))*
        (l^(10/9:ℝ)*l/l^(19/9:ℝ)) := by ring
    _ = _ := by rw [hcost,h₂,h₃,div_self hL.ne',mul_one]; field_simp

end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
