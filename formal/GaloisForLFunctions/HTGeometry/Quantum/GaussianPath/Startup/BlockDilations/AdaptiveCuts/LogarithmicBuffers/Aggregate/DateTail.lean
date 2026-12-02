import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.SingleDate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.Lengths

/-! # Affordable dates with logarithmically many independently priced weak seams -/

open Set Real Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

private theorem tiny_exp {K y : ℝ} (hK : 0<K) (hy : 8*log K≤y) :
    exp (-y)≤1/K^8 := by
  apply (exp_le_exp.mpr (neg_le_neg hy)).trans_eq
  rw [exp_neg,show (8:ℝ)*log K=(8:ℕ)*log K by norm_num,exp_nat_mul,exp_log hK,one_div]

/-- Uniformly in the date, the fit probability on the typical bulk event
is at most K⁻⁶ through a constant times K^(10/9)/(log K)^(19/9). -/
theorem gaussian_aggregate_date_tail :
    ∃ τ>0, ∃ a>0, ∃ δ∈Ioc (0:ℝ) 1, ∃ E : ℕ→Set PathPauliDisorder,
      (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ω∈E n) ∧
      ∀ᶠ n : ℕ in atTop, let K : ℝ := (n+2:ℕ)
        ∀ t∈Icc a (δ*aggregateSeamHorizon K),
          pathPauliDisorderLaw.real (((fun ω => fun l => pathPauliDisorderShell ω n l) ⁻¹'
            affordableDraw n ⌊τ*K⌋₊ (5/16) t) ∩ E n)≤1/K^6 := by
  obtain ⟨τ,hτ,a,ha,c,hc,η,hη,C,hC,U,V,E,_,hE,hp⟩ := gaussian_packet_date
  let f := gaussianDensityFloor
  have hf : 0<f := gaussianDensityFloor_pos
  obtain ⟨A,hA,hsize⟩ := aggregate_buffer_lengths hf hc U V
  let δ := min 1 (6*η/(C*A*(3*A)^(10/9:ℝ)))
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  refine ⟨τ,hτ,a,ha,δ,⟨hδ,min_le_left ..⟩,E,hE,?_⟩
  filter_upwards [hsize] with n hn
  intro K t ht
  let N := logBufferCandidates A (n+2)
  let r := (n+1)/(3*N)
  let q := K/(3*(N:ℝ))
  have hN : 0<N := Nat.succ_pos _
  have hK₂ : 2≤K := by dsimp only [K]; exact_mod_cast (by omega : 2≤n+2)
  have hK : 0<K := by linarith only [hK₂]
  have hNp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hl,hKN,hqA,hL,hqV,hcq,hrlog,_,hmax⟩ := hn
  have hq : 0≤q := div_nonneg hK.le (by positivity)
  have hH : 0≤aggregateSeamHorizon K := div_nonneg (rpow_pos_of_pos hK _).le (rpow_pos_of_pos hl _).le
  have htime := (aggregate_time_price hA hK hNp hl hq hC hη hKN hqA).2 t
    (ht.2.trans (mul_le_mul_of_nonneg_right (min_le_right 1 _) hH))
  have h := hp n N hN hL hqV hmax t ht.1 htime
  have h₁ := tiny_exp hK hcq
  have h₂ := tiny_exp hK hrlog
  apply h.trans ((add_le_add (add_le_add h₁ h₂) h₂).trans ?_)
  rw [show 1/K^8+1/K^8+1/K^8=3/K^8 by ring,div_le_div_iff₀ (pow_pos hK 8) (pow_pos hK 6)]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hK₂ 2)
    (pow_nonneg hK.le 6),pow_nonneg hK.le 6]

#print axioms gaussian_aggregate_date_tail
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
