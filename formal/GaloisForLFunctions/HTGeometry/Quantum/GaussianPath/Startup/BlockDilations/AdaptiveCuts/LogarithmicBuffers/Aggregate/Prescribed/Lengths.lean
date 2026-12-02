import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.GaussianPrices
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.LengthScales

/-! # Packet length at fixed confidence -/

open Filter Real Topology
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- A fixed target count Q permits candidate packets of length proportional
to the whole chain. Their largest Gaussian box eventually fits below one. -/
theorem fixed_packet_lengths {Q f : ℝ} (hQ : 2≤Q) (hf : 0<f) (U : ℝ) :
    ∀ᶠ n : ℕ in atTop, let K : ℝ := (n+2:ℕ)
      ∃ N : ℕ, 0<N ∧ let q := K/(3*(N:ℝ))
        let r := (n+1)/(3*N)
        K≤(3*Q)*N ∧ Q/2≤q ∧ q≤Q ∧ Q/2-1≤(r:ℝ) ∧ U≤6*(N:ℝ) ∧
          typicalBox f N * sqrt (sqrt (r:ℝ))≤1 := by
  have hQp : 0<Q := lt_of_lt_of_le (by norm_num) hQ
  have hden : 0<3*Q := by positivity
  let X := max 1 (max U ((Q/f)^9))
  have ht : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  filter_upwards [ht.eventually (eventually_ge_atTop (X*(3*Q)))] with n hn
  intro K
  let x := K/(3*Q)
  have hx : X≤x := (le_div_iff₀ hden).mpr hn
  have hx₁ : 1≤x := (le_max_left ..).trans hx
  let N := ⌊x⌋₊+1
  have hN : 0<N := Nat.succ_pos _
  have hNp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have h₁ : x≤(N:ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have h₂ : (N:ℝ)≤2*x := by
    dsimp only [N]; rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hx₁),hx₁]
  have hKN := (div_le_iff₀ hden).mp h₁
  have hq₀ : Q/2≤K/(3*(N:ℝ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hNp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hden.le,
      show x*(3*Q)=K from div_mul_cancel₀ _ hden.ne']
  have hq₁ : K/(3*(N:ℝ))≤Q := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hNp)).mpr
    linarith only [hKN,show (N:ℝ)*(3*Q)=Q*(3*N) by ring]
  let r := (n+1)/(3*N)
  have hr₀ := (packet_number (n:=n) (Nat.mul_pos (by decide : 0<3) hN)).1
  change K/((3*N:ℕ):ℝ)≤((r+1:ℕ):ℝ) at hr₀
  push_cast at hr₀
  have hr₁ : (r:ℝ)≤Q := by
    apply le_trans Nat.cast_div_le
    apply le_trans _ hq₁
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : n+1≤n+2)) (by positivity)
  have hroot := sqrt_le_self_iff.mpr (Or.inr (show 1≤Q by linarith only [hQ]))
  have hs := (sqrt_le_sqrt (sqrt_le_sqrt hr₁)).trans ((sqrt_le_sqrt hroot).trans hroot)
  have hpow : (Q/f)^9≤(seamWeight N^2)^9 := by
    rw [←pow_mul,show (2:ℕ)*9=18 by decide,seamWeight_pow]
    exact (le_max_right ..).trans ((le_max_right ..).trans (hx.trans h₁))
  have hbox := (pow_le_pow_iff_left₀ (div_nonneg hQp.le hf.le) (sq_nonneg _)
    (by decide : 9≠0)).mp hpow
  refine ⟨N,hN,by simpa only [mul_comm (3*Q)] using hKN,hq₀,hq₁,
    by linarith only [hq₀,hr₀],?_,?_⟩
  · have hU : U≤(N:ℝ) := (le_max_left ..).trans ((le_max_right ..).trans (hx.trans h₁))
    linarith only [hU,hNp]
  · change 1/(f*seamWeight N^2)*sqrt (sqrt (r:ℝ))≤1
    rw [one_div,←div_eq_inv_mul,div_le_one (mul_pos hf (sq_pos_of_pos (seamWeight_pos hN)))]
    exact hs.trans (by simpa only [mul_comm f] using (div_le_iff₀ hf).mp hbox)

/-- At fixed packet count the boundary price allows a constant multiple
of the full power K^(10/9), with the constant depending on the count. -/
theorem fixed_packet_time {K N Q q C η : ℝ} (hK : 0<K) (hN : 0<N) (hQ : 0<Q) (hq : 0≤q)
    (hC : 0<C) (hη : 0<η) (hKN : K≤3*Q*N) (hqQ : q≤Q) :
    let δ := 6*η/(C*Q*(3*Q)^(10/9:ℝ))
    ∀ t≤δ*K^(10/9:ℝ), t*(C*q/N^(1/9:ℝ))≤η*(6*N) := by
  intro δ t ht
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hN' := rpow_pos_of_pos hN (1/9:ℝ)
  have hk := rpow_le_rpow hK.le hKN (by norm_num : 0≤(10/9:ℝ))
  rw [mul_rpow (by positivity : 0≤3*Q) hN.le] at hk
  have hn : N^(10/9:ℝ)=N^(1/9:ℝ)*N := by rw [←rpow_add_one hN.ne']; norm_num
  have hcost : δ*(C*Q*(3*Q)^(10/9:ℝ))=6*η := div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_of_nonneg_right ht (div_nonneg (mul_nonneg hC.le hq) hN'.le)).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hk hδ.le) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hqQ hC.le) hN'.le) (by positivity) (by positivity)).trans_eq
  rw [hn]
  calc
    _ = δ*(C*Q*(3*Q)^(10/9:ℝ))*N := by field_simp
    _ = _ := by rw [hcost]; ring

end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
