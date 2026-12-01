import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.PrecisionProfile.SweepError

/-! # An inverse-square-root residence window for small bond deficits -/

open Real MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.WeakBondDeficit
noncomputable section

/-- Missing O(K^(11/20)) bonds still allows a fixed inverse-square-root
time interval at any prescribed error. Set the pruning radius by
K h²⁰ = M, so the omitted bond mass has order √K. -/
theorem gaussian_small_deficit_window {Q ε : ℝ} (hQ : 0<Q) (hε : 0<ε) :
    ∃ l>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      ∀ d : ℕ, (d:ℝ)^20≤Q*K^11 → ∀ t : ℝ, K*t^2≤l →
        HasProjectiveCircuitApproximation (n+2) ε (n+1-d)
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) := by
  obtain ⟨γ,hγ,R,hR,A,hA,B,hB,hw⟩ := gaussian_sweep_error
  let M := max 1 (max R Q)
  have hM₁ : 1≤M := le_max_left ..
  have hM : 0<M := hQ.trans_le ((le_max_right R Q).trans (le_max_right ..))
  have hMQ : Q≤M^9 := ((le_max_right R Q).trans (le_max_right 1 _)).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hM₁ (by decide : 1≤9))
  let l := min ((ε/(2*A))^2/M) (ε/(2*B))
  have ha := div_pos hε (show 0<2*A by positivity)
  have hl : 0<l := lt_min (div_pos (sq_pos_of_pos ha) hM) (div_pos hε (by positivity))
  obtain ⟨k,hk⟩ := exists_nat_ge (M/γ^20)
  refine ⟨l,hl,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω,eventually_ge_atTop k] with n hn hnk
  intro K d hd t ht
  have hK : 0<K := Nat.cast_pos.mpr (Nat.succ_pos _)
  let h := (M/K)^(1/20:ℝ)
  have hpos : 0<h := rpow_pos_of_pos (div_pos hM hK) _
  have h20 : h^20=M/K := by
    dsimp only [h]
    rw [←rpow_natCast,←rpow_mul (div_pos hM hK).le]
    norm_num
  have heq : K*h^20=M := (mul_comm ..).trans ((eq_div_iff hK.ne').mp h20)
  have hsmall : h≤γ := by
    have hbound := (div_le_iff₀ (pow_pos hγ 20)).mp (hk.trans (Nat.cast_le.mpr (show k≤n+2 by omega)))
    have hpow := (div_le_iff₀ hK).mpr (hbound.trans_eq (mul_comm ..))
    by_contra! hbad
    exact hpow.not_gt (h20 ▸ pow_lt_pow_left₀ hbad hγ.le (by decide : 20≠0))
  have hcover : (d:ℝ)≤K*h^9 := by
    have hpaid : (K*h^9)^20=M^9*K^11 := by rw [←heq]; ring
    have hh := hd.trans ((mul_le_mul_of_nonneg_right hMQ (pow_nonneg hK.le _)).trans_eq hpaid.symm)
    by_contra! hbad
    exact hh.not_gt (pow_lt_pow_left₀ hbad (mul_nonneg hK.le (pow_nonneg hpos.le _)) (by decide : 20≠0))
  obtain ⟨z,hz,C,hC,hfit⟩ := hn h hpos hsmall (heq ▸ (le_max_left R Q).trans (le_max_right 1 _)) d hcover t
  refine ⟨z,hz,C,hC,hfit.trans ?_⟩
  have hphase : (|t| * (K*h^10))^2=(K*t^2)*M := by rw [←heq,mul_pow,sq_abs]; ring
  have hv := (le_div_iff₀ hM).mp (ht.trans (min_le_left ..))
  have hmass : |t| * (K*h^10)≤ε/(2*A) := by
    by_contra! hbad
    exact hv.not_gt (hphase ▸ pow_lt_pow_left₀ hbad ha.le (by decide : 2≠0))
  have hcost := (le_div_iff₀ (show 0<2*A by positivity)).mp hmass
  have hquad := (le_div_iff₀ (show 0<2*B by positivity)).mp (ht.trans (min_le_right ..))
  change A * |t| * (K*h^10)+B*K*t^2≤ε
  linarith only [hcost,hquad]

#print axioms gaussian_small_deficit_window
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.WeakBondDeficit
