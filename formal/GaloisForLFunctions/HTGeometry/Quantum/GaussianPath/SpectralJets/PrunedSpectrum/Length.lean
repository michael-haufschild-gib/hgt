import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Risk

/-! # A record length with exponent proportional to K³2^K -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section

def window (K : ℕ) : ℝ := (2:ℝ)^(1100*K^3*2^K)

theorem window_pos (K : ℕ) : 0 < window K := by unfold window; positivity

theorem pay_fourier {K D n : ℕ} (hK : 20 ≤ K) (hd : D = 2^K)
    (hn : n ≤ (2*(204800*D)+1)^(D-1)) {T : ℝ} (ht : window K ≤ T) :
    2*(n:ℝ) ≤ T * (margin K D / 2) := by
  have hD : 409601 ≤ D := by
    rw [hd]
    exact (by norm_num : 409601 ≤ 2^20).trans (Nat.pow_le_pow_right (by norm_num) hK)
  have h₁ : 1 ≤ D := by omega
  have hn' : n ≤ D^(2*D) := by
    have h : 2*(204800*D)+1 ≤ D^2 := by
      have hh := Nat.mul_le_mul_left D hD
      linarith only [hh,hD]
    rw [pow_mul]
    exact (hn.trans (Nat.pow_le_pow_left h _)).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ h₁) (Nat.sub_le ..))
  have hcap : Cap D n (2*D) := ⟨Nat.cast_nonneg _,by exact_mod_cast hn'⟩
  have h₂ : Cap D 2 1 := Cap.single zero_le_two (by exact_mod_cast (show 2 ≤ D by omega))
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr h₁
  rw [←mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2),margin,←div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  apply le_trans _ ht
  rw [show window K = (D:ℝ)^(1100*K^2*D) by
    rw [window,hd,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    congr 1
    ring]
  have hscale := (Cap.single (Nat.cast_nonneg D) le_rfl).pow (1088*K^2*D)
  apply ((((h₂.mul hcap).mul h₂).mul hscale).mono h₁ ?_).2
  have hdk : D ≤ K^2*D := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
  linarith only [hdk,hD]

theorem density_price {n D : ℕ} (hD : 3 ≤ D) (hn : n ≤ 2^(D-2))
    {μ : ℝ} (hμ : μ ≤ (1/4:ℝ)^D) :
    ((n:ℝ)+2)*μ ≤ (1/2:ℝ)^D := by
  have he : n+2 ≤ 2^D := by
    have h2 : 2 ≤ 2^(D-2) := (by norm_num : 2 ≤ 2^1).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h : 2^D = 2^(D-2)*4 := by
      rw [show (4:ℕ) = 2^2 by norm_num,←pow_add,Nat.sub_add_cancel (by omega)]
    omega
  apply (mul_le_mul_of_nonneg_left hμ (by positivity)).trans
  have hh : (n:ℝ)+2 ≤ 2^D := by exact_mod_cast he
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1/4:ℝ)^D)).trans_eq
  rw [←mul_pow]
  norm_num

#print axioms pay_fourier
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
