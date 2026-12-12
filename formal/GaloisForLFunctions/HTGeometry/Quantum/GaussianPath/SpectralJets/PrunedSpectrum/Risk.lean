import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.ColumnGrowth
import Mathlib.Data.Int.Interval

/-! # Summable prices at height D^K -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
variable {K D L : ℕ}

def charges (K D : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(D^K:ℕ):ℤ) ((D^K:ℕ):ℤ)

theorem mem_charges {m : Fin D → ℤ} (hm : ∀ j, (m j).natAbs ≤ D^K) : m ∈ charges K D := by
  apply Fintype.mem_piFinset.mpr
  intro j
  rw [Finset.mem_Icc]
  have := hm j
  omega

theorem charge_count (hd : 3 ≤ D) : (charges K D).card ≤ D^((K+1)*D) := by
  rw [charges,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Int.card_Icc,pow_mul,pow_succ]
  apply Nat.pow_le_pow_left
  have h := Nat.mul_le_mul_left (D^K) hd
  have h1 := Nat.one_le_pow K D (by omega)
  omega

private theorem pay {x : ℝ} {n m : ℕ} (h : Cap D x n) (hd : 1 ≤ D) (hp : n+1 ≤ m) :
    x * ((D:ℝ)^m)⁻¹ ≤ (D:ℝ)⁻¹ := by
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) hD,one_mul]
  exact (h.mul (Cap.single (Nat.cast_nonneg D) le_rfl)).mono hd hp |>.2

theorem detector_risk (hD : 16 ≤ D) (hL : L ≤ D) :
    2*((D*(2*(1+2*L*D)):ℕ):ℝ)*((D:ℝ)^8)⁻¹ ≤ (D:ℝ)⁻¹ := by
  have h : 2*(D*(2*(1+2*L*D))) ≤ 16*D^3 := by
    have hh := Nat.mul_le_mul_right (D*D) hL
    have hd : D ≤ D^3 := Nat.le_self_pow (by norm_num) _
    linarith only [hh,hd]
  have h' := h.trans (Nat.mul_le_mul_right _ hD)
  have hb : Cap D (2*((D*(2*(1+2*L*D)):ℕ):ℝ)) 4 := by
    refine ⟨by positivity,?_⟩
    rw [show (4:ℕ) = 3+1 by rfl,pow_succ',←Nat.cast_pow,←Nat.cast_mul]
    exact_mod_cast h'
  exact pay hb (by omega) (by norm_num)

theorem strip_risk (hD : 16 ≤ D) (hK : 1 ≤ K) (hL : L ≤ D) :
    (modeStripPrice D L (charges K D).card:ℝ)*((D:ℝ)^(64*K*D))⁻¹ ≤ (D:ℝ)⁻¹ := by
  have hc : Cap D (charges K D).card ((K+1)*D) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast charge_count (K := K) (show 3 ≤ D by omega)⟩
  have hp := strip_price (n := 1) hD hL (Nat.one_le_pow _ _ (by omega))
  have he : modeStripPrice D L (charges K D).card =
      modeStripPrice D L 1 * (charges K D).card := by unfold modeStripPrice; ring
  rw [he,Nat.cast_mul]
  apply pay (hp.mul hc) (by omega)
  have hh : D ≤ K*D := Nat.le_mul_of_pos_left D hK
  linarith only [hh,hD]

def margin (K D : ℕ) := ((D:ℝ)^(1088*K^2*D))⁻¹

theorem margin_pos (K : ℕ) (hD : 1 ≤ D) : 0 < margin K D := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  unfold margin
  positivity

theorem margin_le (hD : 1 ≤ D) (hL : L ≤ K) :
    margin K D ≤ ((D:ℝ)^(1024*K^2*D))⁻¹ * ((D:ℝ)^(64*K*D))⁻¹^L := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  rw [margin,inv_pow,←mul_inv,←pow_mul,←pow_add]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by exact_mod_cast hD)
  linarith only [Nat.mul_le_mul_left (K*D) hL]

#print axioms strip_risk
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
