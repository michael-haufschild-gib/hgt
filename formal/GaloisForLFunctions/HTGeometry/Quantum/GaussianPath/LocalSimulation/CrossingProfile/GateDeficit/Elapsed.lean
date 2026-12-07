import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingProfile.Slack

/-! # First-return lower bounds from the size of the gate deficit -/

open Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.LocalPatches.CrossingProfile
open PrescribedTimes ShortWindows
noncomputable section

/-- Every binary simulation scale gives a lower bound on the actual elapsed
first wait. Choosing the scale from the number of spare gates retains the
square-root logarithmic overhead even for deficits polynomial in K. -/
theorem gaussian_original_wait_gate_deficit :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let P := nearHilbertContinuousCircuitBudget K
      ∀ s ≤ P, let B := P-s
        let Δ := crossingWait (k+1) P s (prefixPoint k ω)
        (∀ d : ℕ, min ((2:ℝ)^d) ((B:ℝ)/2^(5*d.sqrt+17)) < (K:ℝ)*(1+Δ)) ∧
          (B:ℝ)/((K:ℝ)*2^(5*(Nat.log 2 B).sqrt+17))-1 < Δ := by
  filter_upwards [gaussian_crossing_budget_profile] with ω hw
  filter_upwards [hw] with k hk
  intro K P s hs B Δ
  let x := prefixPoint k ω
  let σ := crossingOrigin (k+1) P (9/80) x
  have hK : 0<(K:ℝ) := by dsimp only [K]; positivity
  obtain ⟨v,hv,hfit⟩ := (crossingWait_le_iff (k+1) P s x Δ).mp le_rfl
  change σ≤v ∧ v≤σ+Δ at hv
  have hvol : (K:ℝ)*(1+|v-σ|) ≤ (K:ℝ)*(1+Δ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [hv.2]
  have hprotect (d : ℕ) : min ((2:ℝ)^d) ((B:ℝ)/2^(5*d.sqrt+17)) < (K:ℝ)*(1+Δ) := by
    by_contra! h
    have hh := le_min_iff.mp (hvol.trans h)
    obtain ⟨j,hj,_,hfar⟩ := hk (v-σ) d hh.1
    have hjB : j ≤ B := by
      exact_mod_cast hj.trans ((le_div_iff₀ (by positivity)).mp hh.2)
    have hno := hfar s (by dsimp only [B] at hjB; omega)
    change 1/10 < pathGateDistance (k+1) s x (σ+(v-σ)) at hno
    rw [add_sub_cancel] at hno
    exact hno.not_ge hfit
  refine ⟨hprotect,?_⟩
  let d := Nat.log 2 B
  let F := (2:ℝ)^(5*d.sqrt+17)
  have hF : 0<F := by dsimp only [F]; positivity
  have hF2 : (2:ℝ)≤F := (by norm_num : (2:ℝ)≤2^1).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb : (B:ℝ) ≤ (2:ℝ)^d*2 := by
    have h := (Nat.lt_pow_succ_log_self (b:=2) (by decide) B).le
    rw [pow_succ] at h
    exact_mod_cast h
  have hres : (B:ℝ)/F ≤ (2:ℝ)^d := (div_le_iff₀ hF).mpr
    (hb.trans (mul_le_mul_of_nonneg_left hF2 (by positivity)))
  have h := hprotect d
  rw [min_eq_right hres] at h
  have hpaid := (div_lt_iff₀ hF).mp h
  change (B:ℝ)/((K:ℝ)*F)-1 < Δ
  have hratio : (B:ℝ)/((K:ℝ)*F) < 1+Δ := (div_lt_iff₀ (mul_pos hK hF)).mpr
    (hpaid.trans_eq (by ring))
  linarith only [hratio]

/-- The first wait times K, with one time unit added, dominates every fixed
power below one of the gate deficit. The threshold depends only on the
power, simultaneously at every budget on the same prefix. -/
theorem gaussian_original_wait_deficit_powers :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let P := nearHilbertContinuousCircuitBudget K
      ∀ s ≤ P, let B := P-s
        let Δ := crossingWait (k+1) P s (prefixPoint k ω)
        ∀ q : ℕ, 2^((22*(q+1))^2) ≤ B → (B:ℝ)^q < ((K:ℝ)*(1+Δ))^(q+1) := by
  filter_upwards [gaussian_original_wait_gate_deficit] with ω hw
  filter_upwards [hw] with k hk
  intro K P s hs B Δ q hbig
  let d := Nat.log 2 B
  let r := d.sqrt
  let F := (2:ℝ)^(5*r+17)
  have hB : 0<B := (Nat.two_pow_pos _).trans_le hbig
  have hr : 22*(q+1) ≤ r := Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide) hbig)
  have he : (5*r+17)*(q+1) ≤ d := calc
    _ ≤ (22*r)*(q+1) := Nat.mul_le_mul_right _ (by omega)
    _ = (22*(q+1))*r := by ring
    _ ≤ r*r := Nat.mul_le_mul_right _ hr
    _ ≤ d := Nat.sqrt_le d
  have hF : 0<F := by dsimp only [F]; positivity
  have hcost : F^(q+1) ≤ (B:ℝ) := by
    dsimp only [F]
    rw [←pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) he).trans (Nat.pow_log_le_self 2 hB.ne')
  have hK : 0<(K:ℝ) := by dsimp only [K]; positivity
  have htime := (hk s hs).2
  change (B:ℝ)/((K:ℝ)*F)-1 < Δ at htime
  have hpay := (div_lt_iff₀ (mul_pos hK hF)).mp
    (show (B:ℝ)/((K:ℝ)*F)<1+Δ by linarith only [htime])
  have h := pow_lt_pow_left₀ (hpay.trans_eq (show (1+Δ)*((K:ℝ)*F)=((K:ℝ)*(1+Δ))*F by ring))
    (Nat.cast_nonneg B) (Nat.succ_ne_zero q)
  rw [mul_pow] at h
  by_contra! hno
  apply h.not_ge
  rw [pow_succ (B:ℝ) q]
  exact mul_le_mul hno hcost (pow_nonneg hF.le _) (pow_nonneg (Nat.cast_nonneg _) _)

#print axioms gaussian_original_wait_gate_deficit
#print axioms gaussian_original_wait_deficit_powers
end
end GaloisForLFunctions.HTGeometry.LocalPatches.CrossingProfile
