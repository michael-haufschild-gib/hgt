import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.RampCeiling.BlockCircuits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.FixedDateCeiling

/-!
# The complexity ramp is at most nearly linear at every date

Almost surely every coupling of a long chain of K sites is at most
M = 3√(log K). Put Λ = log(K(t+1)/ε), s = √Λ, marks every w = ⌈3s⌉+10 sites
and r = ⌈18Mt e^w⌉+1 time steps. Each step has 18M t/r ≤ e^(-w), so the
sliced three-layer circuit has error at most

  r · 4K e^(-w²) ≤ 4(18M+2) K(t+1) e^(w-w²) = ε · 4(18M+2) e^(Λ+w-w²) ≤ ε,

and r · 3((n+1)/w+2) · packetCost(4w+3) ≤ K(t+1) e^(25s+105) gates.
Hence C_ε(U_t) ≤ K(t+1) exp(25 √(log(K(t+1)/ε)) + 105) at every date t ≥ 0
and error ε ∈ (0,1]: the ramp has slope at most K^(1+o(1)) at all
polynomial dates, and at most K e^(O(√K)) up to exponential dates.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RampCeiling
open NonFolding UntouchedSites ShallowTargets DiagonalSynthesis Subregister
noncomputable section

theorem approx_mono {N : ℕ} {ε ε' : ℝ} {P Q : ℕ}
    {U : Matrix (FiniteQubitConfiguration (Fin N)) (FiniteQubitConfiguration (Fin N)) ℂ}
    (h : HasProjectiveCircuitApproximation N ε P U) (hε : ε ≤ ε') (hP : P ≤ Q) :
    HasProjectiveCircuitApproximation N ε' Q U := by
  obtain ⟨z,hz,C,hC,h⟩ := h
  exact ⟨z,hz,C,hC.trans hP,h.trans hε⟩

/-- Exact circuits on 4w+3 wires cost at most 59392 e^(7w) gates. -/
theorem packetCost_le (w : ℕ) (hw : 1 ≤ w) :
    (packetCost (4*w+3) : ℝ) ≤ 59392*exp (7*(w:ℝ)) := by
  have hW : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hsq : (w:ℝ)^2 ≤ 2*exp (w:ℝ) := by
    have := Real.pow_div_factorial_le_exp (w:ℝ) (by positivity) 2
    rw [Nat.factorial_two,Nat.cast_two] at this
    linarith
  have hpoly : (4*(4*(w:ℝ)+3)+1)*(2*(4*(w:ℝ)+3)+2) ≤ 928*exp (w:ℝ) := by nlinarith
  have h6 : (256:ℝ) ≤ exp 6 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : exp 6=exp 1^6 := by rw [←Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (256:ℝ) ≤ 2.7182818283^6 := by norm_num
      _ ≤ exp 1^6 := pow_le_pow_left₀ (by norm_num) h1.le 6
  have hpow : ((2:ℝ)^(4*w+3))^2 ≤ 64*exp (6*(w:ℝ)) := by
    rw [←pow_mul,show (4*w+3)*2=8*w+6 by ring,pow_add,pow_mul,
      show exp (6*(w:ℝ))=exp 6^w by rw [←Real.exp_nat_mul]; ring_nf]
    norm_num
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h6 w) (by norm_num)
  unfold packetCost
  push_cast
  calc (4*(4*(w:ℝ)+3)+1)*(2*(4*(w:ℝ)+3)+2)*((2:ℝ)^(4*w+3))^2 ≤
        (928*exp (w:ℝ))*(64*exp (6*(w:ℝ))) :=
        mul_le_mul hpoly hpow (by positivity) (by positivity)
    _ = 59392*exp (7*(w:ℝ)) := by
        rw [show 7*(w:ℝ)=w+6*w by ring,Real.exp_add]
        ring

/-- **The nearly linear ramp ceiling.** Almost surely, for all large chains
of K = n+2 sites, at every date t ≥ 0 and error ε ∈ (0,1]:

  C_ε(U_t) ≤ K (t+1) exp(25 √(log(K(t+1)/ε)) + 105). -/
theorem gaussian_ramp_ceiling :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      HasProjectiveCircuitApproximation (n+2) ε
        ⌊((n:ℝ)+2)*(t+1)*exp (25*√(log (((n:ℝ)+2)*(t+1)/ε))+105)⌋₊
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) := by
  filter_upwards [gaussian_coupling_le] with ω hω
  filter_upwards [hω] with n hu t ht ε hε hε1
  obtain ⟨K,hK⟩ : ∃ K : ℝ, K=(n:ℝ)+2 := ⟨_,rfl⟩
  obtain ⟨Λ,hΛ⟩ : ∃ Λ : ℝ, Λ=log (K*(t+1)/ε) := ⟨_,rfl⟩
  obtain ⟨s,hs⟩ : ∃ s : ℝ, s=√Λ := ⟨_,rfl⟩
  rw [←hK] at hu ⊢
  rw [←hΛ,←hs]
  have hK2 : 2 ≤ K := by
    rw [hK]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hKpos : 0 < K := by linarith
  have hq : 1 ≤ (t+1)/ε := (one_le_div hε).mpr (by linarith)
  have hKq : K ≤ K*(t+1)/ε := by
    rw [mul_div_assoc]
    nlinarith
  have hL0 : 0 ≤ log K := Real.log_nonneg (by linarith)
  have hLΛ : log K ≤ Λ := by
    rw [hΛ]
    exact Real.log_le_log hKpos hKq
  have hΛ0 : 0 ≤ Λ := hL0.trans hLΛ
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hsΛ : s^2=Λ := by
    rw [hs]
    exact Real.sq_sqrt hΛ0
  have hexpΛ : K*(t+1)=ε*exp Λ := by
    rw [hΛ,Real.exp_log (by positivity)]
    field_simp
  obtain ⟨M,hMdef⟩ : ∃ M : ℝ, M=3*√(log K) := ⟨_,rfl⟩
  replace hu : ∀ l, |pathPauliDisorderShell ω n l| ≤ M := fun l => by rw [hMdef]; exact hu l
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    positivity
  have hM : M ≤ 3*s := by
    rw [hMdef,hs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLΛ) (by norm_num)
  obtain ⟨w,hw⟩ : ∃ w : ℕ, w=⌈3*s⌉₊+10 := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r : ℕ, r=⌈18*M*t*exp (w:ℝ)⌉₊+1 := ⟨_,rfl⟩
  have hw3 : 3 ≤ w := by omega
  have hr0 : 0 < r := by omega
  have hfit := sliced_fit (pathPauliDisorderShell ω n) hw3 hM0 hu ht hr0
  rw [←hK] at hfit
  have hW1 : 3*s+10 ≤ (w:ℝ) := by
    rw [hw]
    push_cast
    linarith [Nat.le_ceil (3*s)]
  have hW2 : (w:ℝ) ≤ 3*s+11 := by
    rw [hw]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 3*s by positivity)]
  have hew : 1 ≤ exp (w:ℝ) := Real.one_le_exp (by positivity)
  have hR1 : 18*M*t*exp (w:ℝ) ≤ r := by
    rw [hr]
    push_cast
    linarith [Nat.le_ceil (18*M*t*exp (w:ℝ))]
  have hR2 : (r:ℝ) ≤ (18*M+2)*(t+1)*exp (w:ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 18*M*t*exp (w:ℝ) by positivity)
    have h' : (r:ℝ) ≤ 18*M*t*exp (w:ℝ)+2 := by
      rw [hr]
      push_cast
      linarith
    nlinarith [mul_nonneg hM0 (exp_pos (w:ℝ)).le,mul_nonneg ht (exp_pos (w:ℝ)).le]
  have hrpos : (0:ℝ) < r := by exact_mod_cast hr0
  refine approx_mono hfit ?_ ?_
  · -- the error
    have hx0 : 0 ≤ 18*M*(t/r) := by positivity
    have hx : 18*M*(t/r) ≤ exp (-(w:ℝ)) := by
      rw [mul_div_assoc',div_le_iff₀ hrpos]
      calc 18*M*t=18*M*t*exp (w:ℝ)*exp (-(w:ℝ)) := by
            rw [mul_assoc (18*M*t),←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
        _ ≤ r*exp (-(w:ℝ)) := mul_le_mul_of_nonneg_right hR1 (exp_pos _).le
        _ = exp (-(w:ℝ))*r := mul_comm _ _
    have hxw : (18*M*(t/r))^w ≤ exp (-(w:ℝ)*w) := by
      calc (18*M*(t/r))^w ≤ exp (-(w:ℝ))^w := pow_le_pow_left₀ hx0 hx w
        _ = exp (w*(-(w:ℝ))) := (Real.exp_nat_mul _ w).symm
        _ = exp (-(w:ℝ)*w) := by ring_nf
    have hfac : (1:ℝ) ≤ ((w-2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h1 : 4*K*(18*M*(t/r))^w/((w-2).factorial:ℝ) ≤ 4*K*exp (-(w:ℝ)*w) :=
      (div_le_self (by positivity) hfac).trans (mul_le_mul_of_nonneg_left hxw (by positivity))
    have hA : 216*s+8 ≤ exp (57*s+90) := by
      rw [Real.exp_add]
      have e1 := Real.add_one_le_exp (57*s)
      have e2 := Real.add_one_le_exp (90:ℝ)
      nlinarith [mul_le_mul e1 e2 (by norm_num) (exp_pos _).le]
    have hE : Λ+w-(w:ℝ)*w ≤ -(57*s+90) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hW1) (by positivity : (0:ℝ) ≤ w+3*s+9)]
    have hkey : 4*(18*M+2)*exp (Λ+w-(w:ℝ)*w) ≤ 1 := by
      calc 4*(18*M+2)*exp (Λ+w-(w:ℝ)*w) ≤ (216*s+8)*exp (-(57*s+90)) :=
            mul_le_mul (by linarith) (Real.exp_le_exp.mpr hE) (exp_pos _).le (by positivity)
        _ ≤ exp (57*s+90)*exp (-(57*s+90)) := mul_le_mul_of_nonneg_right hA (exp_pos _).le
        _ = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc (r:ℝ)*(4*K*(18*M*(t/r))^w/((w-2).factorial:ℝ)) ≤ r*(4*K*exp (-(w:ℝ)*w)) :=
          mul_le_mul_of_nonneg_left h1 hrpos.le
      _ ≤ ((18*M+2)*(t+1)*exp (w:ℝ))*(4*K*exp (-(w:ℝ)*w)) :=
          mul_le_mul_of_nonneg_right hR2 (by positivity)
      _ = ε*(4*(18*M+2)*exp (Λ+w-(w:ℝ)*w)) := by
          rw [show Λ+w-(w:ℝ)*w=Λ+w+(-(w:ℝ)*w) by ring,Real.exp_add,Real.exp_add]
          linear_combination (4*(18*M+2)*exp (w:ℝ)*exp (-(w:ℝ)*w))*hexpΛ
      _ ≤ ε*1 := mul_le_mul_of_nonneg_left hkey hε.le
      _ = ε := mul_one ε
  · -- the gates
    apply Nat.le_floor
    have hcl : (n+1)/w+2 ≤ 2*(n+2) := by
      have := Nat.div_le_self (n+1) w
      omega
    have hcl' : ((((n+1)/w+2 : ℕ)) : ℝ) ≤ 2*K := by
      rw [hK]
      exact_mod_cast hcl
    have hpc := packetCost_le w (by omega)
    have hstep : (stepCost n w : ℝ) ≤ 3*(2*K*(59392*exp (7*(w:ℝ)))) := by
      unfold stepCost
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hcl' hpc (by positivity) (by positivity))
        (by norm_num)
    have h17 : (19243008:ℝ) ≤ exp 17 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : exp 17=exp 1^17 := by rw [←Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (19243008:ℝ) ≤ 2.7182818283^17 := by norm_num
        _ ≤ exp 1^17 := pow_le_pow_left₀ (by norm_num) h1.le 17
    have hMs : 18*M+2 ≤ 54*exp s := by
      have := Real.add_one_le_exp s
      nlinarith
    have hW8 : exp (8*(w:ℝ)) ≤ exp (24*s+88) := Real.exp_le_exp.mpr (by linarith)
    rw [Nat.cast_mul]
    calc (r:ℝ)*(stepCost n w : ℝ) ≤ ((18*M+2)*(t+1)*exp (w:ℝ))*(3*(2*K*(59392*exp (7*(w:ℝ))))) :=
          mul_le_mul hR2 hstep (Nat.cast_nonneg _) (by positivity)
      _ = 356352*(18*M+2)*(K*(t+1))*exp (8*(w:ℝ)) := by
          rw [show 8*(w:ℝ)=w+7*w by ring,Real.exp_add (w:ℝ) (7*w)]
          ring
      _ ≤ 356352*(54*exp s)*(K*(t+1))*exp (24*s+88) := by gcongr
      _ = 19243008*(K*(t+1))*exp (25*s+88) := by
          rw [show 25*s+88=s+(24*s+88) by ring,Real.exp_add s (24*s+88)]
          ring
      _ ≤ exp 17*(K*(t+1))*exp (25*s+88) := by gcongr
      _ = K*(t+1)*exp (25*s+105) := by
          rw [show 25*s+105=17+(25*s+88) by ring,Real.exp_add 17 (25*s+88)]
          ring

#print axioms gaussian_ramp_ceiling
end
end GaloisForLFunctions.HTGeometry.RampCeiling
