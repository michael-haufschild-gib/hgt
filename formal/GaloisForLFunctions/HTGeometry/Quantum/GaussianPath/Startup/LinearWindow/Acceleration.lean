import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.LinearWindow.Secants
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.CoherentEcho.RootScale.PhysicalBand
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.ExtensiveWindow

/-! # Acceleration of the minimum gate count at inverse-square-root time -/

open Filter MeasureTheory Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Startup.LinearWindow
noncomputable section

private theorem eventually_root_small (d : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, sqrt (d/((n+2:ℕ):ℝ)) ≤ u := by
  obtain ⟨m,hm⟩ := exists_nat_gt (d/u^2)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hsize : (m:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show m ≤ n+2 by omega)
  apply sqrt_le_iff.mpr ⟨hu.le,?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := (div_le_iff₀ (sq_pos_of_pos hu)).mp (hm.le.trans hsize)
  simpa only [mul_comm] using hh

private theorem root_mass {K a d : ℝ} (hK : 0 < K) (ha : 0 < a) (hd : 0 < d) :
    K*((a/(K*sqrt (d/K)))^(1/10:ℝ))^9 =
      (a/sqrt d)^(9/10:ℝ)*K^(11/20:ℝ) := by
  have hk := sqrt_pos.mpr hK
  have hd' := sqrt_pos.mpr hd
  have hrewrite : a/(K*sqrt (d/K))=(a/sqrt d)/sqrt K := by
    rw [sqrt_div hd.le,div_div]
    congr 1
    calc K*(sqrt d/sqrt K) = (sqrt K)^2*(sqrt d/sqrt K) := by rw [sq_sqrt hK.le]
         _ = sqrt d*sqrt K := by field_simp
  have h9 (x : ℝ) (hx : 0 ≤ x) : (x^(1/10:ℝ))^9=x^(9/10:ℝ) := by
    rw [←rpow_natCast,←rpow_mul hx]
    norm_num
  rw [hrewrite,h9 _ (div_nonneg (div_pos ha hd').le hk.le),
    div_rpow (div_pos ha hd').le hk.le,sqrt_eq_rpow K,←rpow_mul hK.le]
  have hpow : K/K^((1/2:ℝ)*(9/10))=K^(11/20:ℝ) := by
    calc K/K^((1/2:ℝ)*(9/10)) = K^((1:ℝ)-1/2*(9/10)) := by
           rw [rpow_sub hK,rpow_one]
         _ = K^(11/20:ℝ) := by norm_num
  rw [←hpow]
  ring

/-- Three deterministic dates, all proportional to the inverse square root of
the register size. The earlier increment costs order K^(11/20) gates, the
later increment order K. The same estimates hold with independent endpoint
errors throughout the physical tolerance band. -/
theorem gaussian_root_scale_acceleration :
    ∃ d > (0:ℝ), ∃ L > (1:ℝ), ∃ M > L, ∃ p > 0, ∃ P > 0, ∃ q > 0, ∃ J : ℕ,
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let t := sqrt (d/K)
      let fit := fun (u e : ℝ) => {j : ℕ | HasProjectiveCircuitApproximation (n+2) e j
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) u)}
      ∀ e∈Icc (1/20:ℝ) (1/4), ∀ f∈Icc (1/20:ℝ) (1/4), ∀ g∈Icc (1/20:ℝ) (1/4),
        ∃ i j k : ℕ, IsLeast (fit t e) i ∧ IsLeast (fit (L*t) f) j ∧
          IsLeast (fit (M*t) g) k ∧
          p*K^(11/20:ℝ) ≤ (j:ℝ)-i ∧ (j:ℝ)-i ≤ P*K^(11/20:ℝ) ∧
          q*K ≤ (k:ℝ)-j ∧ (k:ℝ)-j ≤ J*K := by
  obtain ⟨L,hL,a,ha,b,hb,c,hc,C,hC,hsec⟩ := gaussian_gate_count_increment
  obtain ⟨η,hη,A,hA,hfloor⟩ := SpanningDensity.BondTransfer.gaussian_root_scale_gate_band
  obtain ⟨F,_,J,hF,_,hcap⟩ := LocalPatches.gaussian_path_extensive_inverse_power_windows 3 (by decide)
  let d := b/L^2
  have hL' := zero_lt_one.trans hL
  have hd : 0 < d := div_pos hb (sq_pos_of_pos hL')
  let M := L+1+sqrt (2*A/d)
  have hLM : L < M := by dsimp only [M]; linarith only [sqrt_nonneg (2*A/d)]
  have hM := hL'.trans hLM
  have hhigh : 2*A ≤ M^2*d := by
    have hbase : sqrt (2*A/d) ≤ M := by dsimp only [M]; linarith only [hL']
    have hh := pow_le_pow_left₀ (sqrt_nonneg _) hbase 2
    rw [sq_sqrt (by positivity : 0 ≤ 2*A/d)] at hh
    exact (div_le_iff₀ hd).mp hh
  let B := (a/sqrt d)^(9/10:ℝ)
  have hB : 0 < B := rpow_pos_of_pos (div_pos ha (sqrt_pos.mpr hd)) _
  refine ⟨d,hd,L,hL,M,hLM,c*B,mul_pos hc hB,C*B,mul_pos hC hB,η/2,half_pos hη,J,?_⟩
  filter_upwards [hsec,hfloor,hcap] with ω hω hgate hsim
  filter_upwards [hω,hgate,hsim,eventually_root_small d (div_pos hd ha),
    eventually_root_small d (div_pos hd hF),eventually_root_small d (one_div_pos.mpr hM),
    eventually_root_small d (one_div_pos.mpr (mul_pos (pow_pos hM 3) hd))] with n hs hf hcub h₁ h₂ h₃ h₄
  intro K t fit e he f he' g hg
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have ht : 0 < t := sqrt_pos.mpr (div_pos hd hK)
  have hsq : K*t^2=d := by
    dsimp only [t]
    rw [sq_sqrt (div_pos hd hK).le]
    field_simp
  have hstart (v : ℝ) (hv : 0 < v) (hsmall : t ≤ d/v) : v ≤ K*t := by
    have hv' := (le_div_iff₀ hv).mp hsmall
    apply (le_of_mul_le_mul_right _ ht)
    nlinarith only [hv',hsq]
  have hwin : K*(L*t)^2 ≤ b := by
    apply le_of_eq
    calc K*(L*t)^2 = L^2*(K*t^2) := by ring
         _ = b := by rw [hsq]; dsimp only [d]; field_simp
  obtain ⟨i,j,hi,hj,hup,hlo,hjcap⟩ := hs t (L*t) ht (hstart a ha h₁) le_rfl hwin e he f he'
  have htM : 0 < M*t := mul_pos hM ht
  have hlater : t ≤ M*t := le_mul_of_one_le_left ht.le (hL.trans hLM).le
  have hcstart : F/K ≤ M*t :=
    ((div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hstart F hF h₂)).trans hlater
  have hcube : K*(M*t)^3 ≤ 1 := by
    calc K*(M*t)^3 = t*(M^3*(K*t^2)) := by ring
         _ ≤ 1 := by rw [hsq]; exact (le_div_iff₀ (mul_pos (pow_pos hM 3) hd)).mp h₄
  obtain ⟨k,hk,_,hkcap⟩ := hcub (M*t) hcstart hcube g hg
  have hNt : 2*A ≤ K*(M*t)^2 := by
    rwa [show K*(M*t)^2=M^2*(K*t^2) by ring,hsq]
  have hN : K ≤ 2*((n+1:ℕ):ℝ) := by dsimp only [K]; push_cast; linarith
  have hlevel : A ≤ ((n+1:ℕ):ℝ)*(M*t)^2 := by
    linarith only [hNt,mul_le_mul_of_nonneg_right hN (sq_nonneg (M*t))]
  obtain ⟨z,hz,D,hD,herr⟩ := hk.1
  have hlarge := hf (M*t) ⟨htM,by
    simpa only [mul_comm M t] using (le_div_iff₀ hM).mp h₃⟩ hlevel k ⟨z,hz,D,hD,herr.trans hg.2⟩
  have hsize := (Nat.cast_le (α:=ℝ)).mpr hjcap
  have hmax : (k:ℝ) ≤ (J:ℝ)*K := by dsimp only [K]; exact_mod_cast hkcap
  have heq := root_mass hK ha hd
  change c*(K*((a/(K*sqrt (d/K)))^(1/10:ℝ))^9) ≤ (j:ℝ)-i at hup
  change (j:ℝ)-i ≤ C*(K*((a/(K*sqrt (d/K)))^(1/10:ℝ))^9) at hlo
  rw [heq,←mul_assoc] at hup hlo
  exact ⟨i,j,k,hi,hj,hk,hup,hlo,by
    linarith only [hlarge,hsize,mul_le_mul_of_nonneg_left hN hη.le],by
    linarith only [hmax,Nat.cast_nonneg (α:=ℝ) j]⟩

#print axioms gaussian_root_scale_acceleration
end
end GaloisForLFunctions.HTGeometry.Startup.LinearWindow
