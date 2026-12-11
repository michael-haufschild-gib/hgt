import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.StartupLaw

/-! # Increments of minimum gate count on multiplicative time intervals -/

open Filter MeasureTheory Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Startup.LinearWindow
noncomputable section

/-- On every sufficiently wide fixed-ratio interval in the approach to one bond
sweep, the gain in minimum gate count is comparable to the initial deficit.
The two endpoint tolerances can be chosen independently. -/
theorem gaussian_gate_count_increment :
    ∃ L > (1:ℝ), ∃ a > 0, ∃ b > 0, ∃ c > 0, ∃ C > 0,
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let fit := fun (t e : ℝ) => {j : ℕ | HasProjectiveCircuitApproximation (n+2) e j
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)}
      ∀ t u : ℝ, 0 < t → a ≤ K*t → L*t ≤ u → K*u^2 ≤ b →
        ∀ e∈Icc (1/20:ℝ) (1/4), ∀ f∈Icc (1/20:ℝ) (1/4),
        let mass := K*((a/(K*t))^(1/10:ℝ))^9
        ∃ i j : ℕ, IsLeast (fit t e) i ∧ IsLeast (fit u f) j ∧
          c*mass ≤ (j:ℝ)-i ∧ (j:ℝ)-i ≤ C*mass ∧ j ≤ n+1 := by
  obtain ⟨a,ha,b,hb,c,hc,C,hC,hw⟩ := SpanningDensity.WeakBondDeficit.gaussian_startup_deficit
  let m := 2+2*C/c
  have hm : 1 < m := by dsimp only [m]; linarith only [div_pos (mul_pos two_pos hC) hc]
  have hmp := zero_lt_one.trans hm
  have hp : m ≤ m^9 := by
    calc m = m^1 := (pow_one _).symm
         _ ≤ m^9 := pow_le_pow_right₀ hm.le (by decide)
  have hcoeff : C/m^9 ≤ c/2 := by
    apply (div_le_iff₀ (pow_pos hmp 9)).mpr
    have hmc : m*c=2*c+2*C := by dsimp only [m]; field_simp
    linarith only [mul_le_mul_of_nonneg_right hp hc.le,hmc,hc]
  refine ⟨m^10,one_lt_pow₀ hm (by decide),a,ha,b,hb,c/2,half_pos hc,C,hC,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with n hn
  intro K fit t u ht hstart hwide hstop e he f hf mass
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have htu : t ≤ u := (le_mul_of_one_le_left ht.le (one_le_pow₀ hm.le)).trans hwide
  have hu := ht.trans_le htu
  have hstart' := hstart.trans (mul_le_mul_of_nonneg_left htu hK.le)
  have htstop := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htu 2) hK.le).trans hstop
  obtain ⟨i,hi,hil,hiu⟩ := hn t (by rwa [abs_of_pos ht]) htstop e he
  obtain ⟨j,hj,hjl,hju⟩ := hn u (by rwa [abs_of_pos hu]) hstop f hf
  simp only [abs_of_pos ht,abs_of_pos hu] at hil hiu hjl hju
  let h := (a/(K*t))^(1/10:ℝ)
  let g := (a/(K*u))^(1/10:ℝ)
  have hh : 0 < h := rpow_pos_of_pos (div_pos ha (mul_pos hK ht)) _
  have hg : 0 < g := rpow_pos_of_pos (div_pos ha (mul_pos hK hu)) _
  -- A tenth-power dilation contracts the bond cutoff by one full factor of m.
  have hratio : a/(K*u) ≤ (a/(K*t))/m^10 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    simpa only [mul_assoc,mul_comm t] using mul_le_mul_of_nonneg_left hwide hK.le
  have hroot : (m^10)^(1/10:ℝ)=m := by
    rw [←rpow_natCast,←rpow_mul hmp.le]
    norm_num
  have hg' : g ≤ h/m := by
    have hs := rpow_le_rpow (div_nonneg ha.le (mul_pos hK hu).le) hratio (by norm_num : (0:ℝ) ≤ 1/10)
    rw [div_rpow (div_nonneg ha.le (mul_pos hK ht).le) (pow_nonneg hmp.le 10),hroot] at hs
    exact hs
  have hsmall : C*K*g^9 ≤ c/2*mass := calc
    _ ≤ C*K*(h/m)^9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hg' 9) (mul_pos hC hK).le
    _ = C/m^9*mass := by dsimp only [mass,h]; rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (mul_pos hK (pow_pos hh 9)).le
  change c*K*h^9 ≤ K-1-i at hil
  change K-1-i ≤ C*K*h^9 at hiu
  change c*K*g^9 ≤ K-1-j at hjl
  change K-1-j ≤ C*K*g^9 at hju
  change C*K*g^9 ≤ c/2*(K*h^9) at hsmall
  refine ⟨i,j,hi,hj,?_,?_,?_⟩
  · change c/2*(K*h^9) ≤ _
    linarith only [hsmall,hil,hju]
  · change _ ≤ C*(K*h^9)
    linarith only [hiu,hjl,mul_pos (mul_pos hc hK) (pow_pos hg 9)]

  · have he : K-1=((n+1:ℕ):ℝ) := by dsimp only [K]; push_cast; ring
    rw [he] at hjl
    exact_mod_cast (show (j:ℝ) ≤ ((n+1:ℕ):ℝ) by
      linarith only [hjl,mul_pos (mul_pos hc hK) (pow_pos hg 9)])

#print axioms gaussian_gate_count_increment
end
end GaloisForLFunctions.HTGeometry.Startup.LinearWindow
