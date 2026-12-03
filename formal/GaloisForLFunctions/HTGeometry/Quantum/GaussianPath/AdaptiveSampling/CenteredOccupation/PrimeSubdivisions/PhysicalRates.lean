import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions.CommonClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.HighPrecision.ScalarWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.ThermodynamicEdges.Density

/-! # Same-error gate frequencies on subdivisions of the original first waits -/

open Filter Set MeasureTheory Real Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
open SharpOccupation FirstAscent.ThermodynamicEdges
noncomputable section

private theorem below_floor {a y : ℝ} (ha : 0<a) (hay : a<y) (hy : y≤1) (B : ℕ) :
    ∀ᶠ D : ℕ in atTop, ENNReal.ofReal (a^D)<
      (ENNReal.ofReal y)^(D-1)*(ENNReal.ofReal (1/2:ℝ))^B := by
  have hpos := ha.trans hay
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hpos.le) ((div_lt_one hpos).mpr hay)
  filter_upwards [ht.eventually_lt_const (pow_pos (by norm_num : (0:ℝ)<1/2) B)] with D hD
  rw [div_pow,div_lt_iff₀ (pow_pos hpos _),mul_comm] at hD
  have hh := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pow_nonneg ha.le _)).mpr hD
  rw [ENNReal.ofReal_mul (pow_nonneg hpos.le _),ENNReal.ofReal_pow hpos.le,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2)] at hh
  exact hh.trans_le (mul_le_mul_left (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr hy) (Nat.sub_le D 1)) _)

private theorem log_wait {T W : ℝ} {D B C : ℕ} (hT : 0≤T) (hW : 0≤W)
    (ht : T≤(2:ℝ)^(D^C)) (hw : (B:ℝ)*W≤(D:ℝ)^2) :
    log (1+T*B*W)≤(D:ℝ)^C+D^2 := by
  let L := (2:ℝ)^(D^C)
  have hL : 1≤L := one_le_pow₀ (by norm_num)
  have hprod : T*((B:ℝ)*W)≤L*((D:ℝ)^2) :=
    mul_le_mul ht hw (mul_nonneg (Nat.cast_nonneg _) hW) (zero_le_one.trans hL)
  have harg : 1+T*B*W≤L*(1+(D:ℝ)^2) := by
    rw [mul_assoc,mul_add,mul_one]
    exact add_le_add hL hprod
  have hlog := log_le_log (by positivity : 0<1+T*B*W) harg
  have hpoly := log_le_sub_one_of_pos (by positivity : 0<1+(D:ℝ)^2)
  rw [log_mul (by positivity : L≠0) (by positivity),show log L=(D:ℝ)^C*log 2 by
    simp only [L,log_pow,Nat.cast_pow]] at hlog
  have hcoef := mul_le_mul_of_nonneg_left (le_trans Real.log_two_lt_d9.le (by norm_num : (0.6931471808:ℝ)≤1))
    (pow_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D) C)
  linarith only [hlog,hpoly,hcoef]

private theorem polynomial_subdivision :
    ∃ C : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let D := (2:ℕ)^K
      let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let y := physicalArc (1/10)
      let B := ⌈2/y⌉₊
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∃ p : ℕ, p.Prime ∧ D<p ∧ p≤8*((D+1)*(D^C+D^2)) ∧ ∀ s≤P,
          let τ := (PrecisionReturns.firstVisit H σ s (1/10)-σ)/p
          IsLeast {i : ℕ | σ+(i:ℝ)*τ∈visitSet H s (1/10)} p ∧ ∀ u : ℝ, ∀ j : ℕ,
            (ENNReal.ofReal y)^(D-1)*(ENNReal.ofReal (1/2:ℝ))^B≤
              atTop.liminf (fun M => timeLaw u τ M (visitSet H j (1/10))) := by
  obtain ⟨C,hwin⟩ := SpectralJets.HighPrecision.gaussian_fine_scalar_windows
  obtain ⟨w,hw,_,hwidth⟩ := gaussian_energy_density
  obtain ⟨n₀,hcommon⟩ := gaussian_common_prime_clock
  refine ⟨C,?_⟩
  filter_upwards [hwin,hwidth,hcommon] with ω hwin hwid hc
  let B := ⌈2/physicalArc (1/10)⌉₊
  have he : (0:ℝ)<1/10 := by norm_num
  have hD : Tendsto (fun k : ℕ => (2:ℕ)^(k+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 3)
  have hwide := (tendsto_add_atTop_nat 1).eventually (hwid.eventually_lt_const (lt_add_one w))
  have hcoef := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hD).eventually_ge_atTop ((B:ℝ)*(w+1))
  filter_upwards [hc,hwin,hwide,hcoef,hD.eventually_ge_atTop (max n₀ B)] with k hcross hwindow hwidthK hcoeff hcut
  intro K D H P _ _
  obtain ⟨σ,hσ,hlevel,hpre,hclocks⟩ := hcross
  let T := PrecisionReturns.firstVisit H σ 0 (1/10)-σ
  let W := circuitHamiltonianSpectralWidth H
  have hT : 0≤T := sub_nonneg.mpr (PrecisionReturns.firstVisit_isLeast H σ 0 he).1.1
  obtain ⟨v,hv,z,hz,c,hs,hfit⟩ := hwindow σ
  have hD8 : 4≤D := (by decide : 4≤(2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega))
  have htol' : 1/(2:ℝ)^D≤1/10 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (10:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) hD8)
  have hTv := (PrecisionReturns.firstVisit_isLeast H σ 0 he).2 ⟨hv.1,z,hz,c,hs,hfit.trans htol'⟩
  have hTbound : T≤(2:ℝ)^(D^C) := by
    change PrecisionReturns.firstVisit H σ 0 (1/10)-σ≤_
    linarith only [hTv,hv.2]
  change W/(K:ℝ)<w+1 at hwidthK
  have hWbound := (div_lt_iff₀ (show 0<(K:ℝ) by dsimp [K]; positivity)).mp hwidthK
  have hKD : K≤D := (Nat.lt_two_pow_self).le
  have hBW : (B:ℝ)*W≤(D:ℝ)^2 := by
    calc
      _ ≤ (B:ℝ)*((w+1)*K) := mul_le_mul_of_nonneg_left hWbound.le (Nat.cast_nonneg _)
      _ = ((B:ℝ)*(w+1))*K := (mul_assoc ..).symm
      _ ≤ (D:ℝ)*(D:ℝ) := mul_le_mul hcoeff (by exact_mod_cast hKD) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = _ := (sq _).symm
  let n := (D+1)*(D^C+D^2)
  have hDn : D≤n := (Nat.le_succ D).trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ (pow_pos (Nat.two_pow_pos K) 2)))
  have hP : P≤D := Nat.div_le_self _ _
  have hbudget : ((P+1:ℕ):ℝ)*log (1+T*B*W)≤n := by
    dsimp only [n]
    push_cast
    apply mul_le_mul (by exact_mod_cast Nat.add_le_add_right hP 1) (log_wait hT (circuitHamiltonianSpectralWidth_nonneg H) hTbound hBW)
    · apply log_nonneg
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hT (Nat.cast_nonneg _)) (circuitHamiltonianSpectralWidth_nonneg H))
    · positivity
  obtain ⟨p,hp,hpn,hpn',hsel⟩ := hclocks (1/10) ⟨he,le_rfl⟩ n
    (((le_max_left ..).trans hcut).trans hDn) (((le_max_right ..).trans hcut).trans hDn) hbudget
  exact ⟨σ,hσ,hlevel,hpre,p,hp,hDn.trans_lt hpn,hpn',hsel⟩

private theorem nonzero_step {p : ℕ} (hp : 0<p) {σ τ : ℝ} {V : Set ℝ}
    (h : IsLeast {i : ℕ | σ+(i:ℝ)*τ∈V} p) : τ≠0 := by
  intro ht
  have hit : σ+(p:ℝ)*τ∈V := h.1
  have hzero : (0:ℕ)∈{i : ℕ | σ+(i:ℝ)*τ∈V} := by
    change σ+((0:ℕ):ℝ)*τ∈V
    simpa only [ht,mul_zero,add_zero] using hit
  exact hp.not_ge (h.2 hzero)

/-- A single prime of size polynomial in Hilbert dimension works for all
budgets at the unchanged original crossing and return errors. Each first
dip is tick p on its own subdivided clock. All these clocks have the sharp
low-gate occupation exponent, even if their origins are subsequently shifted. -/
theorem gaussian_simultaneous_first_wait_rates :
    ∃ C : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, let x := physicalArc (1/10)
      ∀ a∈Ioo (0:ℝ) x, ∀ b>x, ∃ q : ℕ, 0<q ∧ ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := (2:ℕ)^K
        let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          ∃ p : ℕ, p.Prime ∧ D<p ∧ p≤8*((D+1)*(D^C+D^2)) ∧ ∀ s≤P,
            let τ := (PrecisionReturns.firstVisit H σ s (1/10)-σ)/p
            IsLeast {i : ℕ | σ+(i:ℝ)*τ∈visitSet H s (1/10)} p ∧
              ∀ u : ℝ, ∀ᶠ M : ℕ in atTop, ∀ j≤D/(q*(K+1)),
                (timeLaw u τ M).real (visitSet H j (1/10))∈Ioo (a^D) (b^D) := by
  obtain ⟨C,hpoly⟩ := polynomial_subdivision
  refine ⟨C,?_⟩
  filter_upwards [hpoly,gaussian_hilbert_budget] with ω hpoly hu
  intro x a ha b hb
  have he : (0:ℝ)<1/10 := by norm_num
  obtain ⟨hx,htol⟩ := physicalArc_spec he ((lt_sqrt (by norm_num)).mpr (by norm_num : (1/10:ℝ)^2<2))
  let B := ⌈2/x⌉₊
  have ht := (tendsto_const_nhds (x:=log x)).add (tendsto_const_div_atTop_nhds_zero_nat (32*log 2))
  obtain ⟨q,hq,hlog⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually_lt_const (by rw [add_zero]; exact Real.log_lt_log hx.1 hb))).exists
  refine ⟨q,hq,?_⟩
  have hD : Tendsto (fun k : ℕ => (2:ℕ)^(k+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 3)
  filter_upwards [hpoly,hD.eventually (below_floor ha.1 ha.2 (hx.2.le.trans (by norm_num)) B),
    hu q hq x hx b (hx.1.trans hb) hlog] with k hk hlower hupper
  intro K D H P
  obtain ⟨σ,hσ,hlevel,hpre,p,hp,hDlt,hprice,hsel⟩ := hk
  refine ⟨σ,hσ,hlevel,hpre,p,hp,hDlt,hprice,?_⟩
  intro s hs τ
  obtain ⟨hfirst,hfreq⟩ := hsel s hs
  refine ⟨hfirst,?_⟩
  intro u
  have hτ : τ≠0 := nonzero_step hp.pos hfirst
  have hl := eventually_lt_of_lt_liminf (hlower.trans_le (hfreq u 0))
  filter_upwards [hl,hupper u τ hτ] with M hm hM
  intro j hj
  refine ⟨?_,by simpa only [x,htol] using hM j hj⟩
  apply (ENNReal.ofReal_lt_iff_lt_toReal (pow_nonneg ha.1.le _) (measure_ne_top _ _)).mp
  apply hm.trans_le (measure_mono ?_)
  rintro t ⟨z,hz,c,hc,hfit⟩
  exact ⟨z,hz,c,hc.trans (Nat.zero_le j),hfit⟩

#print axioms gaussian_simultaneous_first_wait_rates
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
