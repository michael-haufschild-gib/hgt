import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.BlockFit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.FixedDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.GaussianMass

/-!
# At a fixed date the best fit has spread of order log K / log log K

Almost surely every coupling of a long chain of K sites is at most 3√L,
L = log K. Mark every m+2 sites with m = ⌈12 L / log L⌉: the three-layer fit
has spread 6(m+2) ≤ 80 L / log L and error

  4K (54 √L t)^(m+2) / m! = 4K · 2916 t² L · (54t/√L)^m · L^m/m!
                          ≤ 4K · 2916 t² L · e^(-3L) · e^L = 11664 t² L / K,

as soon as (54t)⁴ ≤ L: then 54t/√L ≤ L^(-1/4) and L^(-m/4) ≤ e^(-3L).
With the floor at fixed dates this is a sharp law: at every date the spread
of the best fit is of order log K / log log K.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- **The error of the fit with marks every m+2 sites**, for couplings at
most 3√L, L = log K. -/
theorem ceiling_estimate {K L t : ℝ} {m : ℕ} (hK : 0 < K) (hL : L=log K) (hL1 : 1 < L)
    (ht : 0 ≤ t) (h4 : (54*t)^4 ≤ L) (hm : 12*L/log L ≤ m) :
    4*K*(18*(3*√L)*t)^(m+2)/(m.factorial:ℝ) ≤ 11664*t^2*L/K := by
  have hLpos : 0 < L := by linarith
  have hℓ : 0 < log L := Real.log_pos hL1
  have hs : √L^2=L := Real.sq_sqrt hLpos.le
  have hspos : 0 < √L := Real.sqrt_pos.mpr hLpos
  obtain ⟨x,hx⟩ : ∃ x, x=54*t/√L := ⟨_,rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  -- 54t/√L ≤ L^(-1/4)
  have hx4 : x^4 ≤ exp (-log L/4)^4 := by
    rw [←Real.exp_nat_mul,show ((4:ℕ):ℝ)*(-log L/4)=-log L by push_cast; ring,Real.exp_neg,
      Real.exp_log hLpos,hx,div_pow,show √L^4=L^2 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,hs]]
    calc (54*t)^4/L^2 ≤ L/L^2 := div_le_div_of_nonneg_right h4 (by positivity)
      _ = L⁻¹ := by rw [sq,div_mul_eq_div_div,div_self hLpos.ne',one_div]
  have hxe : x ≤ exp (-log L/4) := (pow_le_pow_iff_left₀ hx0 (exp_pos _).le (by norm_num)).mp hx4
  have hml : 12*L ≤ m*log L := (div_le_iff₀ hℓ).mp hm
  have hxm : x^m ≤ exp (-(3*L)) := by
    calc x^m ≤ exp (-log L/4)^m := pow_le_pow_left₀ hx0 hxe m
      _ = exp (m*(-log L/4)) := (Real.exp_nat_mul _ m).symm
      _ ≤ exp (-(3*L)) := Real.exp_le_exp.mpr (by linarith)
  have hfact : L^m/(m.factorial:ℝ) ≤ exp L := Real.pow_div_factorial_le_exp L hLpos.le m
  have hxL : 18*(3*√L)*t=x*L := by
    rw [hx,div_mul_eq_mul_div,eq_div_iff hspos.ne']
    linear_combination 54*t*hs
  have h2 : (18*(3*√L)*t)^2=2916*t^2*L := by linear_combination 2916*t^2*hs
  have hKe : exp L=K := by rw [hL,Real.exp_log hK]
  have hK3 : K*exp (-(3*L))*exp L=K⁻¹ := by
    rw [←hKe,←Real.exp_add,←Real.exp_add,←Real.exp_neg]
    congr 1
    ring
  calc 4*K*(18*(3*√L)*t)^(m+2)/(m.factorial:ℝ)=
        (4*2916*t^2*L*K)*(x^m*(L^m/(m.factorial:ℝ))) := by
        rw [pow_add,h2,hxL,mul_pow]
        ring
    _ ≤ (4*2916*t^2*L*K)*(exp (-(3*L))*exp L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hxm hfact (by positivity) (exp_pos _).le)
          (by positivity)
    _ = 4*2916*t^2*L*(K*exp (-(3*L))*exp L) := by ring
    _ = 11664*t^2*L/K := by
        rw [hK3,div_eq_mul_inv]
        ring

/-- **The couplings of a long Gaussian chain** are at most 3√(log K). -/
theorem gaussian_coupling_le :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ l,
      |pathPauliDisorderShell ω n l| ≤ 3*√(log ((n:ℝ)+2)) := by
  obtain ⟨B,hB,hae⟩ := FirstAscent.gaussian_subset_mass
  have hK : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  filter_upwards [hae] with ω hω
  filter_upwards [hω,hK.eventually_ge_atTop (max B 1)] with n hn hBK l
  have h := hn {l} (singleton_nonempty l)
  rw [sum_singleton,card_singleton,Nat.cast_one,one_pow,mul_one,div_one] at h
  push_cast at h
  have hK1 : 1 ≤ (n:ℝ)+2 := le_trans (le_max_right _ _) hBK
  have hBK' : B*((n:ℝ)+2) ≤ ((n:ℝ)+2)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hBK) (by linarith)
  have hlog : log (B*((n:ℝ)+2)) ≤ 2*log ((n:ℝ)+2) := by
    have := Real.log_le_log (by positivity) hBK'
    rwa [Real.log_pow,Nat.cast_ofNat] at this
  have hl0 : 0 ≤ log ((n:ℝ)+2) := Real.log_nonneg hK1
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [mul_pow,Real.sq_sqrt hl0]
  linarith

/-- **The ceiling at a fixed date.** Almost surely, at every date t ≥ 0 and
accuracy ε > 0, for all large chains of K = n+2 sites some unitary of spread
at most 80 log K / log log K is within ε of exp(-itH). -/
theorem gaussian_fixed_date_ceiling :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧
        HasSpread ⌊80*log ((n:ℝ)+2)/log (log ((n:ℝ)+2))⌋₊ V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ ε := by
  have hK : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => log ((n:ℝ)+2)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hratio (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun n => log (f n)/f n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hf
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using this
  filter_upwards [gaussian_coupling_le] with ω hω t ht ε hε
  have hδ : 0 < ε/(11664*(t^2+1)) := by positivity
  filter_upwards [hω,hK.eventually_gt_atTop 0,hL.eventually_gt_atTop 1,
    hL.eventually_ge_atTop ((54*t)^4),(tendsto_order.1 (hratio _ hL)).2 (1/4) (by norm_num),
    (tendsto_order.1 (hratio _ hK)).2 _ hδ] with n hu hK0 hL1 h4 hℓ hLK
  set K := (n:ℝ)+2 with hKdef
  set L := log K with hLdef
  have hLpos : 0 < L := by linarith
  have hℓpos : 0 < log L := Real.log_pos hL1
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m=⌈12*L/log L⌉₊ := ⟨_,rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.ceil_pos.mpr (by positivity)
  obtain ⟨V,hV,hsp,herr⟩ := block_fit (pathPauliDisorderShell ω n) (w := m+2) (by omega)
    (M := 3*√L) (by positivity) hu ht
  refine ⟨V,hV,hsp.mono' ?_,herr.trans ?_⟩
  · apply Nat.le_floor
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 12*L/log L by positivity)
    rw [←hm] at hc
    have hq : 4*log L ≤ L := by
      have h' : log L < 1/4*L := (div_lt_iff₀ hLpos).mp hℓ
      linarith
    have hq' : 4 ≤ L/log L := (le_div_iff₀ hℓpos).mpr hq
    have e1 : 12*L/log L=12*(L/log L) := by ring
    have e2 : 80*L/log L=80*(L/log L) := by ring
    rw [e1] at hc
    rw [e2]
    push_cast
    linarith
  · rw [Nat.add_sub_cancel]
    refine (ceiling_estimate hK0 rfl hL1 ht h4 (by rw [hm]; exact Nat.le_ceil _)).trans ?_
    have h' : L/K*(11664*(t^2+1)) < ε := (lt_div_iff₀ (by positivity)).mp hLK
    have hLK0 : 0 ≤ L/K := by positivity
    calc 11664*t^2*L/K=11664*t^2*(L/K) := by ring
      _ ≤ 11664*(t^2+1)*(L/K) := by gcongr; linarith
      _ ≤ ε := by linarith

/-- **The spread of the best fit at a fixed date.** Almost surely, at every
date t > 0, for all large chains of K = n+2 sites: some unitary of spread at
most 80 log K / log log K is within 1/5 of exp(-itH), and no unitary of
spread R with (10⁸ (R+1)³ (t+1))^(200(R+2)) ≤ n is within 2/5 of it up to a
phase. Both bounds are of order log K / log log K. -/
theorem gaussian_fixed_date_spread_law :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop,
      (∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧
        HasSpread ⌊80*log ((n:ℝ)+2)/log (log ((n:ℝ)+2))⌋₊ V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ 1/5) ∧
      ∀ R : ℕ, ((10:ℝ)^8*((R:ℝ)+1)^3*(t+1))^(200*(R+2)) ≤ n → ∀ V : Reg (n+2),
        V ∈ unitary (Reg (n+2)) → HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  filter_upwards [gaussian_fixed_date_ceiling,gaussian_fixed_date_spread_floor] with ω h1 h2 t ht
  exact (h1 t ht.le (1/5) (by norm_num)).and (h2 t ht)

#print axioms gaussian_fixed_date_spread_law
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
