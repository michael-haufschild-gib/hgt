import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PhysicalDraw

/-! # Simultaneous weak bonds in buffers of prescribed lengths -/

open Set Real Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
open private physical_mem from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PhysicalDraw
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

private def missed (n N : ℕ) (w : ℝ) : Set PathPauliDisorder :=
  ⋃ i : Fin ((n+1)/(3*N)), {ω | ∀ j : Fin N,
    (fun k => ω (candidateIndex (3*N*i.val) (j,k)))∉weakBond w}

/-- In each of at most K buffers the N independent candidates miss a
weak bond with probability at most exp(-N (2fw)⁹), with f the Gaussian density floor. -/
private theorem missed_mass (n N : ℕ) {w : ℝ} (hw : w∈Icc (0:ℝ) 1)
    (hr : 4*log ((n+2:ℕ):ℝ)≤(N:ℝ)*(2*gaussianDensityFloor*w)^9) :
    pathPauliDisorderLaw.real (missed n N w)≤1/((n+2:ℕ):ℝ)^3 := by
  let K : ℝ := (n+2:ℕ)
  let b := (n+1)/(3*N)
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have htail : exp (-(N:ℝ)*(2*gaussianDensityFloor*w)^9)≤1/K^4 := by
    apply (exp_le_exp.mpr (show -(N:ℝ)*_≤ -(4*log K) by linarith only [hr])).trans_eq
    rw [exp_neg,show (4:ℝ)*log K=(4:ℕ)*log K by norm_num,exp_nat_mul,exp_log hK,one_div]
  have hb : (b:ℝ)≤K := Nat.cast_le.mpr ((Nat.div_le_self ..).trans (by omega : n+1≤n+2))
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _i : Fin b, 1/K^4 := Finset.sum_le_sum fun i _ =>
      (physical_miss_tail (3*N*i.val) N hw.1 hw.2).trans htail
    _ = b*(1/K^4) := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ K*(1/K^4) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      change K*(1/K^4)=1/K^3
      field_simp [hK.ne']

/-- A single frozen draw has weak seams simultaneously on all long prefixes
whenever the expected small-box count in each buffer exceeds four log K.
The cap on each neighbouring coefficient is three square roots of log K. -/
theorem gaussian_variable_buffers :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ ∀ (N : ℕ→ℕ) (w : ℕ→ℝ) (hN : ∀ n, 0<N n),
      (∀ᶠ n : ℕ in atTop, w n∈Icc (0:ℝ) 1 ∧
        4*log ((n+2:ℕ):ℝ)≤(N n:ℝ)*(2*gaussianDensityFloor*w n)^9) →
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
        let K : ℝ := (n+2:ℕ)
        (fun l => pathPauliDisorderShell ω n l)∈
          adaptiveDraw (n:=n) (hN n) (u*K) (v*K) (3*w n) (3*sqrt (log K)) := by
  obtain ⟨u,v,hu,hv,hbulk⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨B,hB,hsub⟩ := FirstAscent.gaussian_subset_mass
  refine ⟨u,v,hu,hv,?_⟩
  intro N w hN hscale
  have hs : Summable fun n => pathPauliDisorderLaw.real (missed n (N n) (w n)) := by
    apply (Real.summable_one_div_nat_pow.mpr (by decide : 1<3)).of_norm_bounded_eventually_nat
    filter_upwards [hscale,eventually_gt_atTop 0] with n hn hpos
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (missed_mass n (N n) hn.1 hn.2).trans (div_le_div_of_nonneg_left zero_le_one
      (pow_pos (Nat.cast_pos.mpr hpos) 3)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega : n≤n+2)) _))
  have hgood : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n in atTop, ω∉missed n (N n) (w n) := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top
  have hlarge := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)).eventually
    (eventually_ge_atTop B)
  filter_upwards [hgood,hbulk,hsub] with ω hw hm hh
  filter_upwards [hw,hm,hh,hlarge] with n hw hm hh hK
  intro K
  have hK₁ : 1≤K := by dsimp only [K]; exact_mod_cast (by omega : 1≤n+2)
  have hK' : 0<K := zero_lt_one.trans_le hK₁
  apply physical_mem (n:=n) ω (hN n) hm.1 hm.2
  · intro l
    have h := hh {l} (Finset.singleton_nonempty l)
    simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_pow,mul_one,div_one] at h
    rw [log_mul hB.ne' hK'.ne'] at h
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sqrt_nonneg _))
    have hlog : log B≤log K := log_le_log hB hK
    nlinarith only [h,hlog,log_nonneg hK₁,sq_sqrt (log_nonneg hK₁)]
  · intro i
    by_contra! h
    exact hw (mem_iUnion.mpr ⟨i,h⟩)

#print axioms gaussian_variable_buffers
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
