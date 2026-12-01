import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.CoherentEcho.RootScale.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.CrossingDates.FirstCrossings

/-! # First crossing on both sides of the bond-deficit transition -/

open Real Set MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.WeakBondDeficit
open PrescribedTimes
noncomputable section

/-- Below the crossover d²⁰ = Q K¹¹ the first passage has scale
K⁻¹⁄². Above it the weak-bond deficit gives scale (K/d¹⁰)^(1/9).
Both estimates hold for the true minimum gate count at every indicated level. -/
theorem gaussian_deficit_crossing_transition :
    ∃ γ>(0:ℝ), ∃ Q>(0:ℝ), ∃ l>(0:ℝ), ∃ L>(0:ℝ),
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let x := fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)
      ∀ d : ℕ, d≤n+1 → (d:ℝ)≤γ*K → ∀ ρ∈Ioc (1/20:ℝ) (1/4),
        let σ := crossingOrigin n (n+1-d) ρ x
        if (d:ℝ)^20≤Q*K^11 then K*σ^2∈Icc l L
        else σ^9*(d:ℝ)^10∈Icc (l*K) (L*K) := by
  obtain ⟨γ,hγ,Q,hQ,c,hc,C,hC,hlarge⟩ := gaussian_first_crossing_scale
  obtain ⟨l,hl,hsmall⟩ := gaussian_small_deficit_window hQ (by norm_num : (0:ℝ)<1/20)
  obtain ⟨b,hb,A,hA,hdate⟩ := BondTransfer.gaussian_root_scale_observation
  refine ⟨γ,hγ,Q,hQ,min l c,lt_min hl hc,max (2*A) C,hC.trans_le (le_max_right ..),?_⟩
  filter_upwards [hlarge,hsmall,hdate] with ω hw hs hr
  filter_upwards [hw,hs,hr] with n hw hs hr
  intro K x d hdn hd ρ hρ σ
  have hK : 0<K := Nat.cast_pos.mpr (Nat.succ_pos _)
  split_ifs with h
  · obtain ⟨t,ht,heq,hfar⟩ := hr
    let N : ℝ := (n+1:ℕ)
    have hN : 0≤N := Nat.cast_nonneg _
    have hk : ((n+1-d:ℕ):ℝ)≤(1+b)*N :=
      (Nat.cast_le.mpr (Nat.sub_le ..)).trans (le_mul_of_one_le_left hN (by linarith only [hb]))
    let E := {u : ℝ | 0≤u ∧ ρ≤pathGateDistance n (n+1-d) x u}
    have hit : t∈E := by
      refine ⟨ht.1,hρ.2.trans ?_⟩
      rw [pathGateDistance,numberedGenerator_shell (pathPauliDisorderShell ω n)]
      exact (hfar _ hk).le
    have hσ : 0≤σ := Real.sInf_nonneg (s:=E) (fun _ hu => hu.1)
    have hu : σ≤t := csInf_le (s:=E) ⟨0,fun _ hu => hu.1⟩ hit
    let v := √(l/K)
    have hv : 0≤v := sqrt_nonneg _
    have hsq : v^2=l/K := sq_sqrt (div_pos hl hK).le
    have hv₂ : K*v^2=l := (mul_comm ..).trans ((eq_div_iff hK.ne').mp hsq)
    have hvσ : v≤σ := by
      apply le_csInf (s:=E) ⟨t,hit⟩
      intro u he
      by_contra! hlt
      have hh := hs d h u ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1 hlt.le 2) hK.le).trans_eq hv₂)
      have hdist := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hh
      have hhi := he.2
      change ρ≤pathGateDistance n (n+1-d) x u at hhi
      rw [pathGateDistance,numberedGenerator_shell (pathPauliDisorderShell ω n)] at hhi
      exact hρ.1.not_ge (hhi.trans hdist)
    have hKN : K≤2*N := by dsimp only [K,N]; exact_mod_cast (by omega : n+2≤2*(n+1))
    have hu' := mul_le_mul hKN (pow_le_pow_left₀ hσ hu 2) (sq_nonneg σ) (mul_nonneg (by norm_num) hN)
    change N*t^2=A at heq
    refine ⟨(min_le_left ..).trans (hv₂ ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvσ 2) hK.le),?_⟩
    exact (hu'.trans_eq (by linarith only [heq])).trans (le_max_left (2*A) C)
  · have hdpos : 0<d := by
      by_contra! hh
      have he : d=0 := by omega
      rw [he,Nat.cast_zero,zero_pow (by decide : 20≠0)] at h
      exact h (mul_pos hQ (pow_pos hK _)).le
    obtain ⟨ha,hb'⟩ := hw d hdpos hdn hd (lt_of_not_ge h).le ρ hρ
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) hK.le).trans ha,
      hb'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hK.le)⟩

#print axioms gaussian_deficit_crossing_transition
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.WeakBondDeficit
