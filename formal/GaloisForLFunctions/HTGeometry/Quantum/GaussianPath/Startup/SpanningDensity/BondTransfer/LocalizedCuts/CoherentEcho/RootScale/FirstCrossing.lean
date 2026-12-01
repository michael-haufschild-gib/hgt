import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.CoherentEcho.RootScale.PhysicalBand
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.CrossingDates.SmallDeficits.InitialWindow
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.CrossingDates.AfterVisit.Bracket

/-! # Matching inverse-square-root first-passage bounds around one sweep -/

open Real MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
open WeakBondDeficit
noncomputable section

private abbrev frozen (ω : PathPauliDisorder) (n : ℕ) :
    selfAdjoint (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ) :=
  ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩

/-- One date at an inverse-square-root lag excludes all budgets up to
a fixed fraction above one sweep, on the same frozen chain. -/
theorem gaussian_root_scale_observation :
    ∃ b>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      ∃ t∈Icc (0:ℝ) 1, N*t^2=A ∧ ∀ k : ℕ, (k:ℝ)≤(1+b)*N →
        1/4<orbitCircuitDistance (frozen ω n) k t := by
  obtain ⟨b,hb,A,hA,hband⟩ := gaussian_root_scale_gate_band
  refine ⟨b,hb,A,hA,?_⟩
  filter_upwards [hband] with ω hw
  filter_upwards [hw,eventually_ge_atTop ⌈A⌉₊] with n hn hk
  intro N
  have hN : 0<N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hAN : A≤N := (Nat.le_ceil A).trans (Nat.cast_le.mpr (show ⌈A⌉₊≤n+1 by omega))
  let t := √(A/N)
  have hdiv := div_pos hA hN
  have ht : 0<t := sqrt_pos.mpr hdiv
  have ht₂ : t^2=A/N := sq_sqrt hdiv.le
  have ht₁ : t≤1 := by
    by_contra! h
    exact ((div_le_one hN).mpr hAN).not_gt (ht₂ ▸ one_lt_pow₀ h (by decide : 2≠0))
  have heq : N*t^2=A := (mul_comm ..).trans ((eq_div_iff hN.ne').mp ht₂)
  refine ⟨t,⟨ht.le,ht₁⟩,heq,fun k hcount => lt_of_not_ge (fun h => hcount.not_gt ?_)⟩
  exact hn t ⟨ht,ht₁⟩ heq.ge k ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr h)

/-- From any one-tenth visit, charge the incoming gates on both sides.
If the remaining budget misses O(K^(11/20)) bonds and the combined
budget lies below a fixed fractional excess, the first robust crossing
has lag Θ(K⁻¹⁄²), uniformly over the visit and the crossing level. -/
theorem gaussian_one_sweep_first_passage {Q : ℝ} (hQ : 0<Q) :
    ∃ b>(0:ℝ), ∃ L>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      let K : ℝ := (n+2:ℕ)
      ∀ (v : ℝ) (r j : ℕ), r≤j → ((n+1-(j-r):ℕ):ℝ)^20≤Q*K^11 → ((r+j:ℕ):ℝ)≤(1+b)*N →
        HasProjectiveCircuitApproximation (n+2) (1/10) r (unitaryEvolution (frozen ω n).val v) →
        ∀ ρ∈Icc (9/80:ℝ) (1/8), ∃ τ : ℝ,
          IsLeast {t : ℝ | 0≤t ∧ ρ≤orbitCircuitDistance (frozen ω n) j (v+t)} τ ∧
          orbitCircuitDistance (frozen ω n) j (v+τ)=ρ ∧ L<K*τ^2 ∧ N*τ^2≤A := by
  obtain ⟨b,hb,A,hA,hband⟩ := gaussian_root_scale_observation
  obtain ⟨l,hl,hlow⟩ := gaussian_small_deficit_window hQ (by norm_num : (0:ℝ)<1/160)
  refine ⟨b,hb,l,hl,A,hA,?_⟩
  filter_upwards [hband,hlow] with ω hw hs
  filter_upwards [hw,hs] with n hn hs
  intro N K v r j hr hd hcount hv ρ hρ
  obtain ⟨t,ht,ht₂,hh⟩ := hn
  let d := n+1-(j-r)
  have hlow := hs d hd
  obtain ⟨τ,hm,he,hτ,hu⟩ := shifted_first_crossing (frozen ω n) hv
    (show r+(n+1-d)≤j by dsimp only [d]; omega) (le_rfl : r+j≤r+j) hρ ht.1 (hh _ hcount).le
    (fun u => K*u^2≤l) (by simpa only [zero_pow (by decide : 2≠0),mul_zero] using hl.le) (fun u _ hu => hlow u hu)
  exact ⟨τ,hm,he,lt_of_not_ge hτ,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1.1 hu 2) (Nat.cast_nonneg _)).trans_eq ht₂⟩

#print axioms gaussian_one_sweep_first_passage
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
