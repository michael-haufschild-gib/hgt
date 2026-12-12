import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Occupation

/-! # A continuum of record lengths starting at a singly exponential date -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
open FiniteDates SharpOccupation
noncomputable section

/-- At each truncated order the orbit is tested against the entire
circuit family, on every translate of a long enough interval. -/
def profile {K : ℕ} (H : selfAdjoint (Register K)) (d : ℕ) (U : ℝ) : Prop :=
  ∀ s ≤ allowance K d, ∀ ε ≤ (11/80:ℝ), ∀ u T : ℝ, U ≤ T →
    volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(d+d/8)*T

theorem profile.mono {K : ℕ} {H : selfAdjoint (Register K)} {d e : ℕ} {U W : ℝ}
    (h : profile H d U) (he : e ≤ d) (hU : 0 ≤ U) (hu : U ≤ W) : profile H e W := by
  intro s hs ε hε u T hT
  apply (h s (hs.trans (Nat.div_le_div_right he)) ε hε u T (hu.trans hT)).trans
  apply mul_le_mul_of_nonneg_right _ (hU.trans (hu.trans hT))
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem curve_test : ∀ᶠ K : ℕ in atTop, ∀ d : ℕ, depth K ≤ d → d ≤ K →
    ∀ H : selfAdjoint (Register K), rich d H.2.isHermitian.eigenvalues (radius K d^19) →
      profile H d ((K:ℝ)^(160*d)) := by
  obtain ⟨F,_,hf⟩ := scalar_net
  filter_upwards [depth_large.eventually (eventually_ge_atTop (128*(F.card+1)))] with K hk
  intro d hd he H h s hs ε hε u T hT
  have hp : 0 < K := by omega
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hr := radius_pos hp d
  have hpay := truncated_record (by omega : 3 ≤ K) (by omega : 0 < d) hT
  exact (tube_bound H (by omega) (pow_pos hr 19) h F hf s hε u T ht hpay).trans
    (mul_le_mul_of_nonneg_right (entropy_bound (hk.trans hd) he hs) ht.le)

private theorem round_up {K d : ℕ} (hK : 4 ≤ K) (hd : depth K ≤ d) (he : d ≤ K) :
    ∃ j < Nat.log 2 K, d ≤ tier K j ∧ tier K j ≤ 2*d := by
  let L := Nat.log 2 K
  let b := depth K
  have hl : 0 < L := Nat.log_pos (by norm_num) (by omega)
  have hb : 0 < b := Nat.succ_pos _
  have hlt : d < L*b := he.trans_lt (Nat.lt_mul_div_succ K hl)
  refine ⟨d/b,(Nat.div_lt_iff_lt_mul hb).mpr hlt,le_min he (Nat.lt_mul_div_succ d hb).le,?_⟩
  apply (min_le_right K _).trans
  change b*(d/b+1) ≤ 2*d
  rw [mul_add,mul_one,two_mul]
  exact Nat.add_le_add (Nat.mul_div_le _ _) hd

/-- The spectral tests hold simultaneously, allowing the record length
and the gate budget to be chosen after observing the disorder. -/
theorem gaussian_curve :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      profile H (depth K) ((2:ℝ)^(480*K)) ∧
        ∀ d ∈ Icc (depth K) K, profile H d ((K:ℝ)^(320*d)) := by
  filter_upwards [gaussian_tiers] with ω hw
  filter_upwards [hw,(tendsto_add_atTop_nat 3).eventually curve_test,
    eventually_ge_atTop 1] with k hk htest h₁ K H
  have hK : 4 ≤ K := by unfold K; omega
  have hall (j) (hj : j < Nat.log 2 K) : profile H (tier K j) ((K:ℝ)^(160*tier K j)) := by
    obtain ⟨hl,hu,_⟩ := tier_bounds hK j
    exact htest _ hl hu H (hk j hj)
  constructor
  · have h₀ := hall 0 (Nat.log_pos (by norm_num) (by omega))
    rw [tier,zero_add,mul_one,min_eq_right (depth_bounds hK).1] at h₀
    exact h₀.mono le_rfl (by positivity) (horizon_le hK)
  · rintro d ⟨hd,he⟩
    obtain ⟨j,hj,hl,hu⟩ := round_up hK hd he
    exact (hall j hj).mono hl (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) (by omega))

/-- Explicit occupation bound at an exponential horizon. -/
theorem gaussian_exponential_records :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let d := K/Nat.log 2 K+1
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      ∀ s ≤ d/(4096*(Nat.log 2 K+1)), ∀ ε ≤ (11/80:ℝ), ∀ u T : ℝ, (2:ℝ)^(480*K) ≤ T →
        volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(d+d/8)*T := by
  filter_upwards [gaussian_curve] with ω hw
  filter_upwards [hw] with k hk
  exact hk.1

#print axioms gaussian_curve
#print axioms gaussian_exponential_records
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
