import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadPlateau.SpreadOccupation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.SiteAverage

/-!
# Arithmetic of low-spread dates

The inverse of a unitary of spread R has spread R: if V σ V* acts within distance R of w for
every Pauli matrix σ of w, it commutes with every operator acting farther than R from w, so
V* Y V commutes with the Pauli matrices of every site farther than R from the support of Y,
and an operator commuting with the Pauli matrices of every site off T acts on T.

Write D(R, ε) for the dates at which some unitary of spread R is within ε of U_t up to a
phase. The group law U_{s+s'} = U_s U_{s'}, U_{-s} = U_s* and the additivity of spreads give

  D(R, ε) + D(R', ε') ⊆ D(R + R', ε + ε'),   -D(R, ε) ⊆ D(R, ε).

So the lag between two low-spread dates is a low-spread date, and around a date of spread R
every date s + τ has spread at least that of |τ| at the summed error, less R.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.RenewedGrowth
open UntouchedSites SpreadPlateau SharpOccupation
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

section Inverse
variable {K : ℕ}

/-- **Inverses keep the spread.** -/
theorem hasSpread_star {R : ℕ} {V : Reg K} (hV : V ∈ unitary (Reg K)) (h : HasSpread R V) :
    HasSpread R (star V) := by
  intro S Y hY
  rw [star_star]
  refine TwoSidedCone.isSiteSupported_of_commute fun w hw a => ?_
  have hW := h {w} (spin w a) (TwoSidedCone.spin_supported w a)
  -- the image of a Pauli matrix of w acts within distance R of w, away from S
  have hdisj : Disjoint (thicken R {w}) S := by
    rw [Finset.disjoint_left]
    intro v hv hvS
    obtain ⟨s, hs, h1, h2⟩ := mem_thicken.mp hv
    rw [Finset.mem_singleton] at hs
    rw [hs] at h1 h2
    exact hw (mem_thicken.mpr ⟨v, hvS, h2, h1⟩)
  have hc : Commute (V*spin w a*star V) Y := commute_of_isSiteSupported_disjoint hdisj hW hY
  have h1 : star V*V = 1 := Unitary.star_mul_self_of_mem hV
  show star V*Y*V*spin w a = spin w a*(star V*Y*V)
  calc star V*Y*V*spin w a = star V*(Y*(V*spin w a*star V))*V := by
        simp only [mul_assoc, h1, mul_one]
    _ = star V*(V*spin w a*star V*Y)*V := by rw [← hc.eq]
    _ = spin w a*(star V*Y*V) := by simp only [← mul_assoc, h1, one_mul]

end Inverse

section Laws
variable {n : ℕ} (H : selfAdjoint (Register n))

theorem evolution_add (s t : ℝ) :
    unitaryEvolution H.val (s+t) = unitaryEvolution H.val s*unitaryEvolution H.val t := by
  let _ : NormedAlgebra ℚ (Register n) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold unitaryEvolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

theorem evolution_neg (s : ℝ) :
    unitaryEvolution H.val (-s) = star (unitaryEvolution H.val s) := by
  have hu := unitaryEvolution_mem_unitary H.2 s
  have h0 : unitaryEvolution H.val (-s)*unitaryEvolution H.val s = 1 := by
    rw [← evolution_add, neg_add_cancel]
    unfold unitaryEvolution
    rw [zero_smul, NormedSpace.exp_zero]
  calc unitaryEvolution H.val (-s)
      = unitaryEvolution H.val (-s)*(unitaryEvolution H.val s*star (unitaryEvolution H.val s)) := by
        rw [Unitary.mul_star_self_of_mem hu, mul_one]
    _ = star (unitaryEvolution H.val s) := by rw [← mul_assoc, h0, one_mul]

/-- **Sum law.** Fits multiply: D(R, ε) + D(R', ε') ⊆ D(R + R', ε + ε'). -/
theorem add_mem_spreadVisitSet {R R' : ℕ} {ε ε' s s' : ℝ} (hs : s ∈ spreadVisitSet H R ε)
    (hs' : s' ∈ spreadVisitSet H R' ε') : s+s' ∈ spreadVisitSet H (R+R') (ε+ε') := by
  obtain ⟨c, hc, V, hVu, hVs, hV⟩ := hs
  obtain ⟨c', hc', V', hVu', hVs', hV'⟩ := hs'
  refine ⟨c*c', by rw [norm_mul, hc, hc', one_mul], V*V', mul_mem hVu hVu', hVs.mul hVs', ?_⟩
  have hu' := unitaryEvolution_mem_unitary H.2 s'
  have e : unitaryEvolution H.val (s+s')-(c*c') • (V*V') =
      (unitaryEvolution H.val s-c • V)*unitaryEvolution H.val s' +
        (c • V)*(unitaryEvolution H.val s'-c' • V') := by
    rw [evolution_add]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm c' c]
    abel
  rw [e]
  calc _ ≤ ‖(unitaryEvolution H.val s-c • V)*unitaryEvolution H.val s'‖ +
        ‖(c • V)*(unitaryEvolution H.val s'-c' • V')‖ := norm_add_le _ _
    _ = ‖unitaryEvolution H.val s-c • V‖ + ‖unitaryEvolution H.val s'-c' • V'‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ hu', Matrix.smul_mul, norm_smul, hc, one_mul,
          CStarRing.norm_mem_unitary_mul _ hVu]
    _ ≤ ε+ε' := add_le_add hV hV'

/-- **Reflection law.** -D(R, ε) ⊆ D(R, ε). -/
theorem neg_mem_spreadVisitSet {R : ℕ} {ε s : ℝ} (hs : s ∈ spreadVisitSet H R ε) :
    -s ∈ spreadVisitSet H R ε := by
  obtain ⟨c, hc, V, hVu, hVs, hV⟩ := hs
  refine ⟨star c, by rw [norm_star, hc], star V, Unitary.star_mem hVu, hasSpread_star hVu hVs, ?_⟩
  rw [evolution_neg, ← star_smul, ← star_sub, norm_star]
  exact hV

/-- **Lag law.** The lag between two low-spread dates is a low-spread date. -/
theorem sub_mem_spreadVisitSet {R R' : ℕ} {ε ε' s s' : ℝ} (hs : s ∈ spreadVisitSet H R ε)
    (hs' : s' ∈ spreadVisitSet H R' ε') : s'-s ∈ spreadVisitSet H (R'+R) (ε'+ε) := by
  rw [sub_eq_add_neg]
  exact add_mem_spreadVisitSet H hs' (neg_mem_spreadVisitSet H hs)

/-- Around a fit of spread R at s, a fit of spread r at s + τ makes |τ| a fit of spread r + R
at the summed error. -/
theorem abs_mem_spreadVisitSet {R r : ℕ} {ε ε' s τ : ℝ} (hs : s ∈ spreadVisitSet H R ε)
    (hsτ : s+τ ∈ spreadVisitSet H r ε') : |τ| ∈ spreadVisitSet H (r+R) (ε'+ε) := by
  have h := sub_mem_spreadVisitSet H hs hsτ
  rw [add_sub_cancel_left] at h
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact h
  · rw [abs_of_nonpos hτ]
    exact neg_mem_spreadVisitSet H h

end Laws

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.RenewedGrowth
