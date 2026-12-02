import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.PassiveFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.GaussianDeficit

/-! # Antipodal circuit error below one gate per two wires -/

open Finset MeasureTheory Filter Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open AntipodalError SpinPackets ThermodynamicEdges
open private phase_mem from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.Deletion
noncomputable section

/-- At every fixed density below one gate per two wires the best projective
operator distance tends to two at all vanishing dates beyond A/K.
The squared deficit is bounded linearly in the elapsed physical time. -/
theorem gaussian_half_density_deficit :
    ∀ ρ : ℝ, 2*ρ<1 → ∃ A>0, ∃ C>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := shellOperator (pathPauliDisorderShell ω n)
      ∀ (t : ℝ) (s : ℕ), A≤K*|t| → |t|≤1 → (s:ℝ)≤ρ*K →
        4-(orbitCircuitDistance H s t)^2≤C*|t| := by
  intro ρ hρ
  obtain ⟨A,hA,M,hM,B,hB,hh⟩ := passive_selection hρ
  let C := 42*B+2*(42*M)^2
  refine ⟨A,hA,C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn
  intro K H t s hdate h₁ hcost
  let u := pathPauliDisorderShell ω n
  let U := unitaryEvolution (pathHamiltonian u) |t|
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have ht := pos_of_mul_pos_right (hA.trans_le hdate) hK.le
  have hd : orbitCircuitDistance H s |t|=orbitCircuitDistance H s t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,orbitCircuitDistance_neg_time]
  obtain ⟨z,hz,Q,hQ,he⟩ := (hasProjectiveCircuitApproximation_iff_infDist U s
    (orbitCircuitDistance H s |t|)).mpr le_rfl
  let Y := z • Q.eval.val
  have hY : Y∈unitary _ := phase_mem Q.eval.2 hz
  have hcard : (Q.touchedSites.card:ℝ)≤2*(s:ℝ) := by
    exact_mod_cast Q.card_touchedSites_le.trans (Nat.mul_le_mul_left 2 hQ)
  obtain ⟨F,hF,hspan,hprice,hcoeff⟩ := hn Q.touchedSites |t| (by linarith only [hcard,hcost]) hdate h₁
  let v := incidentShell u F
  have hsup := IsSiteSupported.mono hF (Q.isSiteSupported_touchedSites.complex_smul z)
  have hdef := passive_floor u F |t| hM.le hcoeff ht hspan Y hY hsup
  let a := sqrt 21*‖v‖
  let b := 42*M
  have hsq : (a+b)^2≤2*a^2+2*b^2 := by nlinarith only [sq_nonneg (a-b)]
  have h₀ : a^2=21*‖v‖^2 := by dsimp only [a]; rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤21)]
  have htot : |t| *(a+b)^2≤C := by
    have h := mul_le_mul_of_nonneg_left hsq ht.le
    rw [h₀] at h
    change |t| *‖v‖^2≤B at hprice
    dsimp only [C,b] at h ⊢
    nlinarith only [h,hprice,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (42*M))]
  have hc : 4-(orbitCircuitDistance H s |t|)^2≤(deficit U Y)^2 := calc
    _ ≤ 4-‖U-Y‖^2 := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) he 2) _
    _ ≤ _ := by rw [deficit,sq_sqrt']; exact le_max_left _ _
  rw [hd] at hc
  apply hc.trans ((pow_le_pow_left₀ (sqrt_nonneg _) hdef 2).trans _)
  change (|t| *(a+b))^2≤C*|t|
  calc
    _ = (|t| *(a+b)^2)*|t| := by ring
    _ ≤ C*|t| := mul_le_mul_of_nonneg_right htot ht.le

#print axioms gaussian_half_density_deficit
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
