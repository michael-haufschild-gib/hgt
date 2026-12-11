import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhaseBoxes

/-! # Physical duration of the midpoint grid -/

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation
noncomputable section

/-- Time step that spends at most one fortieth of operator error. -/
def midpointGridMesh {N : ℕ} (H : selfAdjoint (Register N)) : ℝ := 1/(40*(1+‖H.val‖))

/-- Half the distance from the first to the last date in the midpoint grid. -/
def midpointWindowRadius {N : ℕ} (H : selfAdjoint (Register N)) (K : ℕ) : ℝ :=
  (((2^(16*(2^K/64))-1:ℕ):ℝ)*midpointGridMesh H)/2

private theorem room (K : ℕ) (hK : 32 ≤ K) : 128*(K+1)^2 ≤ 2^K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      _ ≤ 2*(128*(k+1)^2) := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
        ring_nf
        omega
      _ ≤ _ := by rw [pow_succ 2 k]; omega

private theorem radius_bound {K : ℕ} (H : selfAdjoint (Register K)) (hK : 32 ≤ K)
    (hnorm : ‖H.val‖ ≤ (K:ℝ)^2) :
    (2:ℝ)^(14*(2^K/64)) ≤ midpointWindowRadius H K := by
  let q := 2^K/64
  have hq : K ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    (le_trans (by nlinarith only [Nat.zero_le (K^2)] : K*64 ≤ 128*(K+1)^2) (room K hK))
  have hpow : 80*(1+K^2)+1 ≤ 2^(2*q) :=
    (le_trans (by nlinarith only [Nat.zero_le K,Nat.zero_le (K^2)] : 80*(1+K^2)+1 ≤ 128*(K+1)^2)
      (room K hK)).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hprice : 80*(1+‖H.val‖)+1 ≤ (2:ℝ)^(2*q) := by
    have hh : (80:ℝ)*(1+(K:ℝ)^2)+1 ≤ (2:ℝ)^(2*q) := by exact_mod_cast hpow
    linarith only [hnorm,hh]
  have hA : 1 ≤ (2:ℝ)^(14*q) := one_le_pow₀ (by norm_num)
  change (2:ℝ)^(14*q) ≤ (((2^(16*q)-1:ℕ):ℝ)*(1/(40*(1+‖H.val‖))))/2
  rw [Nat.cast_sub (show 1 ≤ 2^(16*q) from Nat.one_le_two_pow),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    show 16*q=14*q+2*q by omega,pow_add,mul_one_div]
  apply (le_div_iff₀ zero_lt_two).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hprice (zero_le_one.trans hA),hA]

/-- Almost every frozen chain has enough physical time in the midpoint
grid for a radius doubly exponential in the number of qubits. -/
theorem gaussian_midpoint_window_radius :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      (2:ℝ)^(14*(2^K/64)) ≤ midpointWindowRadius H K := by
  obtain ⟨C,_,hw⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  obtain ⟨m,hm⟩ := exists_nat_gt C
  filter_upwards [hw] with ω hω
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hω,eventually_ge_atTop m,
    eventually_ge_atTop 32] with k hn hlarge hk
  intro K H
  apply radius_bound H (by dsimp only [K]; omega)
  have hC : C ≤ (K:ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ K by dsimp only [K]; omega))
  exact hn.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg K))

#print axioms gaussian_midpoint_window_radius
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
