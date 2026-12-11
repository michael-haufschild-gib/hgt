import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitDeletionBound

/-! # Interaction mass required to move a supported observable -/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Startup.ObservableSupport
noncomputable section

abbrev Register (K : ℕ) := Matrix (Fin K→Bool) (Fin K→Bool) ℂ

/-- Removing every Hamiltonian term that touches S leaves the observable
fixed. The two propagator errors cost twice the deleted interaction mass. -/
theorem incident_motion {n : ℕ} (u : PathShell n) (t : ℝ) (S : Finset (Fin (n+2)))
    (A : Register (n+2)) (hA : IsSiteSupported S A) :
    let U := unitaryEvolution (pathHamiltonian u) t
    ‖U*A-A*U‖^2 ≤ 84*t^2*‖u‖^2*S.card*‖A‖^2 := by
  intro U
  let J := pathHamiltonianOnSites Sᶜ u
  let V := unitaryEvolution J t
  have hc : Commute V A := commute_of_isSiteSupported_disjoint disjoint_compl_left
    (isSiteSupported_unitaryEvolution (pathHamiltonianOnSites_isSiteSupported Sᶜ u) t) hA
  have he : U*A-A*U=(U-V)*A-A*(U-V) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,hc.eq]
    abel
  have hd : ‖U-V‖ ≤ |t| * ‖pathHamiltonian u-J‖ :=
    norm_unitaryEvolution_sub_le _ _ (isSelfAdjoint_pathHamiltonian u) (isSelfAdjoint_pathHamiltonianOnSites Sᶜ u) t
  have h₁ : ‖U*A-A*U‖ ≤ 2*(|t| * ‖pathHamiltonian u-J‖)*‖A‖ := calc
    _ ≤ ‖(U-V)*A‖+‖A*(U-V)‖ := he ▸ norm_sub_le _ _
    _ ≤ ‖U-V‖*‖A‖+‖A‖*‖U-V‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ = 2*‖U-V‖*‖A‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (norm_nonneg _)
  have h₂ := path_idle_deletion_norm_sq S u
  calc
    _ ≤ (2*(|t| * ‖pathHamiltonian u-J‖)*‖A‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ _
    _ = (4*t^2*‖A‖^2)*‖pathHamiltonian u-J‖^2 := by rw [mul_pow,mul_pow,mul_pow,sq_abs]; ring
    _ ≤ (4*t^2*‖A‖^2)*(21*(S.card:ℝ)*‖u‖^2) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

#print axioms incident_motion
end
end GaloisForLFunctions.HTGeometry.Startup.ObservableSupport
