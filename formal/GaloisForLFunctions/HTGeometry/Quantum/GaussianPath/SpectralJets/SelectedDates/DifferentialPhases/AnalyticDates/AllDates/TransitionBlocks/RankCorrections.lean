import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.LaboratorySpin

/-! # Rank price of correcting a spin-preserving frame -/

open Matrix MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
noncomputable section

private theorem block_price {I J : Type*} [Fintype I] [Fintype J]
    (a b : J → I) (X Y : Matrix I I ℂ) :
    (X.submatrix a b).rank ≤ (X-Y).rank+(Y.submatrix a b).rank := by
  have h : X.submatrix a b = (X-Y).submatrix a b + Y.submatrix a b := by
    ext i j
    exact (sub_add_cancel (X (a i) (b j)) _).symm
  rw [h]
  exact (rank_add_le_rank_add_rank ..).trans (Nat.add_le_add_right (rank_submatrix_le ..) _)

private theorem factor_price {I : Type*} [Fintype I] [DecidableEq I]
    (L B R : Matrix I I ℂ) (u v : ℂ) :
    (L*B*R-(u*v) • B).rank ≤ (L-u • 1).rank+(R-v • 1).rank := by
  have h : L*B*R-(u*v) • B = (L-u • 1)*(B*R)+(u • B)*(R-v • 1) := by
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      smul_smul,mul_assoc,mul_comm v u]
    abel
  rw [h]
  exact (rank_add_le_rank_add_rank ..).trans (Nat.add_le_add (rank_mul_le_left ..) (rank_mul_le_right ..))

/-- At every nonzero date the two independent frame corrections, the
remaining matrix error and the reference spin-transfer block together
account for all but one dimension of either spin sector. -/
theorem gaussian_all_date_rank_corrections :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, ∀ t : ℝ, t≠0 →
      let U := unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) t
      ∀ (i : Fin (k+3)) (b : Bool) (L B R : Register (k+3)) (u v : ℂ),
        2^(k+2) ≤ (U-L*B*R).rank+(L-u • 1).rank+(R-v • 1).rank+
          (B.submatrix (sector i b) (sector i (!b))).rank+1 := by
  filter_upwards [gaussian_all_date_spin_transfer] with ω h k t ht
  intro U i b L B R u v
  let a := sector i b
  let c := sector i (!b)
  have h₁ := block_price a c U (L*B*R)
  have h₂ := block_price a c (L*B*R) ((u*v) • B)
  have hs : (((u*v) • B).submatrix a c).rank ≤ (B.submatrix a c).rank :=
    rank_smul_le (u*v) (B.submatrix a c)
  have h₃ := factor_price L B R u v
  have hp : 2^(k+2) ≤ (U.submatrix a c).rank+1 := h k t ht i b
  change _ ≤ _+_+_+(B.submatrix a c).rank+1
  omega

#print axioms gaussian_all_date_rank_corrections
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
