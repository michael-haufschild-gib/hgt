import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.LaboratorySpin
import GaloisForLFunctions.HTGeometry.LinearAlgebra.BlockTriangularRank
import GaloisForLFunctions.HTGeometry.MatrixRankSubadditive
import GaloisForLFunctions.HTGeometry.PauliTwoLocalLabels
import GaloisForLFunctions.HTGeometry.PauliCommutatorReturnTubeLaw

/-! # Rank separation of the physical evolutions after a longitudinal field change -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- Reversing the column sectors puts the two spin-flip blocks of
the commutator on its diagonal. Their image dimensions add. -/
private theorem spin_ranks {N : ℕ} (U : Reg (N+1)) (v : Fin (N+1)) :
    let Z := finitePauliMatrix (pauliZLabel v)
    let B (a b : Bool) := U.submatrix (sector v a) (sector v b)
    (B false true).rank+(B true false).rank≤(U*Z-Z*U).rank := by
  intro Z B
  let row := Sum.elim (sector v false) (sector v true)
  let col := Sum.elim (sector v true) (sector v false)
  have hz : Z=diagonal (fun x => zSign (x v)) := by
    ext x y
    exact finitePauliMatrix_pauliZLabel v x y
  have hs (b : Bool) (i : Fin (2^N)) : sector v b i v=b := Fin.insertNth_apply_same ..
  have hsub : (U*Z-Z*U).submatrix row col=
      fromBlocks ((-2:ℂ) • B false true) 0 0 ((2:ℂ) • B true false) := by
    ext i j
    cases i <;> cases j <;> simp [hz,row,col,B,Matrix.submatrix_apply,mul_diagonal,diagonal_mul,hs,zSign] <;> ring
  have h := diagonal_rank_le_fromBlocks_zero_upper ((-2:ℂ) • B false true) 0 ((2:ℂ) • B true false)
  rw [←hsub,rank_smul_eq (by norm_num : (-2:ℂ)≠0),rank_smul_eq (by norm_num : (2:ℂ)≠0)] at h
  exact h.trans (rank_submatrix_le _ row col)

private theorem commutator_rank {I : Type*} [Fintype I] [DecidableEq I] (U H B : Matrix I I ℂ)
    (hb : Commute B H) : (U*H-H*U).rank≤(U-B).rank+(U-B).rank := by
  have he : U*H-H*U=(U-B)*H+(-H)*(U-B) := by
    rw [sub_mul,neg_mul,mul_sub,hb.eq]
    abel
  rw [he]
  exact (rank_add_le_rank_add_rank ..).trans (Nat.add_le_add (rank_mul_le_left ..) (rank_mul_le_right ..))

/-- At every nonzero date of the sampled chain, changing any one onsite
longitudinal field separates the evolution in rank from the entire
commutant of the perturbed generator. -/
theorem gaussian_field_change_commutant_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      ∀ t : ℝ, t≠0 → ∀ v : Fin (k+3), ∀ d : ℝ, d≠0 →
        let G := H+(d:ℂ) • finitePauliMatrix (onsiteWord v 2)
        ∀ B : Reg (k+3), Commute B G → 2^(k+2)≤(unitaryEvolution H t-B).rank+1 := by
  filter_upwards [gaussian_all_date_spin_transfer] with ω hw k H t ht v d hd G B hB
  let U := unitaryEvolution H t
  let Z := finitePauliMatrix (pauliZLabel v)
  have he : U*G-G*U=(d:ℂ) • (U*Z-Z*U) := by
    change U*(H+(d:ℂ) • Z)-(H+(d:ℂ) • Z)*U=_
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,unitaryEvolution_commutes_generator H t]
    abel
  have hr := commutator_rank U G B hB
  rw [he,rank_smul_eq (Complex.ofReal_ne_zero.mpr hd)] at hr
  have hs := (spin_ranks U v).trans hr
  have h₁ := hw k t ht v false
  have h₂ := hw k t ht v true
  change 2^(k+2)≤(U.submatrix (sector v false) (sector v true)).rank+1 at h₁
  change 2^(k+2)≤(U.submatrix (sector v true) (sector v false)).rank+1 at h₂
  change (U.submatrix (sector v false) (sector v true)).rank +
    (U.submatrix (sector v true) (sector v false)).rank ≤ (U-B).rank+(U-B).rank at hs
  change 2^(k+2)≤(U-B).rank+1
  omega

/-- Both dates and their relative phase can be selected after the field change. -/
theorem gaussian_field_change_orbit_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      ∀ t : ℝ, t≠0 → ∀ v : Fin (k+3), ∀ d : ℝ, d≠0 → ∀ s : ℝ, ∀ z : ℂ,
        2^(k+2)≤(unitaryEvolution H t-z • unitaryEvolution (H+(d:ℂ) • finitePauliMatrix (onsiteWord v 2)) s).rank+1 := by
  filter_upwards [gaussian_field_change_commutant_rank] with ω hw k H t ht v d hd s z
  let G := H+(d:ℂ) • finitePauliMatrix (onsiteWord v 2)
  have hc : Commute (unitaryEvolution G s) G := (unitaryEvolution_commutes_generator G s).symm
  exact hw k t ht v d hd _ (hc.smul_left z)

#print axioms gaussian_field_change_orbit_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
