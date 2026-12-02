import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.PhaseTail
import GaloisForLFunctions.HTGeometry.MatrixRankSubadditive

/-! # The exact rank price of a spectral tail at positive operator tolerance -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Inverting only the diagonal entries strictly outside the error ball
turns any admissible perturbation into an invertible completion. -/
theorem tail_le_rank (d : I→ℂ) (R : Mat I) {e : ℝ} (he : 0≤e) (hf : ‖diagonal d-R‖≤e) :
    (univ.filter fun i => e < ‖d i‖).card ≤ R.rank := by
  classical
  let S := univ.filter fun i => e < ‖d i‖
  let j (i : I) : ℂ := if i∈S then (d i)⁻¹ else 0
  let q (i : I) : ℂ := if i∈S then 0 else 1
  let J := diagonal j
  have hsmall : ‖(e:ℂ) • j‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    by_cases hi : i∈S
    · have h := (mem_filter.mp hi).2
      simpa only [Pi.smul_apply,j,if_pos hi,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg he,norm_inv,←div_eq_mul_inv] using (div_lt_one (he.trans_lt h)).mpr h
    · simp [j,hi]
  have hbound : ‖J*(diagonal d-R)‖ < 1 := by
    have h := (norm_mul_le J (diagonal d-R)).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg J))
    rw [show ‖J‖*e=‖(e:ℂ) • j‖ by
      dsimp only [J]
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,Matrix.l2_opNorm_diagonal,mul_comm]] at h
    exact h.trans_lt hsmall
  have hcomp : 1-J*diagonal d=diagonal q := by
    change 1-diagonal j*diagonal d=_
    rw [diagonal_mul_diagonal,←diagonal_one,diagonal_sub]
    congr 1
    funext i
    by_cases hi : i∈S
    · have hne : d i≠0 := norm_pos_iff.mp (he.trans_lt (mem_filter.mp hi).2)
      simp [j,q,hi,hne]
    · simp [j,q,hi]
  have hunit := Matrix.rank_of_isUnit _ (isUnit_one_sub_of_norm_lt_one hbound)
  have hid : 1-J*(diagonal d-R)=diagonal q+J*R := by rw [mul_sub,←hcomp]; abel
  rw [hid] at hunit
  have hq : (diagonal q).rank=(Sᶜ).card := by
    rw [Matrix.rank_diagonal,Fintype.card_subtype]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_compl]
    by_cases hi : i∈S <;> simp [q,hi]
  have hh := (rank_add_le_rank_add_rank (diagonal q) (J*R)).trans
    (Nat.add_le_add_left (Matrix.rank_mul_le_right J R) _)
  rw [hunit,hq,Finset.card_compl] at hh
  change S.card≤R.rank
  have hs : S.card≤Fintype.card I := S.card_le_univ
  omega

/-- Rank correction is possible exactly when at most that many spectral
displacements lie strictly above the prescribed tolerance. -/
theorem corrected_diagonal_iff [Nonempty I] (V : unitary (Mat I)) (z : I→ℂ) (r : ℕ) {e : ℝ} (he : 0≤e) :
    (∃ R : Mat I, R.rank≤r ∧ ‖(1-V.val*diagonal z*star V.val)-R‖≤e) ↔
      (univ.filter fun i => e < ‖1-z i‖).card≤r := by
  constructor
  · rintro ⟨R,hR,hf⟩
    let Q := star V.val*R*V.val
    have hq : Q.rank≤r := (rank_mul_le_left (star V.val*R) V.val).trans ((rank_mul_le_right _ R).trans hR)
    apply (tail_le_rank (fun i => 1-z i) Q he ?_).trans hq
    rw [←l2_opNorm_unitary_conj_eq V.2,mul_sub,sub_mul,
      ←Matrix.diagonal_sub (fun _ : I => (1:ℂ)) z,Matrix.diagonal_one,mul_sub,sub_mul,mul_one]
    have hV := (Unitary.mem_iff.mp V.2).2
    have hid : V.val*Q*star V.val=R := by
      simp only [Q,mul_assoc,←mul_assoc V.val (star V.val),hV,one_mul,mul_one]
    rwa [hid,hV]
  · intro h
    obtain ⟨R,hr,hR⟩ := SpectralApproximation.truncate_displacement V z he
    exact ⟨R,hR.trans h,hr⟩

#print axioms corrected_diagonal_iff
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
