import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.SpectatorCost.GeneratorApproximation

/-! # A low-rank operator approximant bounds the full Hermitian eigenvalue tail -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open _root_.Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A partial diagonal inverse converts the energetic coordinates into an identity
block. The complementary projector plus the normalized approximant is invertible. -/
private theorem diagonal_rank (E : I → ℝ) (G : Matrix I I ℂ) {r : ℝ} (hr : 0<r)
    (happrox : ‖diagonal (fun j => (E j:ℂ))-G‖≤r/2) :
    (univ.filter fun j => r < |E j|).card≤G.rank := by
  let S := univ.filter fun j => r < |E j|
  let d (j : I) : ℂ := if j∈S then (E j:ℂ)⁻¹ else 0
  let p (j : I) : ℂ := if j∈S then 1 else 0
  let q (j : I) : ℂ := if j∈S then 0 else 1
  let D := diagonal (fun j => (E j:ℂ))
  let C := diagonal d
  have hC : ‖C‖≤r⁻¹ := by
    rw [show C=diagonal d from rfl,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hr.le)).mpr
    intro j
    by_cases hj : j∈S
    · simpa only [d,if_pos hj,norm_inv,Complex.norm_real,Real.norm_eq_abs] using
        (inv_anti₀ hr (mem_filter.mp hj).2.le)
    · simpa only [d,if_neg hj,norm_zero] using inv_nonneg.mpr hr.le
  have hCD : C*D=diagonal p := by
    rw [show C=diagonal d from rfl,show D=diagonal (fun j => (E j:ℂ)) from rfl,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext j
    by_cases hj : j∈S
    · have hn : E j≠0 := abs_pos.mp (hr.trans (mem_filter.mp hj).2)
      simp only [d,p,if_pos hj,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn)]
    · simp only [d,p,if_neg hj,zero_mul]
  have hqp : diagonal q+diagonal p=1 := by
    rw [diagonal_add,←diagonal_one]
    apply congrArg diagonal
    funext j
    by_cases hj : j∈S <;> simp [p,q,hj]
  have he : 1-C*(D-G)=diagonal q+C*G := by rw [mul_sub,hCD,←hqp]; abel
  have hn : ‖C*(D-G)‖<1 := by
    have hh := (norm_mul_le C (D-G)).trans (mul_le_mul hC happrox (norm_nonneg _) (inv_nonneg.mpr hr.le))
    calc _ ≤ r⁻¹*(r/2) := hh
         _ = 1/2 := by field_simp
         _ < 1 := by norm_num
  have hU := Matrix.rank_of_isUnit _ (isUnit_one_sub_of_norm_lt_one hn)
  rw [he] at hU
  have hqcard : (diagonal q).rank = (univ \ S).card := by
    rw [rank_diagonal,Fintype.card_subtype]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    by_cases hj : j∈S <;> simp [q,hj]
  have hb := rank_add_le_rank_add_rank (diagonal q) (C*G)
  rw [hU,hqcard] at hb
  have hc := Matrix.rank_mul_le_right C G
  have hparts := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at hparts
  change S.card≤G.rank
  omega

/-- If a matrix of rank s approximates a Hermitian matrix to within r/2,
at most s eigenvalues have magnitude above r. -/
theorem hermitian_tail_count [Nonempty I] {H : Matrix I I ℂ} (h : H.IsHermitian) (G : Matrix I I ℂ)
    {r : ℝ} (hr : 0<r) (hclose : ‖H-G‖≤r/2) :
    (univ.filter fun j => r < |h.eigenvalues j|).card ≤ G.rank := by
  let V := h.eigenvectorUnitary
  let D := diagonal (fun j => (h.eigenvalues j:ℂ))
  let B := star V.val*G*V.val
  have hV : star V.val*V.val=1 := (Unitary.mem_iff.mp V.property).1
  have hD : star V.val*H*V.val=D := by
    rw [isHermitian_eq_conj_diagonal h]
    change star V.val*(V.val*D*star V.val)*V.val=D
    rw [←mul_assoc,←mul_assoc,hV,one_mul,mul_assoc,hV,mul_one]
  have hn : ‖D-B‖ = ‖H-G‖ := by
    rw [←hD,show B=star V.val*G*V.val from rfl,←sub_mul,←mul_sub]
    simpa only [star_star] using l2_opNorm_unitary_conj_eq (Unitary.star_mem V.property) (H-G)
  exact (diagonal_rank h.eigenvalues B hr (hn.trans_le hclose)).trans
    ((rank_mul_le_left ..).trans (rank_mul_le_right ..))

#print axioms hermitian_tail_count
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
