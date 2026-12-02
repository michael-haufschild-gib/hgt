import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ReadingArcs

/-! # How many phase readings can a low-rank correction spoil? -/

open Matrix Complex Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat := Matrix I I ℂ

/-- Image of one computational basis vector. -/
def colVec (A : Mat (I:=I)) (i : I) : EuclideanSpace ℂ I :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=I) A (EuclideanSpace.single i 1)

omit [Nonempty I] in
theorem col_re (A : Mat (I:=I)) (i : I) :
    ‖colVec A i‖^2=((star A*A) i i).re := by
  change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=I) A (WithLp.toLp 2 (Pi.single i (1:ℂ)))‖^2=_
  rw [Matrix.toEuclideanCLM_toLp,Matrix.mulVec_single_one,EuclideanSpace.norm_sq_eq]
  simp only [Matrix.col_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]

omit [Nonempty I] in
private theorem col_le (A : Mat (I:=I)) (i : I) : ‖colVec A i‖≤‖A‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=I) A).le_opNorm (EuclideanSpace.single i 1)
  simpa only [colVec,PiLp.norm_single,norm_one,mul_one,Matrix.l2_opNorm_toEuclideanCLM] using h

/-- The squared column lengths sum to at most rank times squared spectral norm. -/
theorem column_mass (A : Mat (I:=I)) : ∑ i, ‖colVec A i‖^2≤(A.rank:ℝ)*‖A‖^2 := by
  classical
  let G := star A*A
  have hG : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let S := univ.filter fun i => hG.eigenvalues i≠0
  have hs : S.card=G.rank := by
    rw [hG.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have htrace : ∑ i, ‖colVec A i‖^2=∑ i, hG.eigenvalues i := by
    simp_rw [col_re]
    change (∑ i, (G i i).re)=_
    rw [←Complex.re_sum]
    change G.trace.re=_
    rw [hG.trace_eq_sum_eigenvalues,Complex.re_sum]
    rfl
  have hnorm (i : I) : hG.eigenvalues i≤‖A‖^2 := by
    have h := (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem (hG.eigenvalues_mem_spectrum_real i))
    simpa only [G,CStarRing.norm_star_mul_self,pow_two] using h
  rw [htrace,←Finset.sum_filter_ne_zero]
  calc ∑ i∈S, hG.eigenvalues i ≤ ∑ _i∈S, ‖A‖^2 := Finset.sum_le_sum fun i _ => hnorm i
       _ = (G.rank:ℝ)*‖A‖^2 := by rw [sum_const,nsmul_eq_mul,hs]
       _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Matrix.rank_mul_le_right ..)) (sq_nonneg _)

/-- Outside at most rank times (norm / threshold) squared coordinates, the
rank correction costs only the threshold in the physical column error. -/
theorem trimmed_column_fit (A B R : Mat (I:=I)) {e δ : ℝ} (hδ : 0≤δ)
    (hf : ‖A-B-R‖≤e) : ∃ S : Finset I, (S.card:ℝ)*δ^2≤(R.rank:ℝ)*‖R‖^2 ∧
      ∀ i∉S, ‖colVec (A-B) i‖≤e+δ := by
  classical
  let S := univ.filter fun i => δ<‖colVec R i‖
  refine ⟨S,?_,?_⟩
  · calc (S.card:ℝ)*δ^2 = ∑ _i∈S, δ^2 := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ ∑ i∈S, ‖colVec R i‖^2 := sum_le_sum fun _ hi => pow_le_pow_left₀ hδ (mem_filter.mp hi).2.le _
         _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans (column_mass R)
  · intro i hi
    have hsmall := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have he : colVec (A-B) i=colVec (A-B-R) i+colVec R i := by
      simp only [colVec,map_sub,_root_.sub_apply,sub_add_cancel]
    rw [he]
    exact (norm_add_le ..).trans (add_le_add ((col_le _ i).trans hf) hsmall)

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
