import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.SpectralFlags
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Ordered energy displacement in operator norm -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev basis {A : Matrix I I ℂ} (h : A.IsHermitian) :=
  (isSymmetric_toEuclideanLin_iff.mpr h).eigenvectorBasis finrank_euclideanSpace

private theorem total_weight {A : Matrix I I ℂ} (h : A.IsHermitian) (x : EuclideanSpace ℂ I) :
    (∑ i, ‖(basis h).repr x i‖^2)=‖x‖^2 := by
  simpa only [OrthonormalBasis.repr_apply_apply] using (basis h).sum_sq_norm_inner_right x

private theorem expectation {A : Matrix I I ℂ} (h : A.IsHermitian) (x : EuclideanSpace ℂ I) :
    (inner ℂ x (toEuclideanCLM (n:=I) (𝕜:=ℂ) A x)).re=∑ i, h.eigenvalues₀ i*‖(basis h).repr x i‖^2 := by
  let b := basis h
  let T := toEuclideanCLM (n:=I) (𝕜:=ℂ) A
  rw [←b.sum_inner_mul_inner x (T x),Complex.re_sum]
  apply sum_congr rfl
  intro i _
  have hj : inner ℂ (b i) (T x)=(h.eigenvalues₀ i:ℂ)*inner ℂ (b i) x := by
    rw [←b.repr_apply_apply,←b.repr_apply_apply]
    exact (isSymmetric_toEuclideanLin_iff.mpr h).eigenvectorBasis_apply_self_apply finrank_euclideanSpace x i
  have hs : (inner ℂ x (b i)*inner ℂ (b i) x).re=‖inner ℂ (b i) x‖^2 := by
    rw [show (inner ℂ x (b i)*inner ℂ (b i) x).re=_ from inner_mul_symm_re_eq_norm (𝕜:=ℂ) x (b i),
      norm_mul,norm_inner_symm (𝕜:=ℂ) x (b i),sq]
  rw [hj,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hs,b.repr_apply_apply]

private theorem ordered_upper {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (j : Fin (Fintype.card I)) : hA.eigenvalues₀ j-hB.eigenvalues₀ j≤‖A-B‖ := by
  obtain ⟨x,hx,hhi,hlo⟩ := crossing_flags (basis hA) (basis hB) j
  let Φ := Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ)
  have high : hA.eigenvalues₀ j*‖x‖^2≤(inner ℂ x (Φ A x)).re := by
    rw [expectation hA x,←total_weight hA x,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i≤j
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hi) (sq_nonneg _)
    · simp [hhi i (lt_of_not_ge hi)]
  have low : (inner ℂ x (Φ B x)).re≤hB.eigenvalues₀ j*‖x‖^2 := by
    rw [expectation hB x,←total_weight hB x,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hi) (sq_nonneg _)
    · simp [hlo i (lt_of_not_ge hi)]
  have hh : (inner ℂ x (Φ A x)).re-(inner ℂ x (Φ B x)).re≤‖A-B‖*‖x‖^2 := by
    rw [←Complex.sub_re,←inner_sub_right,←_root_.sub_apply,←map_sub]
    have hn := (Complex.re_le_norm _).trans (norm_inner_le_norm x (Φ (A-B) x))
    have hu : ‖Φ (A-B) x‖≤‖A-B‖*‖x‖ := (Φ _).le_opNorm x
    exact hn.trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp (by
    rw [sub_mul]
    exact (sub_le_sub high low).trans hh)

/-- Each same-rank pair of Hermitian energies is within operator distance.
Rank is fixed independently of either matrix, including at degeneracies. -/
theorem ordered_displacement {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : I) : |hA.eigenvalues i-hB.eigenvalues i|≤‖A-B‖ := by
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm i
  apply abs_sub_le_iff.mpr
  exact ⟨ordered_upper hA hB j,(ordered_upper hB hA j).trans_eq (norm_sub_rev ..)⟩

#print axioms ordered_displacement
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
