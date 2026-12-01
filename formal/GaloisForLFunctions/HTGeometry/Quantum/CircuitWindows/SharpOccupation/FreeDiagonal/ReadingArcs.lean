import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryDiagonal

/-! # Arc tests stable under errors in the diagonal readings -/

open Complex Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open private diagonal_overlap from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryDiagonal
noncomputable section

/-- Normalizing a noisy diagonal reading costs at most four times its
error in squared chord, provided the enlarged arc is shorter than a semicircle. -/
theorem reading_arc {z c y : ℂ} (hz : ‖z‖=1) (hc : ‖c‖≤1) {e δ : ℝ}
    (hfit : 2-2*(z*conj c).re≤e^2) (hd : ‖c-y‖≤δ) (he : e^2+4*δ<2) :
    ‖z-Complex.exp ((y.arg:ℂ)*Complex.I)‖^2≤e^2+4*δ := by
  let p := Complex.exp ((y.arg:ℂ)*Complex.I)
  have hp : ‖p‖=1 := Complex.norm_exp_ofReal_mul_I _
  let r := (z*conj p).re
  have hδ := (norm_nonneg _).trans hd
  have hy : ‖y‖≤1+δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub y c 0
    rw [sub_zero,sub_zero,norm_sub_rev y c] at h
    linarith only [h,hc,hd]
  have hdiff := Complex.re_le_norm (z*conj (c-y))
  rw [norm_mul,hz,one_mul,Complex.norm_conj,map_sub,mul_sub,Complex.sub_re] at hdiff
  have hread : (z*conj y).re=‖y‖*r := by
    have hh : z*conj y=(‖y‖:ℂ)*(z*conj p) := by
      conv_lhs => rw [←Complex.norm_mul_exp_arg_mul_I y]
      rw [map_mul,Complex.conj_ofReal]
      dsimp only [p]
      ring
    rw [hh,Complex.re_ofReal_mul]
  rw [hread] at hdiff
  have hr : 0≤r := by
    by_contra! hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg y) hn.le,hfit,hdiff,hd,he,hδ]
  have hr₁ : r≤1 := (Complex.re_le_norm _).trans_eq (by rw [norm_mul,hz,Complex.norm_conj,hp,one_mul])
  change ‖z-p‖^2≤_
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,hz,hp]
  change 1^2+1^2-2*r≤_
  linarith only [hfit,hdiff,hd,mul_le_mul_of_nonneg_right hy hr,mul_le_mul_of_nonneg_left hr₁ hδ]

/-- Every coordinate whose compressed reading is accurate restricts
the true eigenphase of a fitting unitary to the corresponding chord. -/
theorem unitary_reading_arc {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (z : I → ℂ) (hz : ∀ i, ‖z i‖=1) (W : Matrix I I ℂ) (hW : W∈unitary _) {e δ : ℝ}
    (hf : ‖diagonal z-W‖≤e) (he : e^2+4*δ<2) (i : I) (y : ℂ) (hy : ‖W i i-y‖≤δ) :
    ‖z i-Complex.exp ((y.arg:ℂ)*Complex.I)‖^2≤e^2+4*δ :=
  reading_arc (hz i) ((norm_entry_le_l2_opNorm W i i).trans_eq (CStarRing.norm_of_mem_unitary hW))
    ((diagonal_overlap z hz W hW i).trans (pow_le_pow_left₀ (norm_nonneg _) hf 2)) hy he

#print axioms unitary_reading_arc
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
