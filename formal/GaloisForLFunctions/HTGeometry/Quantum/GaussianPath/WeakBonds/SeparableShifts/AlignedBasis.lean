import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.CommutatorBounds.UnitaryPhases
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.WrapPhase
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.NearbySpectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # A single near-identity eigenbasis for all phases on a separated block -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open _root_.Matrix DiagonalSynthesis.CommutatorBounds
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev M (I : Type*) := Matrix I I ℂ

private theorem perm_unitary (p : Equiv.Perm I) : p.permMatrix ℂ ∈ unitary (M I) := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private theorem diag_unitary (w : I → ℂ) (hw : ∀ i, ‖w i‖=1) :
    Matrix.diagonal w ∈ unitary (M I) := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  change w i * star (w i) = 1
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,
    Complex.ofReal_one]

private theorem match_levels [Nonempty I] (H : M I) (hH : H.IsHermitian) (d : I → ℝ)
    {g r : ℝ} (hr : 2*r ≤ g) (hs : ∀ i j, i ≠ j → g ≤ |d i-d j|)
    (hd : ‖H-Matrix.diagonal (fun i => (d i:ℂ))‖ < r) :
    ∃ p : Equiv.Perm I, ∀ i, |d i-hH.eigenvalues (p i)| < r := by
  classical
  letI : CStarAlgebra (M I) := {}
  letI : IsStarNormal H := hH.isSelfAdjoint.isStarNormal
  let D := Matrix.diagonal fun i => (d i:ℂ)
  have he (i : I) : ∃ j, |d i-hH.eigenvalues j| < r := by
    have hm : (d i:ℂ) ∈ spectrum ℂ D := by
      dsimp only [D]
      rw [spectrum_diagonal]
      exact ⟨i,rfl⟩
    obtain ⟨w,hw,h⟩ := SpectralApproximation.nearby_spectral_point hm
      ((norm_sub_rev D H).trans_lt hd)
    rw [hH.spectrum_eq_image_range] at hw
    obtain ⟨_,⟨j,rfl⟩,rfl⟩ := hw
    change ‖((d i:ℝ):ℂ)-((hH.eigenvalues j:ℝ):ℂ)‖<r at h
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    exact ⟨j,h⟩
  choose a ha using he
  have hi : Function.Injective a := by
    intro i j hij
    by_contra hne
    have h := abs_sub_le (d i) (hH.eigenvalues (a i)) (d j)
    rw [hij,abs_sub_comm (hH.eigenvalues (a j))] at h
    have h₀ := ha i
    rw [hij] at h₀
    linarith only [h,h₀,ha j,hr,hs i j hne]
  exact ⟨Equiv.ofBijective a ⟨hi,Finite.surjective_of_injective hi⟩,ha⟩

private theorem permuted_basis (H : M I) (hH : H.IsHermitian) (p : Equiv.Perm I) :
    ∃ V : Matrix.unitaryGroup I ℂ, H*V.val = V.val*Matrix.diagonal (fun i => (hH.eigenvalues (p i):ℂ)) := by
  let T : Matrix.unitaryGroup I ℂ := ⟨p.permMatrix ℂ,perm_unitary p⟩
  let V := hH.eigenvectorUnitary * T⁻¹
  let f (i : I) := hH.eigenvalues (p i)
  let F := Matrix.diagonal fun i => (f i:ℂ)
  have hF : T.val*Matrix.diagonal (fun i => (hH.eigenvalues i:ℂ))*star T.val = F :=
    SpectralSorting.relabel_diagonal p _
  refine ⟨V,?_⟩
  change H*V.val=V.val*F
  have hspec : H = hH.eigenvectorUnitary.val*Matrix.diagonal (fun i => (hH.eigenvalues i:ℂ))*star hH.eigenvectorUnitary.val := hH.spectral_theorem
  apply (congrArg (· * V.val) hspec).trans
  rw [←hF]
  change (_*_*_)*(_*star T.val)=(_*star T.val)*(T.val*_*star T.val)
  simp only [mul_assoc,← mul_assoc (star T.val) T.val, (Unitary.mem_iff.mp T.property).1,
    ← mul_assoc (star hH.eigenvectorUnitary.val) hH.eigenvectorUnitary.val,
    (Unitary.mem_iff.mp hH.eigenvectorUnitary.property).1, one_mul]

/-- Match every energy to a unique nearby diagonal entry, then adjust the phases
of the eigenvectors once. The operator-norm error of the resulting eigenbasis is
dimension independent. -/
theorem aligned_eigenbasis [Nonempty I] (H : M I) (hH : H.IsHermitian) (d : I → ℝ)
    {g r : ℝ} (hg : 0<g) (hr : 2*r ≤ g) (hs : ∀ i j, i ≠ j → g ≤ |d i-d j|)
    (hd : ‖H-Matrix.diagonal (fun i => (d i:ℂ))‖ < r) :
    ∃ (W : Matrix.unitaryGroup I ℂ) (f : I → ℝ),
      H = W.val*Matrix.diagonal (fun i => (f i:ℂ))*star W.val ∧
      (∀ i, |d i-f i| < r) ∧ ‖W.val-1‖ ≤ 4*Real.sqrt packConstant/g*r := by
  classical
  let D := Matrix.diagonal fun i => (d i:ℂ)
  obtain ⟨p,ha⟩ := match_levels H hH d hr hs hd
  obtain ⟨V,hHV⟩ := permuted_basis H hH p
  let f (i : I) := hH.eigenvalues (p i)
  let F := Matrix.diagonal fun i => (f i:ℂ)
  change H*V.val=V.val*F at hHV
  have hf : ‖F-D‖ ≤ r := by
    dsimp only [F,D]
    rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans_lt hd).le).mpr
    intro i
    change ‖(f i:ℂ)-(d i:ℂ)‖ ≤ r
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (ha i).le
  have hcomm : ‖D*V.val-V.val*D‖ ≤ 2*r := by
    have hsplit : D*V.val-V.val*D=(D-H)*V.val+V.val*(F-D) := by
      rw [sub_mul,mul_sub,←hHV]; abel
    rw [hsplit]
    apply (norm_add_le _ _).trans
    rw [CStarRing.norm_mul_mem_unitary _ V.property,CStarRing.norm_mem_unitary_mul _ V.property,
      norm_sub_rev D H]
    linarith only [hd,hf]
  obtain ⟨w,hw,_,hround⟩ := exists_diagonal_unitary V.val V.property
  have hoff := offDiagonal_le_commutator d hg hs V.val
  have hc := hoff.trans (mul_le_mul_of_nonneg_left hcomm (div_nonneg (Real.sqrt_nonneg _) hg.le))
  let Z : Matrix.unitaryGroup I ℂ := ⟨Matrix.diagonal w,diag_unitary w hw⟩
  let W := V*Z⁻¹
  have hZZ := (Unitary.mem_iff.mp Z.property).2
  have hZ : star Z.val*F=F*star Z.val := by
    change (Matrix.diagonal w)ᴴ * Matrix.diagonal _=Matrix.diagonal _ * (Matrix.diagonal w)ᴴ
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  have hHW : H*W.val=W.val*F := by
    change H*(V.val*star Z.val)=(V.val*star Z.val)*F
    rw [←mul_assoc,hHV,mul_assoc,mul_assoc,hZ]
  refine ⟨W,f,?_,ha,?_⟩
  · rw [←hHW,mul_assoc,(Unitary.mem_iff.mp W.property).2,mul_one]
  · change ‖V.val*star Z.val-1‖ ≤ _
    rw [←hZZ,←sub_mul,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem Z.property)]
    change ‖V.val-Matrix.diagonal w‖ ≤ _
    linarith only [hround,hc,
      show 2*(Real.sqrt packConstant/g*(2*r))=4*Real.sqrt packConstant/g*r by ring]

#print axioms aligned_eigenbasis
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
