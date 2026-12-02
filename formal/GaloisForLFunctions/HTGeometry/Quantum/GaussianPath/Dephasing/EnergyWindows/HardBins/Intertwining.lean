import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.PhaseStability

/-! # Frobenius error of an approximate intertwiner between two physical evolutions -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.EnergyWindows.HardBins
open SpectralGapMass.Bulk
open private phase_lipschitz from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.PhaseStability
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- In the two energy frames the defect of an arbitrary intertwiner
is its entry multiplied by the corresponding spectral difference. -/
private theorem squared_defect (U V X : Mat I) (hu : U∈unitary _) (hv : V∈unitary _)
    (f g : I→ℂ) :
    hsNormSq ((U*diagonal f*Uᴴ)*X-X*(V*diagonal g*Vᴴ))=
      ∑ j, ∑ i, ‖f i-g j‖^2*‖(Uᴴ*X*V) i j‖^2 := by
  let M := (U*diagonal f*Uᴴ)*X-X*(V*diagonal g*Vᴴ)
  let Q := Uᴴ*X*V
  have hU : Uᴴ*U=1 := (Unitary.mem_iff.mp hu).1
  have hV : Vᴴ*V=1 := (Unitary.mem_iff.mp hv).1
  have hm : Uᴴ*M*V=diagonal f*Q-Q*diagonal g := by
    dsimp only [M,Q]
    rw [mul_sub,sub_mul]
    simp only [mul_assoc,hV,mul_one]
    rw [←mul_assoc Uᴴ U,hU,one_mul]
  have he (i j : I) : (diagonal f*Q-Q*diagonal g) i j=(f i-g j)*Q i j := by
    rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,sub_mul,mul_comm (g j)]
  change hsNormSq M=_
  rw [←translate_frob Uᴴ M V (by rw [Matrix.conjTranspose_conjTranspose]; exact (Unitary.mem_iff.mp hu).2)
    (Unitary.mem_iff.mp hv).2,hm,hsNormSq]
  simp only [he,norm_mul,mul_pow,Q]

/-- A corrected family of trial columns evolves with squared Frobenius
error at most time squared times its squared generator defect. -/
theorem evolution_intertwiner {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (X : Mat I) (t : ℝ) :
    hsNormSq (unitaryEvolution A t*X-X*unitaryEvolution B t) ≤
      |t|^2*hsNormSq (A*X-X*B) := by
  let U := hA.eigenvectorUnitary.val
  let V := hB.eigenvectorUnitary.val
  let x (i : I) := (hA.eigenvalues i:ℂ)
  let y (i : I) := (hB.eigenvalues i:ℂ)
  let f (i : I) := Complex.exp (-(Complex.I*((t:ℂ)*x i)))
  let g (i : I) := Complex.exp (-(Complex.I*((t:ℂ)*y i)))
  have hf : unitaryEvolution A t=U*diagonal f*Uᴴ := unitaryEvolution_spectral hA t
  have hg : unitaryEvolution B t=V*diagonal g*Vᴴ := unitaryEvolution_spectral hB t
  have hx : A=U*diagonal x*Uᴴ := isHermitian_eq_conj_diagonal hA
  have hy : B=V*diagonal y*Vᴴ := isHermitian_eq_conj_diagonal hB
  rw [hf,hg,squared_defect U V X hA.eigenvectorUnitary.2 hB.eigenvectorUnitary.2]
  conv_rhs => rw [hx,hy,squared_defect U V X hA.eigenvectorUnitary.2 hB.eigenvectorUnitary.2]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl : ‖f i-g j‖≤|t|*‖x i-y j‖ := phase_lipschitz t _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow] at hs
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (mul_assoc ..)

#print axioms evolution_intertwiner
end
end GaloisForLFunctions.HTGeometry.Dephasing.EnergyWindows.HardBins
