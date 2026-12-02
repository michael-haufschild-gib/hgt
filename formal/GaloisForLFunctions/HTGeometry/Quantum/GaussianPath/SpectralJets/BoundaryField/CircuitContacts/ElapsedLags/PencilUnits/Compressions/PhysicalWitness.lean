import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinTensors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.WitnessGaps

/-! # A nearest-neighbour witness separating two observed spin-gap spectra -/

open Matrix Polynomial MeasureTheory Filter Finset
open scoped Kronecker
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open SpinExtension
noncomputable section

private theorem path_span {k : ℕ} (u : PathShell k) : pathHamiltonian u∈pauliChainSpan (k+2) := by
  rw [pathHamiltonian_eq_sum]
  apply Submodule.sum_mem
  intro l _
  have h := (pauliChainSpan (k+2)).smul_mem (u l : ℝ)
    (finitePauliMatrix_mem_pauliLabelSpan (pathWord_isChainLabel l) (pathWord_ne_identity l))
  exact h

/-- Extend an old path with a single bond whose terminal Pauli is X. -/
private def bondWitness {k : ℕ} (A : SpinExtension.Register (k+3)) (y : ℝ) :=
  coupleSnoc (k+3) 1 A + y • coupleSnoc (k+3) (finiteQubitPauli 0) (lastPauli (k+2) 2)

private theorem bond_mem {k : ℕ} {A : SpinExtension.Register (k+3)} (h : A∈pauliChainSpan (k+3)) (y : ℝ) :
    bondWitness A y∈pauliChainSpan (k+4) :=
  Submodule.add_mem _ (couple_one_mem_pauliChainSpan h) (Submodule.smul_mem _ y
    (couple_last_mem_pauliChainSpan 0 (lastPauli_mem (k+2) 2)))

private theorem gap_conjugate {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B W : Matrix J J ℂ) (hw : Wᴴ*W=1) (hw' : W*Wᴴ=1) (r : ℝ) :
    (gapComparison A (W*B*Wᴴ) r).charpoly=(gapComparison A B r).charpoly := by
  let T := (1 : Matrix I I ℂ)⊗ₖW
  have ht : Tᴴ*T=1 := by
    dsimp only [T]
    rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,mul_one,hw,one_kronecker_one]
  have he : T*gapComparison A B r*Tᴴ=gapComparison A (W*B*Wᴴ) r := by
    dsimp only [T,gapComparison,kroneckerSum]
    rw [conjTranspose_kronecker,conjTranspose_one,mul_add,add_mul,
      ←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul]
    simp only [mul_one,one_mul,hw',Matrix.mul_smul,Matrix.smul_mul]
  rw [←he,Matrix.charpoly_mul_comm,←mul_assoc,ht,one_mul]

private theorem comparison_witness {k : ℕ} (A : SpinExtension.Register (k+3)) (y r : ℝ) (b c : Bool) :
    (axisComparison (k+3) b c r (bondWitness A (3*y/2))).charpoly =
      (gapComparison A (A+((if c then y else -y : ℝ):ℂ) • lastPauli (k+2) 2) r).charpoly := by
  let Z := lastPauli (k+2) 2
  let W := pythFrame (k+3)
  have hs : bondWitness A (3*y/2) =
      coupleSnoc (k+3) 1 A + ((3*y/2:ℝ):ℂ) • coupleSnoc (k+3) (finiteQubitPauli 0) Z := rfl
  change (gapComparison (spinCompression _ b _) (rotatedCompression _ c _) r).charpoly=_
  rw [hs,map_add,map_smul,map_add,map_smul,compression_tensor,compression_tensor,rotated_tensor,rotated_tensor,
    tilted_x,tilted_one,Matrix.one_apply_eq,one_smul,one_smul]
  have hx : finiteQubitPauli 0 b b=0 := by cases b <;> rfl
  rw [hx,zero_smul,smul_zero,add_zero,smul_smul]
  have hcoef : ((3*y/2:ℝ):ℂ)*(if c then (2:ℂ)/3 else -2/3)=((if c then y else -y:ℝ):ℂ) := by
    cases c <;> norm_num <;> ring
  rw [hcoef]
  have he (z : ℂ) : W*A*Wᴴ+z • (W*Z*Wᴴ)=W*(A+z • Z)*Wᴴ := by
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he]
  exact gap_conjugate _ _ _ (frame_unitary _).1 (frame_unitary _).2 _

/-- Every pair of fixed terminal sectors in the two frames admits a
simple-spectrum comparison inside the original nearest-neighbour span. -/
theorem axis_witness (k : ℕ) (b c : Bool) {r : ℝ} (hr : r≠0) :
    ∃ M∈pauliChainSpan (k+4), (axisComparison (k+3) b c r M).charpoly.Separable := by
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  obtain ⟨ω,hω⟩ := gaussian_comparison_witness.exists
  obtain ⟨y,hy⟩ := (hω k r hr).exists
  let u := pathPauliDisorderShell ω (k+1)
  refine ⟨bondWitness (pathHamiltonian u) (3*y/2),bond_mem (path_span u) _,?_⟩
  rw [comparison_witness]
  cases c
  · exact hy.2
  · exact hy.1

/-- On a fixed Gaussian draw, comparing two spin frames at any countable
list of nonzero gap ratios yields simple spectra on every prefix K ≥ 4. -/
theorem gaussian_axis_comparisons (r : ℕ→ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k l : ℕ, r l≠0 → ∀ b c : Bool,
      (axisComparison (k+3) b c (r l) (pathHamiltonian (pathPauliDisorderShell ω (k+2)))).charpoly.Separable := by
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro l
  by_cases hl : r l=0
  · exact .of_forall fun _ hn => (hn hl).elim
  have hs (b c : Bool) := gaussian_observed_simple (axisComparison (k+3) b c (r l))
    (fun _ h => axisComparison_hermitian b c _ h) (axis_witness k b c hl)
  filter_upwards [ae_all_iff.mpr fun b => ae_all_iff.mpr (hs b)] with ω hw _
  exact hw

#print axioms gaussian_axis_comparisons
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
