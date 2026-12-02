import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.PhysicalDiscriminant
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SpinExtension.LastSpinBlocks
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedIsingTube

/-! # Linear observations comparing two terminal spin axes on the same chain -/

open Matrix MeasureTheory
open scoped Kronecker
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open SpinExtension AccuracyScales.TenthPlateau
noncomputable section

/-- Include an old basis configuration in a fixed terminal spin sector. -/
def spinInclusion (n : ℕ) (b : Bool) (i : SpinExtension.Config n) : SpinExtension.Config (n+1) :=
  blockConfig n (if b then Sum.inr i else Sum.inl i)

/-- Compress the physical Hamiltonian to a single terminal spin value. -/
def spinCompression (n : ℕ) (b : Bool) : SpinExtension.Register (n+1) →ₗ[ℂ] SpinExtension.Register n where
  toFun M := M.submatrix (spinInclusion n b) (spinInclusion n b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pythFrame (n : ℕ) := prodLocalMatrix (fun _ : Fin n => pythUnitary)

def rotatedCompression (n : ℕ) (b : Bool) : SpinExtension.Register (n+1) →ₗ[ℂ] SpinExtension.Register n where
  toFun M := spinCompression n b (pythFrame (n+1)*M*(pythFrame (n+1))ᴴ)
  map_add' M N := by rw [mul_add,add_mul,map_add]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul,map_smul]; rfl

theorem compression_hermitian {n : ℕ} {M : SpinExtension.Register (n+1)} (h : M.IsHermitian) (b : Bool) :
    (spinCompression n b M).IsHermitian ∧ (rotatedCompression n b M).IsHermitian := by
  refine ⟨h.submatrix _,?_⟩
  change ((pythFrame (n+1)*M*(pythFrame (n+1))ᴴ).submatrix _ _).IsHermitian
  apply Matrix.IsHermitian.submatrix
  change (_*M*_)ᴴ=_
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,h.eq,mul_assoc]

/-- A shared gap of the two selected compressions, in ratio r, forces
a spectral collision in a single linear image of the Gaussian chain. -/
def axisComparison (n : ℕ) (a b : Bool) (r : ℝ) :
    SpinExtension.Register (n+1) →ₗ[ℂ]
      Matrix (SpinExtension.Config n × SpinExtension.Config n) (SpinExtension.Config n × SpinExtension.Config n) ℂ where
  toFun M := gapComparison (spinCompression n a M) (rotatedCompression n b M) r
  map_add' M N := by
    rw [map_add,map_add]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [gapComparison,kroneckerSum]
    ring
  map_smul' c M := by
    rw [map_smul,map_smul]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [gapComparison,kroneckerSum,smul_eq_mul]
    ring

theorem axisComparison_hermitian {n : ℕ} (a b : Bool) (r : ℝ) {M : SpinExtension.Register (n+1)}
    (h : M.IsHermitian) : (axisComparison n a b r M).IsHermitian :=
  isHermitian_kroneckerSum (compression_hermitian h a).1
    ((compression_hermitian h b).2.smul (by simp : star (-(r:ℂ))= -(r:ℂ)))

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
