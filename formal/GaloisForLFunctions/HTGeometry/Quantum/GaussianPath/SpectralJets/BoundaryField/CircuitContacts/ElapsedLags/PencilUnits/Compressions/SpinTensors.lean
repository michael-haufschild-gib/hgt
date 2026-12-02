import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.RotatedSectors

/-! # Observing the same terminal bond in two spin frames -/

open Matrix
open scoped Kronecker
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open SpinExtension AccuracyScales.TenthPlateau
open private pythUnitary_mem_unitary pythUnitary_conj_pauli from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedIsingTube
noncomputable section

theorem frame_unitary (n : ℕ) : (pythFrame n)ᴴ*pythFrame n=1 ∧ pythFrame n*(pythFrame n)ᴴ=1 :=
  Unitary.mem_iff.mp (prodLocalMatrix_mem_unitary _ fun _ : Fin n => pythUnitary_mem_unitary)

private theorem frame_snoc (n : ℕ) : pythFrame (n+1)=coupleSnoc n pythUnitary (pythFrame n) := by
  ext x y
  change (∏ i, pythUnitary (x i) (y i))=
    (∏ i : Fin n, pythUnitary (x i.castSucc) (y i.castSucc))*pythUnitary (x (Fin.last n)) (y (Fin.last n))
  exact Fin.prod_univ_castSucc _

private theorem coupled_mul (n : ℕ) (B C : Matrix Bool Bool ℂ) (A D : SpinExtension.Register n) :
    coupleSnoc n B A*coupleSnoc n C D=coupleSnoc n (B*C) (A*D) := by
  let E := Matrix.reindexRingEquiv ℂ (snocConfig n)
  change E (A⊗ₖB)*E (D⊗ₖC)=E ((A*D)⊗ₖ(B*C))
  rw [←map_mul,Matrix.mul_kronecker_mul]

private theorem coupled_star (n : ℕ) (B : Matrix Bool Bool ℂ) (A : SpinExtension.Register n) :
    (coupleSnoc n B A)ᴴ=coupleSnoc n Bᴴ Aᴴ := by
  let e := snocConfig n
  change reindex e e ((A⊗ₖB)ᴴ)=reindex e e (Aᴴ⊗ₖBᴴ)
  rw [Matrix.conjTranspose_kronecker]

theorem compression_tensor (n : ℕ) (b : Bool) (B : Matrix Bool Bool ℂ) (A : SpinExtension.Register n) :
    spinCompression n b (coupleSnoc n B A)=B b b • A := by
  have h := blocks_tensor n B A
  cases b
  · exact congrArg (fun M => M.toBlocks₁₁) h
  · exact congrArg (fun M => M.toBlocks₂₂) h

theorem rotated_tensor (n : ℕ) (b : Bool) (B : Matrix Bool Bool ℂ) (A : SpinExtension.Register n) :
    rotatedCompression n b (coupleSnoc n B A)=
      (pythUnitary*B*pythUnitaryᴴ) b b • (pythFrame n*A*(pythFrame n)ᴴ) := by
  change spinCompression n b (pythFrame (n+1)*_*_) = _
  rw [frame_snoc,coupled_star,coupled_mul,coupled_mul,compression_tensor]

/-- Original terminal sectors do not see X. In the rotated sectors its two
diagonal entries are nonzero and have opposite signs. -/
theorem tilted_x (b : Bool) : (pythUnitary*finiteQubitPauli 0*pythUnitaryᴴ) b b=
    (if b then (2:ℂ)/3 else -2/3) := by
  change (pythUnitary*finiteQubitPauli 0*star pythUnitary) b b=_
  rw [pythUnitary_conj_pauli,Fin.sum_univ_three]
  have hx : finiteQubitPauli 0 b b=0 := by cases b <;> rfl
  have hy : finiteQubitPauli 1 b b=0 := by cases b <;> rfl
  have hz : finiteQubitPauli 2 b b=(if b then -1 else 1) := by cases b <;> rfl
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hx,hy,hz,mul_zero,zero_add]
  change ((-2/3:ℝ):ℂ)*(if b then -1 else 1)=(if b then 2/3 else -2/3)
  cases b <;> norm_num

theorem tilted_one (b : Bool) : (pythUnitary*(1 : Matrix Bool Bool ℂ)*pythUnitaryᴴ) b b=1 := by
  rw [mul_one,show pythUnitary*pythUnitaryᴴ=1 from pythUnitary_mem_unitary.2]
  exact Matrix.one_apply_eq _

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
