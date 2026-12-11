import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.PauliDegree.Rank
import GaloisForLFunctions.HTGeometry.PauliCharacterProjectorExtraction

/-! # Sharpness of the Pauli-degree rank floor -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
open private splitEquiv from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.PauliDegree.Rank
noncomputable section

private def zeroPin : Matrix Bool Bool ℂ := fun i j => if i=false ∧ j=false then 1 else 0

/-- Adjoin a fixed computational qubit. -/
private def pin {n : ℕ} : Mat n →ₗ[ℂ] Mat (n+1) where
  toFun A := Matrix.reindex (snocConfig n) (snocConfig n) (layerMatrixCoupling A zeroPin)
  map_add' A B := by
    ext x y
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,layerMatrixCoupling,Matrix.add_apply,add_mul]
  map_smul' z A := by
    ext x y
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,layerMatrixCoupling,Matrix.smul_apply,smul_eq_mul,mul_assoc, RingHom.id_apply]

private theorem pin_degree {n : ℕ} {A : Mat n} {d : ℤ} (h : A∈degreeSpan n d) :
    pin A∈degreeSpan (n+1) (d+1) := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ h
  · rintro _ ⟨P,hP,rfl⟩
    have he : pin (finitePauliMatrix P) = (1/2:ℂ) •
        (finitePauliMatrix (Fin.snoc P none)+finitePauliMatrix (Fin.snoc P (some 2))) := by
      ext x y
      obtain ⟨⟨x,b⟩,rfl⟩ := (snocConfig n).surjective x
      obtain ⟨⟨y,c⟩,rfl⟩ := (snocConfig n).surjective y
      rw [finitePauliMatrix_snoc,finitePauliMatrix_snoc]
      have h0 : (2 : Fin 3) ≠ 0 := fun h => (by omega : (2:ℕ) ≠ 0) (congrArg Fin.val h)
      have h1 : (2 : Fin 3) ≠ 1 := fun h => (by omega : (2:ℕ) ≠ 1) (congrArg Fin.val h)
      cases b <;> cases c <;>
        norm_num [pin,Matrix.reindex_apply,Matrix.submatrix_apply,layerMatrixCoupling,zeroPin,h0,h1,
          boolPauliOption,finiteQubitPauli,Matrix.one_apply]
      all_goals ring
    rw [he]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨_,by rw [pauliWeight_snoc_none]; omega,rfl⟩
    · exact Submodule.subset_span ⟨_,by rw [pauliWeight_snoc_some]; omega,rfl⟩
  · intro X Y _ _ hX hY; rw [map_add]; exact Submodule.add_mem _ hX hY
  · intro z X _ hX; rw [map_smul]; exact Submodule.smul_mem _ z hX

private theorem pin_rank {n : ℕ} (A : Mat n) : (pin A).rank=A.rank := by
  let e := splitEquiv n
  have he : (pin A).submatrix e e=fromBlocks A (0:Mat n) 0 0 := by
    ext i j
    cases i <;> cases j <;> simp [e,splitEquiv,pin,Matrix.submatrix_apply,Matrix.reindex_apply,
      layerMatrixCoupling,zeroPin,Matrix.fromBlocks]
  have hh := (rank_fromBlocks_zero_upper_eq_diagonal_iff A (0:Mat n) (0:Mat n)).mpr (by simp)
  simpa only [←he,Matrix.rank_submatrix,Matrix.rank_zero,add_zero] using hh

/-- Pinning d computational qubits attains rank 2^k with Pauli degree
at most d on k+d qubits. This witnesses equality for every allowable degree. -/
theorem rank_floor_attained (k d : ℕ) :
    ∃ A : Mat (k+d), A∈degreeSpan (k+d) d ∧ A.rank=2^k := by
  induction d with
  | zero =>
    refine ⟨1,Submodule.subset_span ⟨fun _=>none,?_,finitePauliMatrix_const_none⟩,?_⟩
    · simp [pauliWeight]
    · simp [Matrix.rank_one,Config]
  | succ d ih =>
    obtain ⟨A,hA,hR⟩ := ih
    change ∃ B : Mat ((k+d)+1), B∈degreeSpan ((k+d)+1) ((d+1:ℕ):ℤ) ∧ B.rank=2^k
    refine ⟨pin A,?_,(pin_rank A).trans hR⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact pin_degree hA

#print axioms rank_floor_attained
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
