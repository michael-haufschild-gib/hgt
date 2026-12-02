import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.ProjectionDefect
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Compressions
import GaloisForLFunctions.HTGeometry.SiteFactorLiftedSpectrum

/-! # Comparison with the exact propagator on the active register -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
variable {K n : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

theorem in_frozen_sheet (S : Finset (Fin K)) (b x : Bits K) :
    x∈sheet Sᶜ b ↔ restrictOutsideConfiguration S x=restrictOutsideConfiguration S b := by
  constructor
  · intro hx
    exact funext fun i => (mem_filter.mp hx).2 i (mem_compl.mpr i.property)
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => congrFun h ⟨i,mem_compl.mp hi⟩⟩

private theorem fill_restrict (S : Finset (Fin K)) (b x : Bits K) (hx : x∈sheet Sᶜ b) :
    fill S b (restrictLocalConfiguration S x)=x := by
  funext i
  by_cases h : i∈S
  · simp [fill,h,restrictLocalConfiguration]
  · simpa only [fill,dif_neg h] using ((mem_filter.mp hx).2 i (mem_compl.mpr h)).symm

private theorem lift_on_sheet (S : Finset (Fin K)) (b : Bits K) (H : Matrix (Bits K) (Bits K) ℂ) :
    let P := sheetProjection Sᶜ b
    P*(P*H*P)=P*liftLocalMatrix S (compressed S b H) := by
  intro P
  have hpp : P*P=P := sheetProjection_sq Sᶜ b
  rw [show P*(P*H*P)=P*H*P by simp only [←mul_assoc,hpp]]
  ext x y
  simp only [P,sheetProjection,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hx : x∈sheet Sᶜ b
  · by_cases hy : y∈sheet Sᶜ b
    · have hxy := ((in_frozen_sheet S b x).mp hx).trans ((in_frozen_sheet S b y).mp hy).symm
      simp only [if_pos hx,if_pos hy,mul_one,one_mul,liftLocalMatrix,if_pos hxy,
        compressed,Matrix.submatrix_apply,fill_restrict S b x hx,fill_restrict S b y hy]
    · have hxy : restrictOutsideConfiguration S x≠restrictOutsideConfiguration S y :=
        fun h => hy ((in_frozen_sheet S b y).mpr (h.symm.trans ((in_frozen_sheet S b x).mp hx)))
      simp only [if_pos hx,if_neg hy,mul_zero,one_mul,liftLocalMatrix,if_neg hxy]
  · simp only [if_neg hx,zero_mul]

private theorem matrix_transport {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H B P : Matrix I I ℂ) (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B) (t : ℝ) :
    ‖unitaryEvolution H t*P-P*unitaryEvolution B t‖ ≤ |t| * ‖H*P-P*B‖ := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  exact Dephasing.hamiltonian_intertwiner_bound H B P hH hB t

/-- Every input in one sheet sees the active propagator there, with an
operator error independent of the number of active states. -/
theorem restricted_evolution (u : PathShell n) (S : Finset (Fin (n+2))) (b : Bits (n+2)) (t : ℝ) :
    let H := pathHamiltonian u
    let P := sheetProjection Sᶜ b
    ‖unitaryEvolution H t*P-P*liftLocalMatrix S (unitaryEvolution (compressed S b H) t)‖
      ≤ |t| * (sqrt 21*‖u‖) := by
  intro H P
  let B := liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S (compressed S b H)
  have hH : IsSelfAdjoint H := isSelfAdjoint_pathHamiltonian u
  have hK := (isHermitian_liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S
    (B:=compressed S b H) (hH.isHermitian.submatrix (fill S b))).isSelfAdjoint
  have hg : ‖H*P-P*B‖ ≤ sqrt 21*‖u‖ :=
    (congrArg (fun Z => ‖H*P-Z‖) (lift_on_sheet S b H).symm).le.trans (sheet_generator_defect u Sᶜ b)
  have he := unitaryEvolution_liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S (compressed S b H) t
  exact (congrArg (fun Z => ‖unitaryEvolution H t*P-P*Z‖) he.symm).le.trans
    ((matrix_transport H B P hH hK t).trans (mul_le_mul_of_nonneg_left hg (abs_nonneg t)))

#print axioms restricted_evolution
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
