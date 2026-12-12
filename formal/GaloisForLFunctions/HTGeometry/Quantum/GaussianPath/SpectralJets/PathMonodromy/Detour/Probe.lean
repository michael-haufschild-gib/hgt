import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # A nonvanishing coordinate excludes a repeated Hermitian eigenvalue -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- If one coordinate separates the vectors in an eigenspace, the energy
appears at most once in the Hermitian eigenvalue tuple. -/
theorem unique_label {A : Matrix J J ℂ} (hA : A.IsHermitian) (i : J) (μ : ℝ)
    (h : ∀ v : J → ℂ, A *ᵥ v = (μ:ℂ) • v → v i = 0 → v = 0)
    {a b : J} (ha : hA.eigenvalues a = μ) (hb : hA.eigenvalues b = μ) : a = b := by
  let e (k : J) : J → ℂ := hA.eigenvectorBasis k
  let U : Matrix J J ℂ := star (hA.eigenvectorUnitary : Matrix J J ℂ)
  have hu (k) : U *ᵥ e k = Pi.single k 1 := hA.star_eigenvectorUnitary_mulVec k
  have he (k) (hk : hA.eigenvalues k = μ) : A *ᵥ e k = (μ:ℂ) • e k := by
    rw [←hk,show e k = (hA.eigenvectorBasis k).ofLp from rfl,hA.mulVec_eigenvectorBasis]
    exact RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _
  have hn : e a i ≠ 0 := by
    intro hz
    have ha' := hu a
    rw [h (e a) (he a ha) hz,mulVec_zero] at ha'
    simpa using congrFun ha' a
  have hz : e a i • e b - e b i • e a = 0 := by
    apply h
    · rw [mulVec_sub,mulVec_smul,mulVec_smul,he a ha,he b hb,smul_sub,
        smul_comm (e a i),smul_comm (e b i)]
    · simp [mul_comm]
  have hx := congrArg (fun v => U *ᵥ v) hz
  simp only [mulVec_sub,mulVec_smul,hu,mulVec_zero] at hx
  by_contra hne
  exact hn (by simpa [Ne.symm hne] using congrFun hx b)

end
end GaloisForLFunctions.HTGeometry.PathMonodromy
