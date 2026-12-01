import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Matrix

/-! Matrix rank cannot decrease on a sufficiently small neighborhood.
A minor in suitable coordinates witnesses the lower bound. -/

noncomputable section

open Matrix Topology Set DoubleCoset

namespace GlobalTheory.GLp

variable {K : Type*} [Field K] {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]

theorem exists_mul_mul_eq_one_of_rank (A : Matrix m l K) :
    ∃ (L : Matrix (Fin A.rank) m K) (R : Matrix l (Fin A.rank) K), L * A * R = 1 := by
  classical
  set f := A.mulVecLin with hf
  have hr : Module.finrank K (LinearMap.range f) = A.rank := rfl
  let b : Module.Basis (Fin A.rank) K (LinearMap.range f) := Module.finBasisOfFinrankEq K _ hr
  have hx : ∀ i, ∃ x, f x = (b i : m → K) := fun i => LinearMap.mem_range.1 (b i).2
  choose x hx using hx
  let R : Matrix l (Fin A.rank) K := Matrix.of fun j i => x i j
  have hRc : ∀ c : Fin A.rank → K, R *ᵥ c = ∑ i, c i • x i := by
    intro c
    ext j
    simp [R, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hAR : ∀ c : Fin A.rank → K, (A * R) *ᵥ c = ∑ i, c i • (b i : m → K) := by
    intro c
    rw [← Matrix.mulVec_mulVec, hRc]
    have : A *ᵥ (∑ i, c i • x i) = f (∑ i, c i • x i) := rfl
    rw [this, map_sum]
    simp only [map_smul, hx]
  have hli : LinearIndependent K (fun i => (b i : m → K)) :=
    b.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
  have hker : LinearMap.ker (A * R).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h1 : ∑ i, c i • (b i : m → K) = 0 := by
      rw [← hAR]
      exact hc
    funext i
    exact Fintype.linearIndependent_iff.1 hli c h1 i
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' h, R, ?_⟩
  have h2 : LinearMap.toMatrix' (h.comp (A * R).mulVecLin) = 1 := by
    rw [hh, LinearMap.toMatrix'_id]
  rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [Matrix.mul_assoc]
  exact h2

variable [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]

theorem isOpen_setOf_le_rank (k : ℕ) : IsOpen {A : Matrix m l K | k ≤ A.rank} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro A₀ hA₀
  obtain ⟨L, R, hLR⟩ := exists_mul_mul_eq_one_of_rank A₀
  refine ⟨{A | (L * A * R).det ≠ 0}, fun A hA => ?_, ?_, ?_⟩
  · have hu : IsUnit (L * A * R) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA)
    have h1 : (L * A * R).rank = A₀.rank := by
      rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
    have h2 : (L * A * R).rank ≤ A.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact le_trans hA₀ (h1 ▸ h2)
  · have hc : Continuous fun A : Matrix m l K => (L * A * R).det :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_det
    exact isOpen_compl_singleton.preimage hc
  · show (L * A₀ * R).det ≠ 0
    rw [hLR, Matrix.det_one]
    exact one_ne_zero

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.isOpen_setOf_le_rank
