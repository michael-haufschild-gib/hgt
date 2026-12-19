import GaloisForLFunctions.HilbertMetric.Kernels.ContactCompression
import GaloisForLFunctions.HTGeometry.ConstitutivePositiveConeMidpointRecovery

/-!
# Every reciprocal metric as a block inside a fibre of algebras

Orthogonalize the rows of the interpolation residual. This preserves
the extensions on small sets and gives a fixed isometric section on
whose coordinates every frame and every metric can be read exactly.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact
open GaloisForLFunctions.HTGeometry
open scoped MatrixOrder

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem normalize {D : Matrix κ ι ℝ} (hi : Function.Injective D.vecMul) :
    ∃ B : Matrix κ κ ℝ, B * D * (B * D)ᵀ = 1 := by
  classical
  have hp : (D*Dᵀ).PosDef := by
    have hg := (Matrix.PosDef.one (n := ι)).mul_mul_conjTranspose_same hi
    rwa [Matrix.mul_one,conjTranspose_eq_transpose_of_trivial] at hg
  let H := CFC.sqrt (D*Dᵀ)
  have hs : H * H = D*Dᵀ := positiveMatrixSqrt_mul_self hp
  have hd : H.PosDef := positiveMatrixSqrt_posDef hp
  have hi' : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hd.isUnit
  have ht : (H⁻¹)ᵀ = H⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hd.inv.isHermitian.eq
  refine ⟨H⁻¹,?_⟩
  rw [transpose_mul,ht,← Matrix.mul_assoc,Matrix.mul_assoc H⁻¹ D Dᵀ,← hs,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul H hi',Matrix.one_mul,Matrix.mul_nonsing_inv H hi']

variable (z : ι ⊕ κ → ℝ)

def rows : Matrix κ (ι ⊕ κ) ℝ :=
  Matrix.of fun j => Sum.elim (fun i => -coefficient z i j) (fun k => if k = j then 1 else 0)

theorem rows_independent : Function.Injective (rows z).vecMul := by
  intro v w h
  funext j
  simpa [Matrix.vecMul,dotProduct,rows,mul_ite] using congrFun h (.inr j)

theorem rows_test (x : VectorPolys (ι ⊕ κ)) : test (rows z) x = difference z x := by
  funext j
  change (∑ a, C (rows z j a) * x a) = x (.inr j) - ∑ i : ι, x (.inl i) * C (coefficient z i j)
  rw [Fintype.sum_sum_type]
  simp only [rows,of_apply,Sum.elim_inl,Sum.elim_inr,map_neg,neg_mul,Finset.sum_neg_distrib,
    apply_ite C,map_one,map_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  rw [add_comm,sub_eq_add_neg]
  exact congrArg (fun a => x (.inr j) + -a) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem vanish (B : Matrix κ κ ℝ) {x : VectorPolys (ι ⊕ κ)}
    (hx : difference z x = 0) : test (B * rows z) x = 0 := by
  have he : constant (B * rows z) = constant B * constant (rows z) := Matrix.map_mul
  rw [test_apply,he,← mulVec_mulVec,← test_apply (rows z) x,rows_test,hx,mulVec_zero]

theorem orthogonal (ι κ : Type*) [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] :
    ∃ R : Matrix κ (ι ⊕ κ) ℝ, R * Rᵀ = 1 ∧ test R 1 = 0 ∧
        ∀ S : Finset (ι ⊕ κ), S.card ≤ Fintype.card ι → FreeOn (test R) S := by
  classical
  obtain ⟨u,hu⟩ := nodes (ι ⊕ κ)
  obtain ⟨B,hb⟩ := normalize (rows_independent u)
  refine ⟨B * rows u,hb,vanish u B (constants u hu),?_⟩
  intro S hs x
  obtain ⟨y,hy,he⟩ := freely u hu S hs x
  exact ⟨y,vanish u B hy,he⟩

/-- The choice of coordinates is independent of the precision and of the
entire metric to be inserted. -/
theorem every_metric [Nonempty ι] :
    ∃ R : Matrix κ (ι ⊕ κ) ℝ, R * Rᵀ = 1 ∧ ∀ N (G : PolyMatrix κ κ), Reciprocal N G →
    ∃ U, Inside (test R) N U ∧ AlgebraMetric (metric (2*N) U) ∧
      (∀ S : Finset (ι ⊕ κ), S.card ≤ Fintype.card ι →
        onSites U S = onSites (upper (test R) N) S) ∧
      push R (metric (2*N) U) = (X:ℝ[X])^(2*N) • G := by
  obtain ⟨R,hr,hz,hf⟩ := orthogonal ι κ
  refine ⟨R,hr,fun N G hg => ?_⟩
  obtain ⟨L,hl,rfl,_⟩ := realize_metric hg
  exact ⟨_,inside (test R) hl,law _ hl,fun S hs => free_sites (hf S hs) N L,
    compressed_metric hr hz _ _⟩

end Contact

end
end HilbertMetric.PolynomialFrame
