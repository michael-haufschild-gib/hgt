import GaloisForLFunctions.HilbertMetric.Kernels.WeightedMetric
import GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

/-!
# Thermal directed distances as metrics for matrix multiplication

With one coordinate for each matrix entry, allow the first response in
degree d(i,j). Preserving the identity and bounding the product by its
usual Hilbert tensor norm is equivalent to the directed distance axioms.
These are exactly the arrays presented by a finite family of energy
spectra in one common basis.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Thermal
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

abbrev Entry (ι : Type*) := ι × ι

variable [DecidableEq ι]

/-- Structure coefficients of ordinary matrix multiplication. -/
def productTensor (ι : Type*) [DecidableEq ι] :
    Matrix (Entry ι) (Entry ι × Entry ι) ℝ :=
  Matrix.of fun p q =>
    if p = (q.1.1,q.2.2) then if q.1.2 = q.2.1 then 1 else 0 else 0

variable [Fintype ι]

theorem on_pair (x y : Entry ι → ℝ) (i k : ι) :
    (productTensor ι *ᵥ (fun p => x p.1 * y p.2)) (i,k) =
      ∑ j, x (i,j) * y (j,k) := by
  simp [Matrix.mulVec,dotProduct,productTensor,Fintype.sum_prod_type,
    Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,ite_mul]

theorem transpose_action (v : Entry ι → ℝ) (a b c d : ι) :
    (v ᵥ* productTensor ι) ((a,b),(c,d)) = if b = c then v (a,d) else 0 := by
  simp [Matrix.vecMul,dotProduct,productTensor,mul_ite]

theorem size_product (v : Entry ι → ℝ) :
    sizeAt (v ᵥ* productTensor ι)^2 = (Fintype.card ι:ℝ) * sizeAt v^2 := by
  rw [sum_squares,sum_squares]
  simp only [Fintype.sum_prod_type,transpose_action,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  simp [Finset.sum_ite_irrel,Finset.mul_sum]

theorem bound_product (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Controls (productTensor ι) (Real.sqrt (Fintype.card ι)) := by
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  exact le_of_eq ((size_product x).trans (by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),sizeAt]))

def path (d : ι → ι → ℕ) := weights (fun p : Entry ι => d p.1 p.2)
def identity (ι : Type*) [DecidableEq ι] : VectorPolys (Entry ι) :=
  fun p => if p.1 = p.2 then 1 else 0

theorem fixes_identity (d : ι → ι → ℕ) :
    path d *ᵥ identity ι = identity ι ↔ ∀ i, d i i = 0 := by
  have he (i k : ι) :
      (path d *ᵥ identity ι) (i,k) = (X:ℝ[X])^(2*d i k) * identity ι (i,k) := by
    simp [Matrix.mulVec,dotProduct,path,weights,diagonal_apply]
  constructor
  · intro h i
    have hi := congrFun h (i,i)
    rw [he,identity,if_pos rfl,mul_one] at hi
    have hn := congrArg Polynomial.natDegree hi
    rw [natDegree_X_pow,natDegree_one] at hn
    omega
  · intro h
    funext ⟨i,k⟩
    rw [he]
    by_cases hk : i = k
    · subst k;rw [h,mul_zero,pow_zero,one_mul]
    · simp [identity,hk]

theorem product_bound (d : ι → ι → ℕ) :
    Below (push (productTensor ι) (kronecker (path d) (path d))) (path d)
      (Real.sqrt (Fintype.card ι)) ↔ ∀ i j k, d i k ≤ d i j + d j k := by
  unfold path
  rw [weighted_bilinear _ _ _ _ (Real.sqrt_nonneg _),and_iff_right (bound_product _)]
  constructor
  · exact fun h i j k => h (i,k) (i,j) (j,k) (by simp [productTensor])
  · rintro h ⟨i,k⟩ ⟨a,b⟩ ⟨c,e⟩ hn
    have he : (i,k) = (a,e) ∧ b = c := by simpa [productTensor,and_assoc] using hn
    obtain ⟨he,rfl⟩ := he
    cases he
    exact h _ _ _

def Compatible (G : PolyMatrix (Entry ι) (Entry ι)) :=
  G *ᵥ identity ι = identity ι ∧
    Below (push (productTensor ι) (kronecker G G)) G (Real.sqrt (Fintype.card ι))

theorem directed (d : ι → ι → ℕ) : Compatible (path d) ↔ Directed d :=
  and_congr (fixes_identity d) (product_bound d)

/-- The metric test gives the exact class arising from common-basis
energy spectra. It does not posit an ordering of the eigenvalues. -/
theorem spectra (d : ι → ι → ℕ) :
    Compatible (path d) ↔ ∃ r : ι → ι → ℕ, Presents r d := by
  rw [directed]
  exact ⟨fun h => ⟨_,h.columns⟩,fun ⟨_,h⟩ => h.directed⟩

end Thermal

end
end HilbertMetric.PolynomialFrame
