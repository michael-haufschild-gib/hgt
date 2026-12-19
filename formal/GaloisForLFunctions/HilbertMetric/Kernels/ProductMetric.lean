import GaloisForLFunctions.HilbertMetric.Kernels.OrderOfFrames

/-!
# Multiplication as an inequality of metrics

The pointwise product of readings from two families belongs to a
third exactly when the Hadamard product of their metrics is below its
metric in Loewner order. On the unit circle the products of the rows
are again orthonormal. A constant fixed direction supplies the unit.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable {ν : Type*}

/-- Tensor the rows carrying the same label. -/
def rowTensor {R : Type*} [Mul R] (A : Matrix ι κ R) (B : Matrix ι ν R) :
    Matrix ι (κ × ν) R :=
  Matrix.of fun i j => A i j.1 * B i j.2

theorem col_tensor {R : Type*} [Mul R] (A : Matrix ι κ R) (B : Matrix ι ν R) (j k) :
    (rowTensor A B).col (j,k) = A.col j * B.col k := rfl

variable [Fintype κ] [Fintype ν]

theorem tensor_apply {R : Type*} [CommSemiring R] (A : Matrix ι κ R) (B : Matrix ι ν R)
    (x : κ → R) (y : ν → R) :
    rowTensor A B *ᵥ (fun j => x j.1 * y j.2) = (A *ᵥ x) * (B *ᵥ y) := by
  funext i
  simp only [mulVec,dotProduct,Pi.mul_apply,rowTensor,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem tensor_gram (A : PolyMatrix ι κ) (B : PolyMatrix ι ν) :
    gram (rowTensor A B) = hadamard (gram A) (gram B) := by
  apply Matrix.ext
  intro i j
  simp only [gram,Matrix.mul_apply,hadamard_apply,transpose_apply,rowTensor,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem tensor_complex (A : Matrix ι κ ℂ) (B : Matrix ι ν ℂ) :
    rowTensor A B * (rowTensor A B)ᴴ = hadamard (A * Aᴴ) (B * Bᴴ) := by
  ext i j
  simp only [Matrix.mul_apply,hadamard_apply,conjTranspose_apply,rowTensor,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.sum_mul_sum,star_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [Fintype κ] [Fintype ν] in
theorem tensor_disk (z : ℂ) (A : PolyMatrix ι κ) (B : PolyMatrix ι ν) :
    atDisk z (rowTensor A B) = rowTensor (atDisk z A) (atDisk z B) := by
  ext i j
  exact map_mul (eval₂RingHom Complex.ofRealHom z) _ _

variable [DecidableEq ι]

theorem tensor_inner {A : PolyMatrix ι κ} {B : PolyMatrix ι ν}
    (ha : InnerRows A) (hb : InnerRows B) : InnerRows (rowTensor A B) := by
  intro z hz
  rw [tensor_disk,tensor_complex,ha z hz,hb z hz]
  ext i j
  simp only [hadamard_apply,Matrix.one_apply]
  split <;> simp

variable [Fintype ι] {L H U : Family ι} {m n : ℕ}

theorem product_order (hl : Depth m L) (hh : Depth n H) (hu : Depth N U) :
    Below (hadamard (metric m L) (metric n H)) (metric N U) ↔
      ∀ x ∈ L, ∀ y ∈ H, x * y ∈ U := by
  unfold metric
  rw [← tensor_gram,comparison_iff (frame_det hu) (frame_inner _ _)
    (tensor_inner (frame_inner _ _) (frame_inner _ _))]
  constructor
  · rintro ⟨S,hs⟩ x hx y hy
    obtain ⟨u,rfl⟩ := (represents hl x).mp hx
    obtain ⟨v,rfl⟩ := (represents hh y).mp hy
    rw [← tensor_apply,← hs,← mulVec_mulVec]
    exact (represents hu _).mpr ⟨_,rfl⟩
  · intro h
    apply (solve_columns _ _).mpr
    rintro ⟨i,j⟩
    rw [col_tensor]
    exact (represents hu _).mp
      (h _ (cols_mem (represents hl) i) _ (cols_mem (represents hh) j))

/-- The equations for a law refer only to its metric, with the given
coordinates of the labels. -/
def AlgebraMetric (G : PolyMatrix ι ι) :=
  G *ᵥ (1 : VectorPolys ι) = 1 ∧ Below (hadamard G G) G

theorem algebra_metric (h : Depth N L) :
    AlgebraMetric (metric N L) ↔ (1 : VectorPolys ι) ∈ L ∧ ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L := by
  have he : C ∘ (1 : ι → ℝ) = (1 : VectorPolys ι) := funext fun _ => map_one C
  have hm := metric_fixed h 1
  rw [he] at hm
  rw [AlgebraMetric,hm,product_order h h h]

/-- Recover the embedded algebra without a choice of its generators. -/
def recovered {L : Family ι} (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    Subalgebra ℝ (Orders ι N) where
  carrier := jets N L
  zero_mem' := (jets N L).zero_mem
  add_mem' := (jets N L).add_mem
  one_mem' := by
    exact ⟨1,((algebra_metric h).mp a).1,map_one (cut N)⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,((algebra_metric h).mp a).2 _ hx _ hy,map_mul (cut N) _ _⟩
  algebraMap_mem' c := by
    exact ⟨_,L.smul_mem c ((algebra_metric h).mp a).1,by
      change cut N (c • 1) = _
      rw [map_smul,map_one,Algebra.smul_def,mul_one]⟩

theorem recover_law (h : Depth N L) :
    AlgebraMetric (metric N L) ↔ ∃ A : Subalgebra ℝ (Orders ι N),
      (∀ u, (fun _ : ι => u) ∈ A) ∧ liftLaw A = L := by
  rw [algebra_metric h]
  constructor
  · intro hL
    refine ⟨recovered h ((algebra_metric h).mpr hL),?_,Submodule.ext h.mem⟩
    intro u
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective u
    have hc : (fun _ : ι => p) ∈ L := by
      have he : p • (1:VectorPolys ι) = fun _ : ι => p := funext fun _ => mul_one _
      rw [← he]
      exact h.1 _ _ hL.1
    exact ⟨_,hc,rfl⟩
  · rintro ⟨A,_,rfl⟩
    constructor
    · rw [lifted,map_one]
      exact A.one_mem
    · intro x hx y hy
      rw [lifted,map_mul]
      exact A.mul_mem hx hy

end
end HilbertMetric.PolynomialFrame
