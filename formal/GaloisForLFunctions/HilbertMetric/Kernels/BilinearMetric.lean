import GaloisForLFunctions.HilbertMetric.Kernels.LinearMetric

/-!
# Fixed bilinear operations on two input families

Take the Kronecker product of the two metrics at the same parameter.
The comparison through a fixed real tensor is equivalent to preservation
of all products together with the ordinary norm bound for the linear map
on the Hilbert tensor product. No associativity or commutativity is used.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable {ν : Type*}

/-- Pure tensors with the same parameter on both sides. -/
def pureVec (x : VectorPolys ι) (y : VectorPolys κ) : VectorPolys (ι × κ) :=
  fun i => x i.1 * y i.2

theorem kron_col (A : PolyMatrix ι ι) (B : PolyMatrix κ κ) (j : ι) (k : κ) :
    (kronecker A B).col (j,k) = pureVec (A.col j) (B.col k) := rfl

theorem kron_disk (A : PolyMatrix ι ι) (B : PolyMatrix κ κ) (z : ℂ) :
    atDisk z (kronecker A B) = kronecker (atDisk z A) (atDisk z B) :=
  Matrix.ext fun _ _ => map_mul (eval₂RingHom Complex.ofRealHom z) _ _

theorem kron_scale (A : PolyMatrix ι ι) (B : PolyMatrix κ κ) (t : ℝ) :
    atScale t (kronecker A B) = kronecker (atScale t A) (atScale t B) :=
  Matrix.ext fun _ _ => eval_mul

variable [Fintype ι] [Fintype κ]

theorem kron_pure (A : PolyMatrix ι ι) (B : PolyMatrix κ κ)
    (x : VectorPolys ι) (y : VectorPolys κ) :
    kronecker A B *ᵥ pureVec x y = pureVec (A *ᵥ x) (B *ᵥ y) := by
  funext i
  simp only [mulVec,dotProduct,pureVec,
    Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem kron_gram (A : PolyMatrix ι ι) (B : PolyMatrix κ κ) :
    gram (kronecker A B) = kronecker (gram A) (gram B) := by
  exact (mul_kronecker_mul A Aᵀ B Bᵀ).symm

variable [DecidableEq ι] [DecidableEq κ]

theorem kron_inner {A : PolyMatrix ι ι} {B : PolyMatrix κ κ}
    (ha : InnerRows A) (hb : InnerRows B) : InnerRows (kronecker A B) := by
  intro z hz
  rw [kron_disk]
  unfold Matrix.kronecker
  rw [conjTranspose_kronecker,← mul_kronecker_mul,ha z hz,hb z hz,
    one_kronecker_one]

theorem kron_one (L : Family ι) (H : Family κ) (m n : ℕ) :
    atScale 1 (kronecker (frame m L) (frame n H)) = 1 := by
  rw [kron_scale,frame_one,frame_one]
  exact one_kronecker_one

variable [Fintype ν] [DecidableEq ν] {L : Family ι} {H : Family κ} {U : Family ν} {m n : ℕ}

theorem operation (hl : Depth m L) (hh : Depth n H) (hu : Depth N U)
    (R : PolyMatrix ν (ι × κ)) :
    (∃ S, frame N U * S = R * kronecker (frame m L) (frame n H)) ↔
      ∀ x ∈ L, ∀ y ∈ H, R *ᵥ pureVec x y ∈ U := by
  constructor
  · rintro ⟨S,hs⟩ x hx y hy
    obtain ⟨a,rfl⟩ := (represents hl _).mp hx
    obtain ⟨b,rfl⟩ := (represents hh _).mp hy
    rw [← kron_pure,mulVec_mulVec,← hs,← mulVec_mulVec]
    exact (represents hu _).mpr ⟨_,rfl⟩
  · intro hr
    apply (solve_columns _ _).mpr
    rintro ⟨i,j⟩
    rw [product_col,kron_col]
    exact (represents hu _).mp (hr _ (cols_mem (represents hl) i) _ (cols_mem (represents hh) j))

theorem exact_bilinear (hl : Depth m L) (hh : Depth n H) (hu : Depth N U)
    (R : Matrix ν (ι × κ) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Below (push R (kronecker (metric m L) (metric n H))) (metric N U) c ↔
      Controls R c ∧ ∀ x ∈ L, ∀ y ∈ H, constant R *ᵥ pureVec x y ∈ U := by
  unfold metric
  rw [← kron_gram,exact_bound (frame_det hu) (frame_inner _ _)
    (kron_inner (frame_inner _ _) (frame_inner _ _)) (frame_one _ _) (kron_one _ _ _ _) _ hc,
    operation hl hh hu]

theorem polynomial_bilinear (hl : Depth m L) (hh : Depth n H) (hu : Depth N U)
    (R : PolyMatrix ν (ι × κ)) :
    (∃ c, Below (R * kronecker (metric m L) (metric n H) * Rᵀ) (metric N U) c) ↔
      ∀ x ∈ L, ∀ y ∈ H, R *ᵥ pureVec x y ∈ U := by
  rw [← operation hl hh hu]
  unfold metric
  rw [← kron_gram,← image_gram]
  constructor
  · exact fun ⟨_,hc⟩ => divide_of_below (frame_det hu) hc
  · rintro ⟨S,hs⟩
    rw [← hs]
    exact gram_division _ _

end
end HilbertMetric.PolynomialFrame
