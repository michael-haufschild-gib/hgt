import GaloisForLFunctions.HilbertMetric.Kernels.LocalReadings

/-!
# Multiplication under local comparison

Tensoring readings at the same site takes two locally bounded
comparisons to a third. This transports the test for closure under
multiplication to arbitrary positive kernels.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

def pair (G H : Path ι) : Path ι := fun t => hadamard (G t) (H t)

omit [DecidableEq ι] in
theorem psd {A : Matrix ι ι ℝ} (s : Aᵀ = A) (h : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · rwa [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  rw [star_trivial]
  exact h x

omit [DecidableEq ι] in
theorem Dominated.right {R : Path ι} (d : Dominated G H)
    (g : Nonnegative G) (h : Nonnegative H) (r : Nonnegative R) :
    Dominated (pair G R) (pair H R) := by
  obtain ⟨c,hc⟩ := d
  refine ⟨c,?_⟩
  filter_upwards [hc,g,h,r] with t ht hg hh hr x
  have hD : (c^2 • H t - G t).PosSemidef := by
    apply psd
    · rw [transpose_sub,transpose_smul,hg.1,hh.1]
    intro y
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,sub_nonneg]
    exact ht y
  have e : hadamard (c^2 • H t - G t) (R t) = c^2 • pair H R t - pair G R t := by
    ext i j
    simp only [pair,hadamard_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_mul,mul_assoc]
  have he := hD.hadamard (psd hr.1 hr.2)
  rw [e] at he
  have hq := (posSemidef_iff_dotProduct_mulVec.mp he).2 x
  rwa [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
    sub_nonneg] at hq

omit [DecidableEq ι] in
theorem Dominated.pairwise {R S : Path ι} (d : Dominated G H) (e : Dominated R S)
    (g : Nonnegative G) (h : Nonnegative H) (r : Nonnegative R) (s : Nonnegative S) :
    Dominated (pair G R) (pair H S) := by
  refine (d.right g h r).trans ?_
  have eq (A B : Path ι) : pair A B = pair B A := funext fun _ => hadamard_comm _ _
  rw [eq H R,eq H S]
  exact e.right r s h

variable {L M U : Family ι} {m n : ℕ} {F : Path ι}

theorem nonnegative_metric (N : ℕ) (L : Family ι) : Nonnegative (evals (metric N L)) := by
  apply Eventually.of_forall
  intro t
  constructor
  · rw [evals,metric,gram_scale,transpose_mul,transpose_transpose]
  · intro x
    change 0 ≤ form (gram (frame N L)) t x
    rw [gram_form]
    exact sq_nonneg _

omit [DecidableEq ι] in
theorem eval_pair (A B : PolyMatrix ι ι) :
    pair (evals (gram A)) (evals (gram B)) = evals (gram (rowTensor A B)) := by
  rw [tensor_gram]
  funext t
  ext i j
  change eval t (gram A i j) * eval t (gram B i j) = eval t (gram A i j * gram B i j)
  rw [eval_mul]

/-- All products of attainable signals from the first two kernels
are attainable in the third exactly under this joint quadratic bound. -/
theorem Model.products (a : Model G N L) (b : Model H n M) (u : Model F m U)
    (g : Nonnegative G) (h : Nonnegative H) :
    Dominated (pair G H) F ↔ ∀ x ∈ L, ∀ y ∈ M, x * y ∈ U := by
  have l := nonnegative_metric N L
  have r := nonnegative_metric n M
  have e : pair (evals (metric N L)) (evals (metric n M)) =
      evals (gram (rowTensor (frame N L) (frame n M))) := eval_pair _ _
  constructor
  · intro hF
    have hc := (a.2.2.pairwise b.2.2 l g r h).trans hF
    rw [e,u.columns] at hc
    intro x hx y hy
    obtain ⟨v,rfl⟩ := (represents a.1 x).mp hx
    obtain ⟨w,rfl⟩ := (represents b.1 y).mp hy
    obtain ⟨S,hS⟩ := (solve_columns (frame m U) _).mpr
      (fun j => (represents u.1 _).mp (hc j))
    rw [← tensor_apply,← hS,← mulVec_mulVec]
    exact (represents u.1 _).mpr ⟨_,rfl⟩
  · intro hp
    refine (a.2.1.pairwise b.2.1 g l h r).trans ?_
    rw [e,u.columns]
    rintro ⟨i,j⟩
    rw [col_tensor]
    exact hp _ (cols_mem (represents a.1) i) _ (cols_mem (represents b.1) j)

theorem Model.algebra (a : Model G N L) (g : Nonnegative G) :
    ((∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ x : ι → ℝ,
      (x ⬝ᵥ 1)^2 ≤ c^2 * (x ⬝ᵥ (G t *ᵥ x))) ∧ Dominated (pair G G) G) ↔
      AlgebraMetric (metric N L) := by
  have one (t : ℝ) : readAt t (1 : VectorPolys ι) = 1 := funext fun _ => eval_one
  rw [algebra_metric a.1,a.signal,a.products a a g g]
  simp only [one]

end LocalGram

end
end HilbertMetric.PolynomialFrame
