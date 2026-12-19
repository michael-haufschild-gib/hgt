import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticComparison

/-!
# Adding independent sources

Order by bounded comparison turns addition of nonnegative kernels
into a least upper bound. Adding a single polynomial signal gives
a rank-one kernel with a directly readable quadratic form.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] {G H F : Path ι}

theorem Dominated.refl (G : Path ι) : Dominated G G :=
  ⟨1,Eventually.of_forall fun _ _ => by rw [one_pow,one_mul]⟩

omit [Fintype ι] in
theorem Entries.plus (g : Entries G) (h : Entries H) : Entries (G+H) :=
  fun i j => (g i j).fun_add (h i j)

theorem Nonnegative.plus (g : Nonnegative G) (h : Nonnegative H) :
    Nonnegative (G+H) := by
  filter_upwards [g,h] with t a b
  rw [Pi.add_apply,transpose_add,a.1,b.1]
  refine ⟨rfl,fun x => ?_⟩
  rw [add_mulVec,dotProduct_add]
  exact add_nonneg (a.2 x) (b.2 x)

theorem sum_left (G : Path ι) (h : Nonnegative H) : Dominated G (G+H) := by
  refine ⟨1,?_⟩
  filter_upwards [h] with t b x
  rw [one_pow,one_mul,Pi.add_apply,add_mulVec,dotProduct_add]
  exact le_add_of_nonneg_right (b.2 x)

theorem sum_right (H : Path ι) (g : Nonnegative G) : Dominated H (G+H) := by
  rw [add_comm]
  exact sum_left H g

theorem Dominated.plus (d : Dominated G F) (e : Dominated H F) :
    Dominated (G+H) F := by
  obtain ⟨c,hc⟩ := d
  obtain ⟨u,hu⟩ := e
  refine ⟨Real.sqrt (c^2+u^2),?_⟩
  filter_upwards [hc,hu] with t a b x
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),Pi.add_apply,
    add_mulVec,dotProduct_add,add_mul]
  exact add_le_add (a x) (b x)

def channel (b : VectorPolys ι) : Path ι := fun t =>
  Matrix.of fun i j => readAt t b i * readAt t b j

omit [Fintype ι] in
theorem channel_entries (b : VectorPolys ι) : Entries (channel b) :=
  fun i j => (polynomial (b i)).fun_mul (polynomial (b j))

theorem channel_form (b : VectorPolys ι) (t : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (channel b t *ᵥ x) = (x ⬝ᵥ readAt t b)^2 := by
  have he : channel b t *ᵥ x = (readAt t b ⬝ᵥ x) • (readAt t b) := by
    funext i
    simp only [mulVec,dotProduct,channel,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,
      mul_assoc,← Finset.mul_sum]
    exact mul_comm _ _
  rw [he,dotProduct_smul,smul_eq_mul,dotProduct_comm (readAt t b),sq]

theorem channel_nonnegative (b : VectorPolys ι) : Nonnegative (channel b) := by
  apply Eventually.of_forall
  refine fun t => ⟨?_,fun x => ?_⟩
  · ext i j
    exact mul_comm (readAt t b j) (readAt t b i)
  rw [channel_form]
  exact sq_nonneg _

end LocalGram

end
end HilbertMetric.PolynomialFrame
