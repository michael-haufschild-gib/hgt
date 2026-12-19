import GaloisForLFunctions.HilbertMetric.Kernels.ForgettingInputs

/-!
# Fixed projection away from one site

A change of the omitted reading is a polynomial multiple of a
single coordinate vector. The changes preserving a complete law
are the multiples of one power of X.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

abbrev outside (i : ι) (L : Family ι) := onSites L (apart i)
abbrev level (i : ι) (L : Family ι) := lateness L (mark i)

theorem restrict_zero (i : ι) (p : ℝ[X]) :
    subset (apart i) (p • mark i) = 0 := by
  funext j
  have hn : j.val ≠ i := (Finset.mem_erase.mp j.property).1
  change p * mark i j.val = 0
  rw [mark_at,if_neg (Ne.symm hn),mul_zero]

theorem one_difference {x y : VectorPolys ι} :
    subset (apart i) x = subset (apart i) y ↔ ∃ p : ℝ[X], x = y + p • mark i := by
  constructor
  · intro e
    refine ⟨x i - y i,?_⟩
    funext j
    by_cases hj : i = j
    · subst j
      rw [Pi.add_apply,Pi.smul_apply,mark_at,if_pos rfl,smul_eq_mul,mul_one,add_comm,sub_add_cancel]
    have hj' : j ∈ apart i := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    rw [Pi.add_apply,Pi.smul_apply,mark_at,if_neg hj,smul_zero,add_zero]
    exact congrFun e ⟨j,hj'⟩
  rintro ⟨p,rfl⟩
  rw [map_add,restrict_zero,add_zero]

theorem relative (i : ι) (L H : Family ι) :
    outside i H ≤ outside i L ↔ ∀ x ∈ H, ∃ y ∈ L, ∃ p : ℝ[X], x = y + p • mark i := by
  constructor
  · intro e x hx
    obtain ⟨y,hy,he⟩ := e (show subset (apart i) x ∈ outside i H from ⟨x,hx,rfl⟩)
    exact ⟨y,hy,one_difference.mp he.symm⟩
  rintro h _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := h _ hx
  exact ⟨y,hy,(one_difference.mpr he).symm⟩

theorem outside_mono (i : ι) (e : L ≤ H) : outside i L ≤ outside i H :=
  Submodule.map_mono e

theorem outside_join (i : ι) (L H : Family ι) :
    outside i (L ⊔ H) = outside i L ⊔ outside i H :=
  by simp only [outside,onSites,Submodule.map_sup]

theorem outside_common (e : outside i L = outside i H) :
    outside i (L ⊔ H) = outside i L := by rw [outside_join,e,sup_idem]

theorem level_size (h : Depth N L) (i : ι) :
    loss (outside i L) + level i L = loss L :=
  drop_site h i

omit [Fintype ι] in
theorem level_le (h : Depth N L) (i : ι) :
    level i L ≤ N := lateness_le (h.2 _)

omit [Fintype ι] in
theorem level_anti (h : Depth N L) (i : ι) (e : L ≤ H) : level i H ≤ level i L :=
  lateness_le (e (at_lateness h _))

theorem level_eq (h : Depth N L) (k : Depth n H)
    (e : outside i L = outside i H) : level i L = level i H ↔ loss L = loss H := by
  have u := level_size h i
  have v := level_size k i
  rw [e] at u
  omega
end Deletion

end
end HilbertMetric.PolynomialFrame
