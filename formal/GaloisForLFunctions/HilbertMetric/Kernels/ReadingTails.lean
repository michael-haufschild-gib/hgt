import GaloisForLFunctions.HilbertMetric.Kernels.OneMissingSite

/-!
# Truncating the hidden coordinate

For a fixed outside projection every coarsening is obtained by
admitting an arbitrary tail of the missing coordinate. The level
is the length of the part still determined by the other coordinates.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

def ancestor (i : ι) (L : Family ι) (m : ℕ) :=
  extendBy L ((X:ℝ[X])^m • mark i)

omit [Fintype ι] in
theorem ancestor_depth (h : Depth N L) (i : ι) (m : ℕ) : Depth N (ancestor i L m) :=
  extend_depth h _

omit [Fintype ι] in
theorem ancestor_le (k : Depth n H) (L : Family ι) (i : ι) (m : ℕ) :
    ancestor i L m ≤ H ↔ L ≤ H ∧ level i H ≤ m := by
  rw [ancestor,extend_le k,level,lateness_iff k]

omit [Fintype ι] in
theorem below_ancestor (i : ι) (L : Family ι) (m : ℕ) : L ≤ ancestor i L m :=
  le_sup_left

theorem ancestor_outside (i : ι) (L : Family ι) (m : ℕ) :
    outside i (ancestor i L m) = outside i L := by
  refine le_antisymm ((relative _ _ _).mpr ?_) (outside_mono i (below_ancestor i L m))
  intro x hx
  obtain ⟨y,hy,_,⟨p,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨y,hy,p*X^m,congrArg (y+·) (mul_smul p (X^m) (mark i)).symm⟩

omit [Fintype ι] [DecidableEq ι] in
theorem later (h : Depth N L) (v : VectorPolys ι) (m : ℕ) :
    lateness L ((X:ℝ[X])^m • v) = lateness L v - m := by
  apply le_antisymm
  · rw [lateness_iff h,← mul_smul,← pow_add,← lateness_iff h]
    omega
  have e := at_lateness h ((X:ℝ[X])^m • v)
  rw [← mul_smul,← pow_add,← lateness_iff h] at e
  omega

theorem ancestor_level (h : Depth N L) (i : ι) (m : ℕ) :
    level i (ancestor i L m) = min m (level i L) := by
  have e := level_size (ancestor_depth h i m) i
  rw [ancestor_outside] at e
  have u := extend_loss h ((X:ℝ[X])^m • mark i)
  rw [later h] at u
  change loss (ancestor i L m) + (level i L - m) = loss L at u
  have v := level_size h i
  omega

theorem ancestor_class (k : Depth n H) (e : outside i L = outside i H) (hle : L ≤ H) :
    H = ancestor i L (level i H) := by
  refine le_antisymm ?_ ((ancestor_le k L i _).mpr ⟨hle,le_rfl⟩)
  intro x hx
  obtain ⟨y,hy,p,rfl⟩ := (relative _ _ _).mp e.ge x hx
  have hp : p • mark i ∈ H := by simpa only [add_sub_cancel_left] using H.sub_mem hx (hle hy)
  obtain ⟨q,hq⟩ := (lateness_dvd k (mark i) p).mp hp
  rw [hq,mul_comm,mul_smul]
  exact Submodule.mem_sup.mpr ⟨y,hy,_,⟨q,rfl⟩,rfl⟩
end Deletion

end
end HilbertMetric.PolynomialFrame
