import GaloisForLFunctions.HilbertMetric.Kernels.MetricRestriction

/-!
# When the first plane splits off

The image at zero always consists of possible leading values. If all
those values are also admissible as constant signals, orthogonal
reduction agrees with taking the inverse image under one pure shift.
This supplies a recursion for separation of the powers.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable {L : Family ι}

/-- A single homogeneous part of an input vector. -/
def part (j : ℕ) (x : VectorPolys ι) :=
  (X:ℝ[X])^j • (C ∘ fun i => (x i).coeff j)

/-- Powers may be requested separately without coupling. -/
def Split (L : Family ι) := ∀ x ∈ L, ∀ j, part j x ∈ L

def HasConstants (L : Family ι) := ∀ v ∈ value L, C ∘ v ∈ L

theorem first_part (x : VectorPolys ι) : part 0 x = C ∘ readAt 0 x := by
  rw [part,pow_zero,one_smul]
  exact congrArg (C ∘ ·) (funext fun i => coeff_zero_eq_eval_zero (x i))

theorem Split.constants (h : Split L) : HasConstants L := by
  rintro _ ⟨x,hx,rfl⟩
  rw [← first_part]
  exact h x hx 0

theorem remainder {x : VectorPolys ι} :
    ∃ y, x = C ∘ readAt 0 x + (X:ℝ[X]) • y := by
  have hz : readAt 0 (x - C ∘ readAt 0 x) = 0 := by
    rw [map_sub,show readAt 0 (C ∘ readAt 0 x) = readAt 0 x from funext fun _ => eval_C,sub_self]
  obtain ⟨y,hy⟩ := (read_zero _).mp hz
  exact ⟨y,(sub_eq_iff_eq_add'.mp hy)⟩

theorem part_next (v : ι → ℝ) (y : VectorPolys ι) (n : ℕ) :
    part (n+1) (C ∘ v + (X:ℝ[X]) • y) = (X:ℝ[X]) • part n y := by
  simp only [part,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    coeff_add,coeff_C,Nat.succ_ne_zero,if_false,zero_add,coeff_X_mul,← mul_smul,pow_succ']

variable [Fintype ι] [DecidableEq ι]

theorem fixed_in (h : Depth N L) (hc : HasConstants L) (x : VectorPolys ι) :
    fixed (value L) *ᵥ x ∈ L := by
  have he : fixed (value L) *ᵥ x = ∑ j, x j • (fixed (value L)).col j := by
    funext i
    rw [mulVec,dotProduct,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he]
  refine Submodule.sum_mem L fun j _ => h.1 _ _ (hc _ ?_)
  have hx := proj_in (value L) (Pi.single j 1)
  rw [mulVec_single_one] at hx
  exact hx

theorem pure_shift (h : Depth N L) (hc : HasConstants L) (x : VectorPolys ι) :
    x ∈ peel L ↔ (X : ℝ[X]) • x ∈ L := by
  have hm := fixed_in h hc x
  have ha := L.sub_mem hm (h.1 X _ hm)
  have he : step (value L) *ᵥ x =
      (fixed (value L) *ᵥ x - (X:ℝ[X]) • (fixed (value L) *ᵥ x)) + (X:ℝ[X]) • x := by
    rw [step,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,smul_sub]
    abel
  rw [in_peel,he]
  exact ⟨fun hx => by simpa only [add_sub_cancel_left] using L.sub_mem hx ha,
    L.add_mem ha⟩

theorem shift_down (h : Depth N L) (hc : HasConstants L) {x : VectorPolys ι} (hx : x ∈ L) :
    ∃ y ∈ peel L, x = C ∘ readAt 0 x + (X:ℝ[X]) • y := by
  obtain ⟨y,hy⟩ := remainder (x := x)
  refine ⟨y,(pure_shift h hc _).mpr ?_,hy⟩
  have he : x - C ∘ readAt 0 x = (X:ℝ[X]) • y := sub_eq_iff_eq_add'.mpr hy
  rw [← he]
  exact L.sub_mem hx (hc _ (read_mem hx))

theorem split_step (h : Depth N L) : Split L ↔ HasConstants L ∧ Split (peel L) := by
  constructor
  · intro hs
    refine ⟨hs.constants,fun y hy j => (pure_shift h hs.constants _).mpr ?_⟩
    have hx := hs _ ((pure_shift h hs.constants _).mp hy) (j+1)
    have he := part_next (0 : ι → ℝ) y j
    rw [show C ∘ (0 : ι → ℝ) = (0:VectorPolys ι) from funext fun _ => map_zero C,zero_add] at he
    exact he ▸ hx
  · rintro ⟨hc,hs⟩ x hx (_|n)
    · rw [first_part]
      exact hc _ (read_mem hx)
    · obtain ⟨y,hy,he⟩ := shift_down h hc hx
      rw [he,part_next]
      exact (pure_shift h hc _).mp (hs _ hy n)

end
end HilbertMetric.PolynomialFrame
