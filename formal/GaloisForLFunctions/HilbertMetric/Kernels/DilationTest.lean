import GaloisForLFunctions.HilbertMetric.Kernels.SuccessivePlanes

/-!
# A single dilation detects separation into powers

For a positive ratio different from one, invariance under a single
dilation forces all homogeneous parts to occur separately. To strip a
constant term from a vector, successively eliminate the first remaining
power by a linear combination of the vector and its dilation.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable {L : Family ι} {s : ℝ}

def dilate (s : ℝ) (x : VectorPolys ι) : VectorPolys ι :=
  fun i => (x i).comp (C s * X)

def StableAt (L : Family ι) (s : ℝ) := ∀ x ∈ L, dilate s x ∈ L

theorem dilate_read (s t : ℝ) (x : VectorPolys ι) :
    readAt t (dilate s x) = readAt (s*t) x := by
  funext i
  change eval t ((x i).comp (C s * X)) = eval (s*t) (x i)
  rw [eval_comp,eval_mul,eval_C,eval_X]

theorem dilate_add (s : ℝ) (x y : VectorPolys ι) :
    dilate s (x+y) = dilate s x + dilate s y :=
  funext fun _ => add_comp

theorem dilate_const (s : ℝ) (v : ι → ℝ) : dilate s (C ∘ v) = C ∘ v :=
  funext fun _ => C_comp

theorem dilate_power (s : ℝ) (x : VectorPolys ι) (n : ℕ) :
    dilate s ((X:ℝ[X])^n • x) = s^n • ((X:ℝ[X])^n • dilate s x) := by
  funext i
  change (X^n * x i).comp (C s * X) = s^n • (X^n * dilate s x i)
  rw [mul_comp,pow_comp,X_comp,mul_pow,← map_pow,mul_assoc,Polynomial.C_mul']
  rfl

theorem dilate_X (s : ℝ) (x : VectorPolys ι) :
    dilate s ((X:ℝ[X]) • x) = s • ((X:ℝ[X]) • dilate s x) := by
  simpa only [pow_one] using dilate_power s x 1

theorem power_ne_one (hs : 0 < s) (hne : s ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    1 - s^n ≠ 0 := by
  apply sub_ne_zero.mpr
  rcases lt_or_gt_of_ne hne with h|h
  · exact (pow_lt_one₀ hs.le h hn).ne'
  · exact (one_lt_pow₀ h hn).ne

theorem StableAt.improve (ha : StableAt L s) (hs : 0 < s) (hne : s ≠ 1) (v : ι → ℝ)
    {x : VectorPolys ι} {n : ℕ} (hn : n ≠ 0) (hx : C ∘ v + (X:ℝ[X])^n • x ∈ L) :
    ∃ y, C ∘ v + (X:ℝ[X])^(n+1) • y ∈ L := by
  have hz : readAt 0 (dilate s x - x) = 0 := by
    rw [map_sub,dilate_read,mul_zero,sub_self]
  obtain ⟨y,hy⟩ := (read_zero _).mp hz
  have hh := L.sub_mem (ha _ hx) (L.smul_mem (s^n) hx)
  have he : C ∘ v - s^n • (C ∘ v) = (1 - s^n) • (C ∘ v) := by rw [sub_smul,one_smul]
  rw [dilate_add,dilate_const,dilate_power,smul_add,add_sub_add_comm,he,← smul_sub,
    ← smul_sub,hy,← mul_smul,← pow_succ] at hh
  have hu := L.smul_mem ((1-s^n)⁻¹) hh
  rw [smul_add,inv_smul_smul₀ (power_ne_one hs hne hn),smul_comm (s^n) ((X:ℝ[X])^(n+1)),
    smul_comm ((1-s^n)⁻¹) ((X:ℝ[X])^(n+1))] at hu
  exact ⟨_,hu⟩

theorem StableAt.constants (ha : StableAt L s) (hs : 0 < s) (hne : s ≠ 1)
    (h : Depth N L) : HasConstants L := by
  rintro _ ⟨x,hx,rfl⟩
  have hi (n : ℕ) : ∃ y, C ∘ readAt 0 x + (X:ℝ[X])^(n+1) • y ∈ L := by
    induction n with
    | zero =>
      obtain ⟨y,hy⟩ := remainder (x := x)
      exact ⟨y,by rw [pow_one,← hy];exact hx⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      exact ha.improve hs hne _ (Nat.succ_ne_zero _) hy
  obtain ⟨y,hy⟩ := hi N
  rw [pow_succ,mul_smul] at hy
  simpa only [add_sub_cancel_right] using L.sub_mem hy (h.2 ((X:ℝ[X]) • y))

variable [Fintype ι] [DecidableEq ι]

theorem Split.stable (hs : Split L) (h : Depth N L) (a : ℝ) : StableAt L a := by
  induction N generalizing L with
  | zero => rw [h.zero];exact fun _ _ => trivial
  | succ n ih =>
    intro x hx
    obtain ⟨hc,hp⟩ := (split_step h).mp hs
    obtain ⟨y,hy,he⟩ := shift_down h hc hx
    rw [he,dilate_add,dilate_const,dilate_X]
    exact L.add_mem (hc _ (read_mem hx)) (L.smul_mem _
      ((pure_shift h hc _).mp (ih hp h.peel_depth y hy)))

theorem stable_iff_split (h : Depth N L) (hs : 0 < s) (hne : s ≠ 1) :
    StableAt L s ↔ Split L := by
  refine ⟨?_,fun hL => hL.stable h s⟩
  induction N generalizing L with
  | zero => rw [h.zero];exact fun _ _ _ _ => trivial
  | succ n ih =>
    intro ha
    have hc := ha.constants hs hne h
    apply (split_step h).mpr
    refine ⟨hc,ih h.peel_depth (fun x hx => (pure_shift h hc _).mpr ?_)⟩
    have hh := ha _ ((pure_shift h hc _).mp hx)
    rw [dilate_X] at hh
    have hk := L.smul_mem s⁻¹ hh
    rwa [inv_smul_smul₀ (ne_of_gt hs)] at hk

end
end HilbertMetric.PolynomialFrame
