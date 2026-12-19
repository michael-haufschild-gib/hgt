import GaloisForLFunctions.HilbertMetric.Kernels.CollisionFrame
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Polynomial

/-!
# Detecting membership by measurements at separated scales

For the polynomial frame of a family L, a polynomial target admits bounded
pointwise interpolants along any one accumulating set exactly when it
belongs to L. The adjugate and the determinant give a polynomial lift.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology

/-- A uniform inequality on any accumulating set forces divisibility. -/
theorem vanishes {p : ℝ[X]} {C : ℝ} (n : ℕ)
    (h : ∃ᶠ t in 𝓝[≠] (0:ℝ), |eval t p| ≤ |t|^n * C) :
    (X:ℝ[X])^n ∣ p := by
  induction n generalizing p with
  | zero => rw [pow_zero];exact one_dvd _
  | succ n ih =>
    have hz : X ∣ p := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      by_contra hn
      have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t|^(n+1) * C < |eval t p| := by
        have ht : Tendsto (fun t : ℝ => |t|^(n+1) * C) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
          simpa only [id_eq,abs_zero,zero_pow (Nat.succ_ne_zero _),zero_mul] using
            ((tendsto_id.mono_left (nhdsWithin_le_nhds :
              𝓝[≠] (0:ℝ) ≤ 𝓝 0)).abs.pow (n+1)).mul_const C
        exact ht.eventually_lt ((p.continuous.tendsto _).abs.mono_left nhdsWithin_le_nhds)
          (abs_pos.mpr hn)
      obtain ⟨_,hle,hlt⟩ := (h.and_eventually he).exists
      exact hlt.not_ge hle
    obtain ⟨q,rfl⟩ := hz
    rw [pow_succ']
    apply mul_dvd_mul_left _ (ih ?_)
    apply (h.and_eventually self_mem_nhdsWithin).mono
    rintro t ⟨ht,ht0⟩
    have hne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
    rw [eval_mul,eval_X,abs_mul,pow_succ',mul_assoc] at ht
    exact (mul_le_mul_iff_right₀ (abs_pos.mpr hne)).mp ht

theorem bounded [Fintype ι] (x : VectorPolys ι) :
    ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, |readAt t x i| ≤ c := by
  refine ⟨(∑ i, |eval 0 (x i)|) + 1, eventually_all.mpr fun i => ?_⟩
  have hb : |eval 0 (x i)| ≤ ∑ j, |eval 0 (x j)| :=
    Finset.single_le_sum (f := fun j => |eval 0 (x j)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  exact ((((x i).continuous.tendsto 0).abs.mono_left nhdsWithin_le_nhds).eventually_lt_const
    (lt_add_of_le_of_pos hb one_pos)).mono fun _ h => h.le

variable [Fintype ι]

/-- The source can vary freely. A common bound is required only along
a set accumulating at zero. -/
def Fits (M : PolyMatrix ι ι) (b : VectorPolys ι) :=
  ∃ c : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ x : ι → ℝ, (∀ i, |x i| ≤ c) ∧
    atScale t M *ᵥ x = readAt t b

theorem fits_product (M : PolyMatrix ι ι) (y : VectorPolys ι) : Fits M (M *ᵥ y) := by
  obtain ⟨c,hc⟩ := bounded y
  exact ⟨c,hc.frequently.mono fun t ht => ⟨readAt t y,ht,(read_mulVec _ _ _).symm⟩⟩

variable [DecidableEq ι]

theorem numerator {M : PolyMatrix ι ι} {d : ℕ} (hd : M.det = X^d)
    {b : VectorPolys ι} {t : ℝ} {x : ι → ℝ} (hx : atScale t M *ᵥ x = readAt t b) :
    readAt t (M.adjugate *ᵥ b) = t^d • x := by
  have he : atScale t M.adjugate * atScale t M = (t^d) • 1 := by
    unfold atScale
    rw [← Matrix.map_mul,Matrix.adjugate_mul,hd]
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    change eval t (X^d * (if i = j then 1 else 0)) = _
    rw [eval_mul,eval_pow,eval_X]
    split <;> simp
  rw [read_mulVec,← hx,mulVec_mulVec,he,smul_mulVec,one_mulVec]

theorem fits_iff {M : PolyMatrix ι ι} {d : ℕ} (hd : M.det = X^d) (b : VectorPolys ι) :
    Fits M b ↔ ∃ y, M *ᵥ y = b := by
  constructor
  · rintro ⟨c,hc⟩
    have hdv (i : ι) : X^d ∣ (M.adjugate *ᵥ b) i := by
      apply vanishes (C := c)
      apply hc.mono
      rintro t ⟨x,hx,he⟩
      change |readAt t (M.adjugate *ᵥ b) i| ≤ _
      rw [numerator hd he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (pow_nonneg (abs_nonneg _) _)
    choose y hy using hdv
    have he : M.adjugate *ᵥ b = (X : ℝ[X])^d • y := funext hy
    have h := congrArg M.mulVec he
    rw [mulVec_mulVec,mul_adjugate,hd,smul_mulVec,one_mulVec,mulVec_smul] at h
    exact ⟨y,funext fun i => mul_left_cancel₀ (pow_ne_zero d (X_ne_zero (R := ℝ)))
      (congrFun h.symm i)⟩
  · rintro ⟨y,rfl⟩
    exact fits_product M y

theorem reads {L : Family ι} (h : Depth N L) (b : VectorPolys ι) :
    Fits (frame N L) b ↔ b ∈ L :=
  (fits_iff (frame_det h) b).trans (represents h _).symm

end
end HilbertMetric.PolynomialFrame
