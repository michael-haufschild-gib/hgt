import GaloisForLFunctions.HilbertMetric.Kernels.DirectedLag

/-!
# A distance read by comparing lengths

Multiplication by X^m carries one family into another if and only if
the squared lengths of the first, multiplied by t^(2m), are bounded
by those of the second throughout the unit interval. Any constant on
any set accumulating at zero implies this sharp comparison.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open Filter Topology

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n m : ℕ}

theorem absorbs_iff_divides (h : Depth N L) (k : Depth n H) (m : ℕ) :
    Absorbs L H m ↔ ∃ S, frame N L * S = (X:ℝ[X])^m • frame n H := by
  constructor
  · intro he
    apply (solve_columns _ _).mpr
    intro j
    exact (represents h _).mp (he _ (cols_mem (represents k) j))
  · rintro ⟨S,hs⟩ x hx
    obtain ⟨y,rfl⟩ := (represents k _).mp hx
    exact (represents h _).mpr ⟨S *ᵥ y,by rw [mulVec_mulVec,hs,smul_mulVec]⟩

theorem inner_shift (A : PolyMatrix ι ι) (ha : InnerRows A) (m : ℕ) :
    InnerRows ((X:ℝ[X])^m • A) := by
  have he : delay (fun _ : ι => m) * A = (X:ℝ[X])^m • A := by
    ext i j
    rw [delay,diagonal_mul]
    rfl
  rw [← he]
  exact (delay_inner _).product ha

omit [DecidableEq ι] in
theorem gram_shift (M : PolyMatrix ι ι) (m : ℕ) :
    gram ((X:ℝ[X])^m • M) = (X:ℝ[X])^(2*m) • gram M := by
  rw [gram,transpose_smul,smul_mul_assoc,mul_smul_comm,← mul_smul,← pow_add,← two_mul,gram]

theorem lag_interval (h : Depth N L) (k : Depth n H) (m : ℕ) :
    lag L H ≤ m ↔ ∀ t : ℝ, |t| ≤ 1 → ∀ x,
      t^(2*m) * form (metric n H) t x ≤ form (metric N L) t x := by
  rw [lag_le_iff h,absorbs_iff_divides h k,← comparison_iff (frame_det h)
    (frame_inner _ _) (inner_shift _ (frame_inner _ _) _),below_one,gram_shift]
  simp only [form_smul,eval_pow,eval_X,metric]

theorem lag_germ (h : Depth N L) (k : Depth n H) (m : ℕ) :
    lag L H ≤ m ↔ ∃ c : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ), ∀ x,
      t^(2*m) * form (metric n H) t x ≤ c^2 * form (metric N L) t x := by
  constructor
  · intro he
    have hu := (tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0:ℝ) ≤ 𝓝 0)).abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)
    exact ⟨1,hu.frequently.mono fun t ht x => by
      rw [one_pow,one_mul];exact (lag_interval h k m).mp he t ht.le x⟩
  · rintro ⟨c,hc⟩
    rw [lag_le_iff h,absorbs_iff_divides h k]
    apply divide_of_bound (frame_det h) (c := c)
    simp only [gram_shift,form_smul,eval_pow,eval_X]
    exact hc

end
end HilbertMetric.PolynomialFrame
