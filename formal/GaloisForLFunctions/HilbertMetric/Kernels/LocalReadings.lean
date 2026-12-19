import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticComparison
import GaloisForLFunctions.HilbertMetric.Kernels.LagMetric
import GaloisForLFunctions.HilbertMetric.Kernels.MetricReadings

/-!
# Recovering a family from a local comparison

Two-sided comparison with a frame determines the family, without a
prescribed precision. The smallest even power needed for a relative
bound measures the directed delay. Rank-one tests recover all signals.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

variable {L M : Family ι} {n : ℕ}

/-- A germ with the same scale-dependent bounds as the canonical metric. -/
def Model (G : Path ι) (N : ℕ) (L : Family ι) :=
  Depth N L ∧ Dominated G (evals (metric N L)) ∧ Dominated (evals (metric N L)) G

def shift (m : ℕ) (G : Path ι) : Path ι := fun t => t^(2*m) • G t

omit [DecidableEq ι] in
theorem Dominated.shifted (e : Dominated G H) (m : ℕ) :
    Dominated (shift m G) (shift m H) := by
  obtain ⟨c,hc⟩ := e
  refine ⟨c,?_⟩
  filter_upwards [hc] with t ht x
  simp only [shift,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [mul_left_comm (c^2),pow_mul]
  exact mul_le_mul_of_nonneg_left (ht x) (pow_nonneg (sq_nonneg _) _)

theorem near : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| ≤ 1 :=
  ((tendsto_id.mono_left (nhdsWithin_le_nhds :
    𝓝[≠] (0:ℝ) ≤ 𝓝 0)).abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)).mono
    fun _ h => h.le

theorem Model.delay (a : Model G N L) (b : Model H n M) (m : ℕ) :
    Dominated (shift m H) G ↔ lag L M ≤ m := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := ((b.2.2.shifted m).trans h).trans a.2.1
    apply (lag_germ a.1 b.1 m).mpr
    refine ⟨c,hc.frequently.mono fun t ht x => ?_⟩
    simpa only [form,evals,shift,smul_mulVec,dotProduct_smul,smul_eq_mul] using ht x
  · intro h
    refine (b.2.1.shifted m).trans (Dominated.trans ?_ a.2.2)
    refine ⟨1,?_⟩
    filter_upwards [near] with t ht x
    simp only [shift,smul_mulVec,dotProduct_smul,smul_eq_mul,one_pow,one_mul]
    exact (lag_interval a.1 b.1 m).mp h t ht x

theorem Model.order (a : Model G N L) (b : Model H n M) :
    Dominated H G ↔ M ≤ L := by
  have e : shift 0 H = H := funext fun t => by rw [shift,mul_zero,pow_zero,one_smul]
  simpa only [e,Nat.le_zero,lag_zero a.1] using a.delay b 0

theorem Model.unique (a : Model G N L) (b : Model G n M) : M = L := by
  have h : Dominated G G := a.2.1.trans a.2.2
  exact le_antisymm ((a.order b).mp h) ((b.order a).mp h)

omit [DecidableEq ι] in
theorem local_of_interval {A B : PolyMatrix ι ι} {c : ℝ} (h : Below A B c) :
    Dominated (evals A) (evals B) :=
  ⟨c,near.mono fun t ht => h t ht⟩

theorem Model.columns (a : Model G N L) [Fintype κ] (A : PolyMatrix ι κ) :
    Dominated (evals (gram A)) G ↔ ∀ j, A.col j ∈ L := by
  constructor
  · intro e
    obtain ⟨c,hc⟩ := e.trans a.2.1
    obtain ⟨S,he⟩ := divide_of_bound (B := A) (frame_det a.1) (c := c) hc.frequently
    exact fun j => (represents a.1 _).mpr ((solve_columns _ _).mp ⟨S,he⟩ j)
  · intro h
    obtain ⟨_,he⟩ := (column_test a.1 A).mpr h
    exact (local_of_interval he).trans a.2.2

theorem Model.signal (a : Model G N L) (b : VectorPolys ι) :
    b ∈ L ↔ ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ x : ι → ℝ,
        (x ⬝ᵥ readAt t b)^2 ≤ c^2 * (x ⬝ᵥ (G t *ᵥ x)) := by
  let B : PolyMatrix ι Unit := Matrix.of fun i _ => b i
  have he (t : ℝ) (x : ι → ℝ) :
      x ⬝ᵥ (evals (gram B) t *ᵥ x) = (x ⬝ᵥ readAt t b)^2 := by
    change form (gram B) t x = _
    rw [gram_form,sum_squares,Fintype.sum_unique]
    rfl
  have hc : b ∈ L ↔ ∀ j, B.col j ∈ L := ⟨fun hb _ => hb,fun hb => hb ()⟩
  rw [hc,← a.columns]
  simp only [Dominated,he]

end LocalGram

end
end HilbertMetric.PolynomialFrame
