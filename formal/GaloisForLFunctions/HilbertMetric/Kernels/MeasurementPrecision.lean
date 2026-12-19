import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SingleOperation
import GaloisForLFunctions.HilbertMetric.Kernels.ResponseFibre
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Finite state dimension and measurement precision

For finite real analytic rows, let the detector act on labelled analytic
data by the single operation of multiplication by t. It must forget all
data coming from a common analytic source. A discrepancy can be retained
in at most n states exactly when bounded vectors cannot fit the measured
data even to order O(|t|ⁿ) on a set accumulating at zero. The approximating
vectors need not depend continuously on t. There is no rank assumption.
-/

open Filter Topology Module Polynomial
open scoped RealInnerProductSpace
open HTGeometry.ConstraintRelativity.Continuation
namespace HilbertMetric.AnalyticResponse
noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Representatives of labelled analytic germs. Functions vanishing on
a punctured neighbourhood are invisible to every detector considered. -/
def regular (ι : Type*) : Submodule ℝ (ι → ℝ → ℝ) where
  carrier := {b | ∀ i, AnalyticAt ℝ (b i) 0}
  zero_mem' := fun _ => analyticAt_const
  add_mem' := fun {_ _} hx hy i => (hx i).add (hy i)
  smul_mem' c _ hx i := (show AnalyticAt ℝ (fun _ : ℝ => c) 0 from analyticAt_const).mul (hx i)

/-- The common parameter acts on all labels at once. -/
def shift (ι : Type*) : End ℝ (regular ι) where
  toFun b := ⟨timesParameter b,fun i => analyticAt_id.mul (b.property i)⟩
  map_add' := by
    intro b c
    apply Subtype.ext
    funext i t
    exact mul_add _ _ _
  map_smul' := by
    intro a b
    apply Subtype.ext
    funext i t
    exact mul_left_comm _ _ _

theorem shift_pow (n : ℕ) (b : regular ι) (i : ι) (t : ℝ) :
    ((shift ι ^ n) b).val i t = t^n * b.val i t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',End.mul_apply]
    change t * ((shift ι ^ n) b).val i t = _
    rw [ih,pow_succ',mul_assoc]

theorem shift_eval (p : ℝ[X]) (b : regular ι) (i : ι) (t : ℝ) :
    (aeval (shift ι) p b).val i t = p.eval t * b.val i t := by
  induction p using Polynomial.induction_on' with
  | add p q h g =>
    rw [map_add,LinearMap.add_apply,eval_add,add_mul,← h,← g]
    rfl
  | monomial n a =>
    rw [aeval_monomial,End.mul_apply,algebraMap_end_apply,eval_monomial]
    change a * ((shift ι ^ n) b).val i t = _
    rw [shift_pow,mul_assoc]

private theorem poly_regular (p : ℝ[X]) : AnalyticAt ℝ (fun t => p.eval t) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q h g =>
    simp only [eval_add]
    exact h.add g
  | monomial n a =>
    simp only [eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

variable [Fintype ι]

/-- Responses produced on a punctured neighbourhood by an analytic vector. -/
def realized (r : ι → ℝ → H) : Submodule ℝ (regular ι) :=
  (attainable Finset.univ r).submoduleOf (regular ι)

theorem mem_realized {r : ι → ℝ → H} {b : regular ι} :
    b ∈ realized r ↔ Liftable Finset.univ r b.val := Iff.rfl

theorem stable_realized (r : ι → ℝ → H) : Stable (single (shift ι)) (realized r) := by
  rintro _ b ⟨g,hg,e⟩
  refine ⟨_,analyticAt_id.smul hg,?_⟩
  filter_upwards [e] with t he
  intro i hi
  exact (real_inner_smul_right _ _ _).trans (congrArg (t * ·) (he i hi))

/-- Every polynomial with nonzero constant coefficient is invertible
near the origin. Only equality of germs is used. -/
theorem local_shift (r : ι → ℝ → H) : LocalAtZero (shift ι) (realized r) := by
  intro p hp b
  let y : regular ι := ⟨fun i t => (p.eval t)⁻¹ * b.val i t,
    fun i => ((poly_regular p).inv hp).mul (b.property i)⟩
  refine ⟨y,fun _ => 0,analyticAt_const,?_⟩
  filter_upwards [((poly_regular p).continuousAt.eventually_ne hp).filter_mono nhdsWithin_le_nhds]
    with t ht
  intro i _
  change ⟪r i t,(0:H)⟫ = b.val i t - (aeval (shift ι) p y).val i t
  rw [inner_zero_right,shift_eval]
  simp only [y,mul_inv_cancel_left₀ ht,sub_self]

/-- Measurement tolerance with no coherent choice of witnesses. -/
def Approximable (r : ι → ℝ → H) (b : regular ι) (n : ℕ) : Prop :=
  ∃ M : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ x : H, ‖x‖ ≤ M ∧
    ∀ i, |b.val i t - ⟪r i t,x⟫| ≤ M * |t|^n

variable [DecidableEq ι]

private abbrev WithError (H ι : Type*) := WithLp 2 (H × EuclideanSpace ℝ ι)

private def augmented (r : ι → ℝ → H) (n : ℕ) (i : ι) (t : ℝ) : WithError H ι :=
  WithLp.toLp 2 (r i t,t^n • EuclideanSpace.single i (1:ℝ))

private theorem augmented_inner (r : ι → ℝ → H) (n : ℕ) (i : ι) (t : ℝ)
    (y : WithError H ι) :
    ⟪augmented r n i t,y⟫ = ⟪r i t,y.fst⟫ + t^n * y.snd i := by
  rw [WithLp.prod_inner_apply]
  simp [augmented,real_inner_smul_left,EuclideanSpace.inner_single_left]

private theorem augmented_analytic (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0)
    (n : ℕ) (i : ι) : AnalyticAt ℝ (augmented r n i) 0 := by
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ H (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap
  have g : AnalyticAt ℝ (fun t : ℝ => t^n • EuclideanSpace.single i (1:ℝ)) 0 :=
    (analyticAt_id.pow n).smul analyticAt_const
  exact (f.analyticAt _).comp ((hr i).prod g)

private theorem augmented_bounded (r : ι → ℝ → H) (b : regular ι) (n : ℕ)
    (h : Approximable r b n) : FrequentlyBounded Finset.univ (augmented r n) b.val := by
  obtain ⟨M,hm⟩ := h
  refine ⟨Real.sqrt (M^2 + ∑ _ : ι, M^2),?_⟩
  apply (hm.and_eventually self_mem_nhdsWithin).mono
  rintro t ⟨⟨x,hx,he⟩,ht⟩
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (b.val i t - ⟪r i t,x⟫)/t^n)
  have hm0 := (norm_nonneg _).trans hx
  have hz (i : ι) : ‖z i‖ ≤ M := by
    rw [Real.norm_eq_abs]
    change |(b.val i t - ⟪r i t,x⟫)/t^n| ≤ M
    rw [abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr ht0) n)]
    exact he i
  refine ⟨WithLp.toLp 2 (x,z),?_,?_⟩
  · intro i _
    rw [augmented_inner]
    change ⟪r i t,x⟫ + t^n * ((b.val i t - ⟪r i t,x⟫)/t^n) = _
    rw [mul_div_cancel₀ _ (pow_ne_zero n ht0),add_sub_cancel]
  · rw [WithLp.prod_norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    change ‖x‖^2 + ‖z‖^2 ≤ _
    rw [EuclideanSpace.norm_sq_eq]
    exact add_le_add ((sq_le_sq₀ (norm_nonneg x) hm0).mpr hx)
      (Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hm0).mpr (hz i))

private theorem lift_augmented (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0)
    (b : regular ι) (n : ℕ) (h : Approximable r b n) :
    b ∈ realized r ⊔ LinearMap.range (shift ι ^ n) := by
  obtain ⟨g,hg,he⟩ := (liftable_iff Finset.univ (augmented r n) b.val
    (fun i _ => (augmented_analytic r hr n i).meromorphicAt)
    (fun i _ => (b.property i).meromorphicAt)).mpr (augmented_bounded r b n h)
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ H (EuclideanSpace ℝ ι)).toContinuousLinearMap
  have hfg := (f.analyticAt _).comp hg
  have hx : AnalyticAt ℝ (fun t => (g t).fst) 0 :=
    ((ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ ι)).analyticAt _).comp hfg
  have hz : AnalyticAt ℝ (fun t => (g t).snd) 0 :=
    ((ContinuousLinearMap.snd ℝ H (EuclideanSpace ℝ ι)).analyticAt _).comp hfg
  let c : regular ι := ⟨fun i t => (g t).snd i,
    fun i => ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).analyticAt _).comp hz⟩
  refine Submodule.mem_sup.mpr
    ⟨b - (shift ι ^ n) c,?_,_,⟨c,rfl⟩,sub_add_cancel _ _⟩
  refine ⟨_,hx,?_⟩
  filter_upwards [he] with t e
  intro i hi
  have eg := e i hi
  rw [augmented_inner] at eg
  change ⟪r i t,(g t).fst⟫ = b.val i t - ((shift ι ^ n) c).val i t
  rw [shift_pow]
  exact eq_sub_of_add_eq eg

omit [DecidableEq ι] in
private theorem approximate_of_mem (r : ι → ℝ → H) (b : regular ι) (n : ℕ)
    (h : b ∈ realized r ⊔ LinearMap.range (shift ι ^ n)) : Approximable r b n := by
  obtain ⟨a,⟨g,hg,he⟩,_,⟨c,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  let z (t : ℝ) : ι → ℝ := fun i => c.val i t
  have hz : ContinuousAt z 0 := continuousAt_pi.mpr fun i => (c.property i).continuousAt
  let M := ‖g 0‖ + ‖z 0‖ + 1
  have h₁ := hg.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (show ‖g 0‖ < M by unfold M; linarith only [norm_nonneg (z 0)]))
  have h₂ := hz.norm.tendsto.eventually
    (gt_mem_nhds (show ‖z 0‖ < M by unfold M; linarith only [norm_nonneg (g 0)]))
  refine ⟨M,Eventually.frequently ?_⟩
  filter_upwards [he,(h₁.and h₂).filter_mono nhdsWithin_le_nhds] with t ht hM
  refine ⟨g t,hM.1.le,fun i => ?_⟩
  have hbi : a.val i t + ((shift ι ^ n) c).val i t = b.val i t :=
    congrArg (fun x : regular ι => x.val i t) e
  have ea : ⟪r i t,g t⟫ = a.val i t := ht i (Finset.mem_univ _)
  rw [ea,← hbi,add_sub_cancel_left,shift_pow,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z t) i).trans hM.2.le) (pow_nonneg (abs_nonneg _) _)

omit [DecidableEq ι] in
/-- Every bounded fit to order n along an accumulating set can be made
by one analytic source, with an analytic remainder after division by tⁿ. -/
theorem approximation_iff (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0)
    (b : regular ι) (n : ℕ) :
    Approximable r b n ↔ b ∈ realized r ⊔ LinearMap.range (shift ι ^ n) := by
  classical
  exact ⟨lift_augmented r hr b n,approximate_of_mem r b n⟩

omit [DecidableEq ι] in
/-- The first infeasible error order equals the minimum dimension of a
linear state space retaining the discrepancy under multiplication by t. -/
theorem memory_iff_precision (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0)
    (b : regular ι) (n : ℕ) :
    retains (single (shift ι)) (realized r) b n ↔ ¬ Approximable r b n := by
  rw [single_iff_power _ _ (stable_realized r) (local_shift r),approximation_iff r hr]

end
end HilbertMetric.AnalyticResponse
