import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticResponse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A metric on the special fibre of the analytic response module

The value at the collision of the minimum norm analytic lift is linear in
the prescribed response. It vanishes precisely on responses divisible by
the parameter *inside* the response module. Its squared norm therefore
gives a positive definite form on the special fibre. At the first power
of the parameter for which a lift exists, this form gives the leading
coefficient of the pointwise interpolation cost.
-/

open Filter Topology
open scoped RealInnerProductSpace
namespace HilbertMetric.AnalyticResponse
noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (s : Finset ι) (r : ι → ℝ → H)

/-- Vectors of data admitting a common analytic source, with equality of
responses tested on a deleted neighbourhood. -/
def attainable : Submodule ℝ (ι → ℝ → ℝ) where
  carrier := {b | Liftable s r b}
  zero_mem' := by
    refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall ?_⟩
    exact fun _ _ _ => inner_zero_right _
  add_mem' := by
    rintro b c ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    refine ⟨_, hx.add hy,?_⟩
    filter_upwards [ex,ey] with t ht hu
    intro i hi
    exact (inner_add_right _ _ _).trans (congrArg₂ (·+·) (ht i hi) (hu i hi))
  smul_mem' := by
    rintro a b ⟨x,hx,ex⟩
    have ha : AnalyticAt ℝ (fun _ : ℝ => a) 0 := analyticAt_const
    refine ⟨_,ha.smul hx,?_⟩
    filter_upwards [ex] with t ht
    intro i hi
    exact (real_inner_smul_right _ _ _).trans (congrArg (a * ·) (ht i hi))

variable (hr : ∀ i ∈ s, MeromorphicAt (r i) 0)

/-- Existence of the analytic minimizing germ for every attainable response. -/
theorem minimizing_lift (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (b : attainable s r) :
    ∃ x : ℝ → H, AnalyticAt ℝ x 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (x t) := by
  have h : Liftable s r b := b.property
  refine analytic_optimal s r b hr ?_ h.frequentlyBounded
  obtain ⟨x,hx,ex⟩ := h
  intro i hi
  exact (meromorphic_inner (hr i hi) hx.meromorphicAt).congr (ex.mono fun _ h => h i hi)

/-- A representative of the unique optimal germ. -/
def minimizer (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (b : attainable s r) : ℝ → H :=
  (minimizing_lift s r hr b).choose

theorem analytic_minimizer (b : attainable s r) : AnalyticAt ℝ (minimizer s r hr b) 0 :=
  (minimizing_lift s r hr b).choose_spec.1

theorem optimal_minimizer (b : attainable s r) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (minimizer s r hr b t) :=
  (minimizing_lift s r hr b).choose_spec.2

theorem minimizer_zero_eq (b : attainable s r) {x : ℝ → H} (hx : ContinuousAt x 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (x t)) :
    minimizer s r hr b 0 = x 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ)
      (analytic_minimizer s r hr b).continuousAt.tendsto)
    (tendsto_nhdsWithin_of_tendsto_nhds hx.tendsto) ?_
  filter_upwards [optimal_minimizer s r hr b,h] with t ht hx
  exact ht.unique hx

/-- Linear limit of the minimum norm witnesses. The rows at t = 0
alone need not determine this vector. -/
def leading (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) : attainable s r →ₗ[ℝ] H where
  toFun b := minimizer s r hr b 0
  map_add' b c := by
    refine minimizer_zero_eq s r hr (b+c)
      ((analytic_minimizer s r hr b).continuousAt.add
        (analytic_minimizer s r hr c).continuousAt) ?_
    filter_upwards [optimal_minimizer s r hr b,optimal_minimizer s r hr c] with t hb hc
    constructor
    · intro i hi
      exact (inner_add_right _ _ _).trans (congrArg₂ (·+·) (hb.1 i hi) (hc.1 i hi))
    · intro z hz
      change ⟪minimizer s r hr b t + minimizer s r hr c t,z⟫ = 0
      rw [inner_add_left,hb.2 z hz,hc.2 z hz,add_zero]
  map_smul' a b := by
    have ha : ContinuousAt (fun _ : ℝ => a) 0 := continuousAt_const
    refine minimizer_zero_eq s r hr (a • b)
      (ha.smul (analytic_minimizer s r hr b).continuousAt) ?_
    filter_upwards [optimal_minimizer s r hr b] with t hb
    constructor
    · intro i hi
      exact (real_inner_smul_right _ _ _).trans (congrArg (a * ·) (hb.1 i hi))
    · intro z hz
      change ⟪a • minimizer s r hr b t,z⟫ = 0
      rw [real_inner_smul_left,hb.2 z hz,mul_zero]

/-- Multiplication by the parameter, on a response represented by functions. -/
def timesParameter (b : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := t * b i t

/-- Divisibility is taken modulo equality of germs. -/
def divisible (b : ι → ℝ → ℝ) : Prop :=
  ∃ c ∈ attainable s r, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i ∈ s, b i t = timesParameter c i t

private theorem remove_zero {x : ℝ → H} (hx : AnalyticAt ℝ x 0) (h0 : x 0 = 0) :
    ∃ y : ℝ → H, AnalyticAt ℝ y 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), x t = t • y t := by
  have hid : MeromorphicAt (fun t : ℝ => t) 0 := analyticAt_id.meromorphicAt
  have hm : MeromorphicAt (fun t : ℝ => t⁻¹ • x t) 0 := hid.inv.smul hx.meromorphicAt
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp hx.differentiableAt.hasDerivAt
  have he : Tendsto (fun t : ℝ => t⁻¹ • x t) (𝓝[≠] (0:ℝ)) (𝓝 (deriv x 0)) := by
    simpa only [zero_add,h0,sub_zero] using ht
  obtain ⟨y,hy,ey⟩ := hm.meromorphicOrderAt_nonneg_iff.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨_,he⟩)
  refine ⟨y,hy,?_⟩
  filter_upwards [ey,self_mem_nhdsWithin] with t e ht
  rw [← e,smul_inv_smul₀ (Set.mem_compl_singleton_iff.mp ht)]

/-- Kernel of the limiting map is exactly t times the attainable module. -/
theorem leading_zero_iff (b : attainable s r) :
    leading s r hr b = 0 ↔ divisible s r b := by
  constructor
  · intro h
    obtain ⟨y,hy,ey⟩ := remove_zero (analytic_minimizer s r hr b) h
    let c : ι → ℝ → ℝ := fun i t => ⟪r i t,y t⟫
    refine ⟨c,⟨y,hy,Eventually.of_forall fun _ _ _ => rfl⟩,?_⟩
    filter_upwards [optimal_minimizer s r hr b,ey] with t hb he
    intro i hi
    rw [← hb.1 i hi,he,real_inner_smul_right]
    rfl
  · rintro ⟨c,hc,he⟩
    let q : attainable s r := ⟨c,hc⟩
    have hx : ContinuousAt (fun t : ℝ => t • minimizer s r hr q t) 0 :=
      continuousAt_id.smul (analytic_minimizer s r hr q).continuousAt
    have ho : ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (t • minimizer s r hr q t) := by
      filter_upwards [optimal_minimizer s r hr q,he] with t hq e
      constructor
      · intro i hi
        rw [real_inner_smul_right,hq.1 i hi,e i hi]
        rfl
      · intro z hz
        rw [real_inner_smul_left,hq.2 z hz,mul_zero]
    exact (minimizer_zero_eq s r hr b hx ho).trans (zero_smul ℝ _)

/-- The form on the special fibre is induced from the source norm. -/
theorem limiting_cost (b : attainable s r) :
    Tendsto (fun t => ‖minimizer s r hr b t‖^2) (𝓝[≠] (0:ℝ))
      (𝓝 (‖leading s r hr b‖^2)) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    ((analytic_minimizer s r hr b).continuousAt.norm.tendsto.pow 2)

/-- After the kernel identification this is a concrete realization of
the special fibre in the original inner product space. -/
def fibre (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) :
    (attainable s r ⧸ LinearMap.ker (leading s r hr)) ≃ₗ[ℝ]
      LinearMap.range (leading s r hr) := (leading s r hr).quotKerEquivRange

theorem fibre_apply (b : attainable s r) :
    (fibre s r hr (Submodule.Quotient.mk b) : H) = leading s r hr b :=
  LinearMap.quotKerEquivRange_apply_mk _ _

/-- The power filtration is taken in the fixed ambient space of labelled data. -/
def scaled (n : ℕ) (b : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := t^n * b i t

/-- If liftability first occurs at a positive order, its special-fibre
vector cannot vanish. -/
theorem leading_succ_zero_iff (b : ι → ℝ → ℝ) (n : ℕ)
    (h : scaled (n+1) b ∈ attainable s r) :
    leading s r hr ⟨scaled (n+1) b,h⟩ = 0 ↔ scaled n b ∈ attainable s r := by
  rw [leading_zero_iff]
  constructor
  · rintro ⟨c,⟨x,hx,ex⟩,e⟩
    refine ⟨x,hx,?_⟩
    filter_upwards [ex,e,self_mem_nhdsWithin] with t ht he ht0
    intro i hi
    rw [ht i hi]
    apply mul_left_cancel₀ (Set.mem_compl_singleton_iff.mp ht0)
    have h' : t^(n+1) * b i t = t * c i t := he i hi
    rw [pow_succ',mul_assoc] at h'
    exact h'.symm
  · intro h'
    refine ⟨scaled n b,h',Eventually.of_forall fun t i _ => ?_⟩
    change t^(n+1) * b i t = t * (t^n * b i t)
    rw [pow_succ',mul_assoc]

/-- A feasible meromorphic datum always becomes attainable at finite order. -/
theorem exists_order (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (b : ι → ℝ → ℝ)
    (hb : ∀ i ∈ s, MeromorphicAt (b i) 0)
    (hf : ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ y, Matches s r b t y) :
    ∃ n, scaled n b ∈ attainable s r := by
  obtain ⟨g,hg,he⟩ := meromorphic_optimal s r b hr hb hf
  obtain ⟨m,x,hx,ex⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hg
  have ha : AnalyticAt ℝ (fun t : ℝ => t^m.toNat) 0 := analyticAt_id.pow _
  refine ⟨(-m).toNat,_,ha.smul hx,?_⟩
  filter_upwards [he,ex,self_mem_nhdsWithin] with t ht et ht0
  have ht' : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
  have hp : t^(-m).toNat * t^m = t^m.toNat := by
    rw [← zpow_natCast,← zpow_add₀ ht',← zpow_natCast]
    congr 1
    omega
  intro i hi
  change ⟪r i t,t^m.toNat • x t⟫ = t^(-m).toNat * b i t
  rw [← ht.1 i hi,et,sub_zero,real_inner_smul_right,real_inner_smul_right,
    ← mul_assoc,hp]

/-- The singular cost at order n is intrinsic to the class modulo t
of the scaled data. This equality works for any choice of optimizers. -/
theorem scaled_cost (b : ι → ℝ → ℝ) (n : ℕ) (h : scaled n b ∈ attainable s r)
    (x : ℝ → H) (hx : ∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (x t)) :
    Tendsto (fun t => t^(2*n) * ‖x t‖^2) (𝓝[≠] (0:ℝ))
      (𝓝 (‖leading s r hr ⟨scaled n b,h⟩‖^2)) := by
  let a : attainable s r := ⟨scaled n b,h⟩
  refine (limiting_cost s r hr a).congr' ?_
  filter_upwards [hx,optimal_minimizer s r hr a] with t ht hopt
  have ho : Optimal s r a t (t^n • x t) := by
    constructor
    · intro i hi
      rw [real_inner_smul_right,ht.1 i hi]
      rfl
    · intro z hz
      rw [real_inner_smul_left,ht.2 z hz,mul_zero]
  rw [hopt.unique ho,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,pow_mul']

/-- The first attainable power fixes both the exact divergence exponent
and its positive coefficient whenever a pole occurs. -/
theorem first_lift_law (hr : ∀ i ∈ s, MeromorphicAt (r i) 0) (b : ι → ℝ → ℝ)
    (hb : ∀ i ∈ s, MeromorphicAt (b i) 0)
    (hf : ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ y, Matches s r b t y) :
    ∃ (n : ℕ) (h : scaled n b ∈ attainable s r) (x : ℝ → H),
      (∀ j < n, scaled j b ∉ attainable s r) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℝ), Optimal s r b t (x t)) ∧
      Tendsto (fun t => t^(2*n) * ‖x t‖^2) (𝓝[≠] (0:ℝ))
        (𝓝 (‖leading s r hr ⟨scaled n b,h⟩‖^2)) ∧
      (0 < n → 0 < ‖leading s r hr ⟨scaled n b,h⟩‖^2) := by
  classical
  obtain ⟨x,_,ex⟩ := meromorphic_optimal s r b hr hb hf
  have h := exists_order s r hr b hb hf
  suffices ∀ n, ∀ hn : scaled n b ∈ attainable s r,
      (∀ j < n, scaled j b ∉ attainable s r) → 0 < n →
      0 < ‖leading s r hr ⟨scaled n b,hn⟩‖^2 by
    exact ⟨Nat.find h,Nat.find_spec h,x,fun _ hj => Nat.find_min h hj,ex,
      scaled_cost s r hr b _ (Nat.find_spec h) x ex,
      this _ _ (fun _ hj => Nat.find_min h hj)⟩
  intro n hn hmin hpos
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hpos).elim
  | succ n =>
    apply sq_pos_of_ne_zero
    rw [norm_ne_zero_iff]
    exact mt (leading_succ_zero_iff s r hr b n hn).mp (hmin n (Nat.lt_succ_self n))

end
end HilbertMetric.AnalyticResponse
