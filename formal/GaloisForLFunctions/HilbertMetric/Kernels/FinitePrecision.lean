import GaloisForLFunctions.HilbertMetric.Kernels.MeasurementPrecision

/-!
# Completeness of experiments at finite precision

For finite analytic data, if arbitrarily high orders can be matched by
bounded pointwise witnesses, a common analytic source realizes the data
exactly. The bounds and even the accumulating sets may change at each order.

More generally an analytic submodule on finitely many labels is closed
for the parameter filtration, up to equality of germs. One can make one
more label exact while retaining arbitrarily good fits on all other labels.
-/

open Filter Topology Module
open scoped RealInnerProductSpace
open HTGeometry.ConstraintRelativity.Continuation
namespace HilbertMetric.AnalyticResponse
noncomputable section

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Analytic scalar multiplication of labelled data. -/
def times (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (x : regular ι) : regular ι :=
  ⟨fun i t => f t * x.val i t,fun i => hf.mul (x.property i)⟩

def AnalyticModule (A : Submodule ℝ (regular ι)) : Prop :=
  ∀ (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (x : regular ι), x ∈ A → times f hf x ∈ A

private theorem factor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hne : ¬ ∀ᶠ t in 𝓝[≠] (0:ℝ), f t = 0) :
    ∃ (m : ℕ) (u : ℝ → ℝ), AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), f t = t^m * u t := by
  obtain ⟨m,u,hu,h0,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun h => hne (h.filter_mono nhdsWithin_le_nhds))
  refine ⟨m,u,hu,h0,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simpa only [sub_zero,smul_eq_mul] using ht

private theorem all_powers {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h : ∀ n : ℕ, ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), f t = t^n * g t) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), f t = 0 := by
  by_contra hn
  obtain ⟨m,u,hu,h0,he⟩ := factor hf hn
  obtain ⟨g,hg,hf'⟩ := h (m+1)
  have heq : u =ᶠ[𝓝[≠] (0:ℝ)] fun t => t * g t := by
    filter_upwards [he,hf',self_mem_nhdsWithin] with t h₁ h₂ ht
    apply mul_left_cancel₀ (pow_ne_zero m (Set.mem_compl_singleton_iff.mp ht))
    rw [← h₁,h₂,pow_succ,mul_assoc]
  have ht := (analyticAt_id.mul hg).continuousAt.tendsto
  exact h0 ((tendsto_nhds_unique_of_eventuallyEq
    (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (ht.mono_left nhdsWithin_le_nhds) heq).trans (zero_mul _))

/-- Exact equality at the labels in s and agreement to order n everywhere. -/
private def Fit (A : Submodule ℝ (regular ι)) (b : regular ι) (s : Finset ι) (n : ℕ) : Prop :=
  ∃ a ∈ A, ∃ c : regular ι, ∀ᶠ t in 𝓝[≠] (0:ℝ),
    (∀ j ∈ s, a.val j t = b.val j t) ∧ ∀ j, b.val j t - a.val j t = t^n * c.val j t

variable {A : Submodule ℝ (regular ι)} {b : regular ι} {s : Finset ι}

private theorem improve [DecidableEq ι] (hA : AnalyticModule A)
    (h : ∀ n, Fit A b s n) (i : ι) (n : ℕ) : Fit A b (insert i s) n := by
  by_cases hp : ∃ v ∈ A, (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j ∈ s, v.val j t = 0) ∧
      ¬ ∀ᶠ t in 𝓝[≠] (0:ℝ), v.val i t = 0
  · obtain ⟨v,hv,hz,hne⟩ := hp
    obtain ⟨m,u,hu,h0,he⟩ := factor (v.property i) hne
    obtain ⟨a,ha,c,hc⟩ := h (n+m)
    let f : ℝ → ℝ := fun t => c.val i t / u t
    have hf : AnalyticAt ℝ f 0 := (c.property i).div hu h0
    let w := times f hf v
    have hw : (shift ι ^ n) w ∈ A := by
      have hh : AnalyticAt ℝ (fun t : ℝ => t^n) 0 := analyticAt_id.pow _
      have e : (shift ι ^ n) w = times _ hh w := by
        apply Subtype.ext
        funext j t
        exact shift_pow n w j t
      rw [e]
      exact hA _ hh w (hA _ hf v hv)
    refine ⟨_,A.add_mem ha hw,(shift ι ^ m) c - w,?_⟩
    filter_upwards [hz,he,hc,(hu.continuousAt.eventually_ne h0).filter_mono
      nhdsWithin_le_nhds] with t ht et hc' hne'
    constructor
    · intro j hj
      change a.val j t + ((shift ι ^ n) w).val j t = _
      rw [shift_pow]
      change a.val j t + t^n * (f t * v.val j t) = _
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [et,show f t = c.val _ t / u t from rfl,
          mul_left_comm _ (t^m),div_mul_cancel₀ _ hne',← mul_assoc,← pow_add,← hc'.2,
          add_sub_cancel]
      · rw [ht j hj',mul_zero,mul_zero,add_zero,hc'.1 j hj']
    · intro j
      change b.val j t - (a.val j t + ((shift ι ^ n) w).val j t) =
        t^n * (((shift ι ^ m) c).val j t - w.val j t)
      rw [← sub_sub, hc'.2,shift_pow,shift_pow,pow_add,mul_assoc,mul_sub]
  · obtain ⟨a,ha,c,hc⟩ := h n
    have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), b.val i t - a.val i t = 0 := by
      apply all_powers ((b.property i).sub (a.property i))
      intro m
      obtain ⟨a',ha',c',hc'⟩ := h m
      have hz : ∀ᶠ t in 𝓝[≠] (0:ℝ), (a'-a).val i t = 0 := by
        by_contra hn
        apply hp
        refine ⟨_,A.sub_mem ha' ha,?_,hn⟩
        filter_upwards [hc,hc'] with t e e'
        intro j hj
        exact sub_eq_zero.mpr ((e'.1 j hj).trans (e.1 j hj).symm)
      refine ⟨_,c'.property i,?_⟩
      filter_upwards [hz,hc'] with t ht et
      have eq : a'.val i t = a.val i t := sub_eq_zero.mp ht
      change b.val i t - a.val i t = _
      rw [← eq,et.2]
    refine ⟨a,ha,c,?_⟩
    filter_upwards [hc,he] with t ht et
    refine ⟨fun j hj => ?_,ht.2⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (sub_eq_zero.mp et).symm
    · exact ht.1 j hj'

variable [Fintype ι]

/-- Separation for the parameter filtration on all finite labelled systems
closed under analytic scalar multiplication. -/
theorem AnalyticModule.closed (hA : AnalyticModule A)
    (h : ∀ n : ℕ, b ∈ A ⊔ LinearMap.range (shift ι ^ n)) :
    ∃ a ∈ A, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, a.val i t = b.val i t := by
  classical
  have fit (s : Finset ι) : ∀ n, Fit A b s n := by
    induction s using Finset.induction_on with
    | empty =>
      intro n
      obtain ⟨a,ha,_,⟨c,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (h n)
      refine ⟨a,ha,c,Eventually.of_forall fun t => ⟨by simp,fun i => ?_⟩⟩
      change a.val i t + ((shift ι ^ n) c).val i t - a.val i t = _
      rw [add_sub_cancel_left,shift_pow]
    | @insert i s _ ih => exact improve hA ih i
  obtain ⟨a,ha,_,he⟩ := fit Finset.univ 0
  exact ⟨a,ha,he.mono fun _ ht i => ht.1 i (Finset.mem_univ _)⟩

theorem analyticModule_realized (r : ι → ℝ → H) : AnalyticModule (realized r) := by
  rintro f hf x ⟨g,hg,he⟩
  refine ⟨_,hf.smul hg,?_⟩
  filter_upwards [he] with t ht
  intro i hi
  exact (real_inner_smul_right _ _ _).trans (congrArg (f t * ·) (ht i hi))

/-- The witnesses, bounds and accumulating sets are allowed to depend on n. -/
theorem all_orders (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0) (b : regular ι) :
    (∀ n : ℕ, Approximable r b n) ↔ b ∈ realized r := by
  simp only [approximation_iff r hr]
  refine ⟨fun h => ?_,fun hb _ => Submodule.mem_sup_left hb⟩
  obtain ⟨_,⟨g,hg,he⟩,ha⟩ := (analyticModule_realized r).closed h
  refine ⟨g,hg,?_⟩
  filter_upwards [he,ha] with t ht et
  exact fun i hi => (ht i hi).trans (et i)

/-- Every failure of a common analytic source has a finite linear detector. -/
theorem finite_detection (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0) (b : regular ι) :
    (∃ n, retains (single (shift ι)) (realized r) b n) ↔ b ∉ realized r := by
  rw [← all_orders r hr b,not_forall]
  simp only [memory_iff_precision r hr]

/-- A single budget for all failures of these measurements. -/
def Uniform (r : ι → ℝ → H) (n : ℕ) : Prop :=
  ∀ b : regular ι, b ∉ realized r → retains (single (shift ι)) (realized r) b n

theorem uniform_iff (r : ι → ℝ → H) (n : ℕ) :
    Uniform r n ↔ ∀ b : regular ι, (shift ι ^ n) b ∈ realized r := by
  simp only [Uniform,single_iff_power _ _ (stable_realized r) (local_shift r)]
  constructor
  · intro h b
    by_contra he
    exact h _ he (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
  · intro h b hb he
    apply hb
    have hle : LinearMap.range (shift ι ^ n) ≤ realized r := by
      rintro _ ⟨c,rfl⟩
      exact h c
    rwa [sup_eq_left.mpr hle] at he

variable [DecidableEq ι]

/-- A single constant label at one site. -/
def unitReading (i : ι) : regular ι :=
  ⟨fun j _ => if j = i then 1 else 0,fun _ => analyticAt_const⟩

/-- To determine the uniform budget, it suffices to test the coordinate
vectors at precisely that power. -/
theorem uniform_on_units (r : ι → ℝ → H) (n : ℕ) :
    Uniform r n ↔ ∀ i, (shift ι ^ n) (unitReading i) ∈ realized r := by
  rw [uniform_iff]
  refine ⟨fun h i => h _,fun h b => ?_⟩
  let f (i : ι) := times _ (b.property i) ((shift ι ^ n) (unitReading i))
  have e : ∑ i, f i = (shift ι ^ n) b := by
    apply Subtype.ext
    funext j t
    rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply,shift_pow]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · change b.val j t * ((shift ι ^ n) (unitReading j)).val j t = _
      rw [shift_pow]
      simp [unitReading,mul_comm]
    · intro i _ hi
      change b.val i t * ((shift ι ^ n) (unitReading i)).val j t = 0
      rw [shift_pow]
      simp [unitReading,Ne.symm hi]
  rw [← e]
  exact (realized r).sum_mem fun i _ => analyticModule_realized r _ (b.property i) _ (h i)

omit [DecidableEq ι] in
/-- A finite uniform bound exists exactly when each prescribed scalar vector
is attainable at points accumulating at zero, even with unbounded sources. -/
theorem uniform_criterion (r : ι → ℝ → H) (hr : ∀ i, AnalyticAt ℝ (r i) 0) :
    (∃ n, Uniform r n) ↔ ∀ v : ι → ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ),
      ∃ x : H, ∀ i, ⟪r i t,x⟫ = v i := by
  classical
  constructor
  · rintro ⟨n,hn⟩ v
    let b : regular ι := ⟨fun i _ => v i,fun _ => analyticAt_const⟩
    obtain ⟨g,_,he⟩ := (uniform_iff r n).mp hn b
    apply Eventually.frequently
    filter_upwards [he,self_mem_nhdsWithin] with t ht ht0
    refine ⟨(t^n)⁻¹ • g t,fun i => ?_⟩
    have heq : ⟪r i t,g t⟫ = ((shift ι ^ n) b).val i t := ht i (Finset.mem_univ _)
    rw [real_inner_smul_right,heq,shift_pow,inv_mul_cancel_left₀
      (pow_ne_zero n (Set.mem_compl_singleton_iff.mp ht0))]
  · intro h
    have hp (i : ι) : ∃ n : ℕ, (shift ι ^ n) (unitReading i) ∈ realized r := by
      obtain ⟨n,hn⟩ := exists_order Finset.univ r (fun j _ => (hr j).meromorphicAt)
        (unitReading i).val (fun j _ => ((unitReading i).property j).meromorphicAt)
        ((h (fun j => if j = i then 1 else 0)).mono fun _ ⟨x,hx⟩ =>
          ⟨x,fun j _ => hx j⟩)
      refine ⟨n,?_⟩
      change ((shift ι ^ n) (unitReading i)).val ∈ attainable Finset.univ r
      have eq : ((shift ι ^ n) (unitReading i)).val = scaled n (unitReading i).val :=
        funext fun j => funext fun t => shift_pow _ _ j t
      rwa [eq]
    choose m hm using hp
    refine ⟨Finset.univ.sup m,(uniform_on_units r _).mpr fun i => ?_⟩
    obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := m) (Finset.mem_univ i))
    rw [he,add_comm,pow_add,End.mul_apply]
    exact HTGeometry.ConstraintRelativity.Continuation.pow_mem (stable_realized r) j (hm i)


omit [DecidableEq ι] in
private theorem after_uniform {r : ι → ℝ → H} {D n : ℕ} (h : Uniform r D) (hn : D ≤ n)
    (b : regular ι) : (shift ι ^ n) b ∈ realized r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,End.mul_apply]
  exact (uniform_iff r D).mp h _

omit [DecidableEq ι] in
/-- If the source still fails after scaling by tᵖ and there is a uniform
budget D, the datum can be detected in at most D-p states. -/
theorem tradeoff {r : ι → ℝ → H} {D p : ℕ} (h : Uniform r D) (b : regular ι)
    (hp : (shift ι ^ p) b ∉ realized r) :
    retains (single (shift ι)) (realized r) b (D-p) := by
  rw [single_iff_power _ _ (stable_realized r) (local_shift r)]
  intro he
  obtain ⟨a,ha,_,⟨c,rfl⟩,rfl⟩ := Submodule.mem_sup.mp he
  apply hp
  rw [map_add,← End.mul_apply,← pow_add]
  exact (realized r).add_mem
    (HTGeometry.ConstraintRelativity.Continuation.pow_mem (stable_realized r) p ha)
    (after_uniform h (by omega) c)

/-- At the least positive uniform budget all boundary pairs occur, on
successive shifts of just one constant coordinate vector. -/
theorem sharp_tradeoff {r : ι → ℝ → H} {D : ℕ}
    (h : Uniform r (D+1)) (hh : ¬ Uniform r D) :
    ∃ i : ι, (∀ m : ℕ, (shift ι ^ m) (unitReading i) ∈ realized r ↔ D < m) ∧
      ∀ m n : ℕ, retains (single (shift ι)) (realized r)
        ((shift ι ^ m) (unitReading i)) n ↔ m ≤ D ∧ m < n := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (uniform_on_units r D).mpr hh)
  have e (m : ℕ) : (shift ι ^ m) (unitReading i) ∈ realized r ↔ D < m := by
    refine ⟨fun he => ?_,fun hm => after_uniform h hm _⟩
    by_contra! hle
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hle
    apply hi
    rw [hj,add_comm,pow_add,End.mul_apply]
    exact HTGeometry.ConstraintRelativity.Continuation.pow_mem (stable_realized r) j he
  refine ⟨i,e,fun m n => ?_⟩
  rw [single_iff_power _ _ (stable_realized r) (local_shift r)]
  constructor
  · intro hn
    constructor
    · exact le_of_not_gt fun hm => hn (Submodule.mem_sup_left ((e m).mpr hm))
    · by_contra! hle
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [pow_add,End.mul_apply] at hn
      exact hn (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
  · rintro ⟨hm,hn⟩ he
    obtain ⟨a,ha,_,⟨c,rfl⟩,heq⟩ := Submodule.mem_sup.mp he
    apply hi
    rw [← Nat.sub_add_cancel hm,pow_add,End.mul_apply,← heq,map_add,
      ← End.mul_apply,← pow_add]
    exact (realized r).add_mem
      (HTGeometry.ConstraintRelativity.Continuation.pow_mem (stable_realized r) _ ha)
      (after_uniform h (by omega) c)

end
end HilbertMetric.AnalyticResponse
